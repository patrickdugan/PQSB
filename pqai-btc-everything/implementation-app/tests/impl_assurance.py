"""Implementation-assurance regression tests for one-time signing interlock, recovery, and crypto checks.

Run with: python3 tests/impl_assurance.py
Uses ONLY disposable regtest/synthetic fixtures and local checks (no real keys, no live network).
"""
import http.client
import json
import multiprocessing
import os
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from qsb2 import cli, ecc, legacy_four, tx as txm
from tools import pqsb_app as app


def _real_spend_tx(prev_txid='11' * 32, vout=0, value=90_000, locktime=0):
    t = txm.Tx(2, locktime)
    t.inputs.append(txm.Input(prev_txid, vout))
    t.outputs.append((value, b'\x00\x14' + bytes(20)))
    return t


def _hold_real_lock_and_exit(lock_path, entered, release):
    def build(args, data):
        entered.set()
        if not release.wait(10):
            raise RuntimeError('timed out waiting for release')
        return _real_spend_tx()
    cli._sign_once(SimpleNamespace(file=lock_path), build)


def _crash_after_vault_commit(lock_path):
    orig = cli._atomic_private_write
    spend_file = cli._spend_path(os.path.realpath(lock_path))

    def fail_on_spend(path, text):
        if os.path.realpath(path) == spend_file or path == spend_file:
            os._exit(79)
        orig(path, text)

    with patch.object(cli, '_atomic_private_write', fail_on_spend):
        cli._sign_once(SimpleNamespace(file=lock_path), lambda *_: _real_spend_tx())


class SignOnceHardeningTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix='pqsb-audit-')
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.lock = self.dir / 'LOCK.json'
        self.lock.write_text('{"spent_by":null}')
        self.out = self.dir / 'LOCK.spend.hex'
        self.args = SimpleNamespace(file=str(self.lock))
        self.ctx = multiprocessing.get_context('spawn')

    def test_missing_lock_fails_closed_without_orphan_lockfile(self):
        missing = self.dir / 'NO_SUCH_LOCK.json'
        with self.assertRaisesRegex(SystemExit, 'does not exist'):
            cli._sign_once(SimpleNamespace(file=str(missing)), lambda *_: self.fail('should not run'))
        self.assertFalse(Path(str(missing) + '.signing.lock').exists())

    def test_corrupt_or_non_dict_lock_fails_closed(self):
        for payload in ('{truncated', '[]', '"text"', '123', 'null'):
            with self.subTest(payload=payload):
                self.lock.write_text(payload)
                with self.assertRaisesRegex(SystemExit, 'cannot be read|not a lock record'):
                    cli._sign_once(self.args, lambda *_: self.fail('should not sign'))
                self.assertFalse(self.out.exists())

    def test_partial_spend_hex_without_spent_by_fails_closed(self):
        t = _real_spend_tx()
        for record in (
            {'spent_by': None, 'spend_hex': t.serialize().hex()},
            {'spend_hex': t.serialize().hex()},
            {'spent_by': '', 'spend_hex': t.serialize().hex()},
        ):
            with self.subTest(record=record):
                self.lock.write_text(json.dumps(record))
                with self.assertRaisesRegex(SystemExit, 'spend_hex without spent_by'):
                    cli._sign_once(self.args, lambda *_: self.fail('signed despite spend_hex'))
                self.assertFalse(self.out.exists())

    def test_non_string_or_blank_markers_fail_closed(self):
        for record in (
            {'spent_by': True},
            {'spent_by': 123},
            {'spent_by': ['a' * 64]},
            {'spent_by': '   '},
            {'spent_by': None, 'spend_hex': 123},
            {'spent_by': 'a' * 64, 'spend_hex': ['deadbeef']},
        ):
            with self.subTest(record=record):
                self.lock.write_text(json.dumps(record))
                with self.assertRaisesRegex(SystemExit, 'invalid spent_by|invalid spend_hex'):
                    cli._sign_once(self.args, lambda *_: self.fail('signed with invalid marker'))
                self.assertFalse(self.out.exists())

    def test_restore_refuses_corrupt_or_mismatched_spend_hex(self):
        t1 = _real_spend_tx(locktime=1)
        t2 = _real_spend_tx(locktime=2)
        for bad_hex, pattern in (
            ('not-valid-hex', 'corrupt'),
            ('abcd ef01', 'corrupt'),
            ('abc', 'corrupt'),
            (t2.serialize().hex(), 'disagrees'),
        ):
            with self.subTest(bad_hex=bad_hex[:16]):
                self.lock.write_text(json.dumps({'spent_by': t1.txid(), 'spend_hex': bad_hex}))
                with self.assertRaisesRegex(SystemExit, pattern):
                    cli._sign_once(self.args, lambda *_: self.fail('should not sign'))
                self.assertFalse(self.out.exists())

    def test_crash_after_commit_recovers_exact_tx_and_blocks_resign(self):
        child = self.ctx.Process(target=_crash_after_vault_commit, args=(str(self.lock),))
        child.start()
        child.join(15)
        self.assertEqual(child.exitcode, 79)
        self.assertFalse(self.out.exists())
        expected = _real_spend_tx()
        saved = json.loads(self.lock.read_text())
        self.assertEqual(saved['spent_by'], expected.txid())
        self.assertEqual(saved['spend_hex'], expected.serialize().hex())

        with self.assertRaisesRegex(SystemExit, 'restored'):
            cli._sign_once(self.args, lambda *_: self.fail('signed again during recovery'))
        self.assertEqual(self.out.read_text().strip(), expected.serialize().hex())
        with self.assertRaisesRegex(SystemExit, 'already has a spend'):
            cli._sign_once(self.args, lambda *_: self.fail('signed after recovery'))

    def test_abrupt_kill_during_search_releases_lock_for_clean_retry(self):
        entered, release = self.ctx.Event(), self.ctx.Event()
        child = self.ctx.Process(target=_hold_real_lock_and_exit, args=(str(self.lock), entered, release))
        child.start()
        try:
            self.assertTrue(entered.wait(10))
            with self.assertRaisesRegex(SystemExit, 'cannot reserve'):
                cli._sign_once(self.args, lambda *_: self.fail('entered concurrently'))
            child.kill()
            child.join(10)
        finally:
            if child.is_alive():
                child.kill()
                child.join(5)
        self.assertFalse(self.out.exists())
        self.assertIsNone(json.loads(self.lock.read_text())['spent_by'])
        out, txid = cli._sign_once(self.args, lambda *_: _real_spend_tx())
        self.assertEqual(txid, _real_spend_tx().txid())
        self.assertTrue(Path(out).is_file())

    def test_empty_spend_file_refuses_resigning(self):
        self.out.write_text('')
        with self.assertRaisesRegex(SystemExit, 'already exists'):
            cli._sign_once(self.args, lambda *_: self.fail('signed with empty spend file'))

    def test_legacy_fundtx_refuses_already_spent_lock(self):
        lock = legacy_four.Lock.level(124, (59, 59, 59, 59))
        base = legacy_four.to_json(lock, 'regtest')
        change = txm.segwit_address('regtest', 0, bytes(20))
        common = ['legacy', 'fundtx', str(self.lock), '--input', '11' * 32 + ':0',
                  '--input-sats', '100000', '--value', '50000', '--change', change, '--fee', '10000']
        for label, extra, create_spend in (
            ('spent_by', {'spent_by': 'aa' * 32}, False),
            ('spend_hex_only', {'spend_hex': _real_spend_tx().serialize().hex()}, False),
            ('spend_file_only', {}, True),
        ):
            with self.subTest(label=label):
                self.out.unlink(missing_ok=True)
                rec = dict(base, **extra)
                self.lock.write_text(json.dumps(rec))
                if create_spend:
                    self.out.write_text(_real_spend_tx().serialize().hex() + '\n')
                with self.assertRaisesRegex(SystemExit, 'refusing to fund a one-time lock again'):
                    cli.main(common)


class AppInterlockAndConcurrencyTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix='pqsb-app-audit-')
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        self.vault_dir = self.home / 'vault-01'
        self.vault_dir.mkdir()
        self.lock_obj = app.LOCKS['segwit'].level(64)
        self.addr = txm.p2wsh_address('regtest', self.lock_obj.script)
        (self.vault_dir / app.FILES['lock']).write_text(
            json.dumps(app.MODES['segwit'].to_json(self.lock_obj, 'regtest'))
        )
        (self.vault_dir / app.FILES['kind']).write_text('segwit 64 regtest\n')
        (self.vault_dir / app.FILES['address']).write_text(self.addr + '\n')
        fund = txm.Tx(2, 0)
        fund.inputs.append(txm.Input('11' * 32, 0))
        fund.outputs.append((100_000, txm.script_of_address(self.addr, 'regtest')))
        self.fund = fund
        (self.vault_dir / app.FILES['funding']).write_text(fund.serialize().hex() + '\n')
        (self.vault_dir / app.FILES['outpoint']).write_text(f'{fund.txid()}:0 100000\n')
        state = patch.dict(app.STATE, home=str(self.home), folder=str(self.vault_dir),
                           network='regtest', mode='segwit', level='64')
        state.start()
        self.addCleanup(state.stop)
        app.LOCK_SEEN.clear(); app.KIND_KEPT.clear(); app.VAULT_SEEN.clear(); app.VAULT_NOW.clear()

    def test_app_fails_closed_on_corrupt_or_partial_spend_markers_and_empty_spend_file(self):
        t = _real_spend_tx(self.fund.txid(), 0, 95_000)
        lock_file = self.vault_dir / app.FILES['lock']
        spend_file = self.vault_dir / app.FILES['spend']
        base = json.loads(lock_file.read_text())

        for label, mutate, expected_problem in (
            ('non_str_spent_by', lambda d: d.update(spent_by=True), 'invalid spent_by'),
            ('blank_spent_by', lambda d: d.update(spent_by='   '), 'invalid spent_by'),
            ('non_str_spend_hex', lambda d: d.update(spend_hex=123), 'invalid spend_hex'),
            ('spend_hex_without_spent_by', lambda d: d.update(spend_hex=t.serialize().hex()), 'without its spent_by'),
        ):
            with self.subTest(label=label):
                spend_file.unlink(missing_ok=True)
                rec = dict(base)
                mutate(rec)
                lock_file.write_text(json.dumps(rec))
                s = app.state()
                self.assertIn(expected_problem, s['problem'])
                self.assertEqual(s['address'], '')
                with patch.object(app, 'run_job') as queue:
                    with self.assertRaisesRegex(ValueError, 'must not be paid'):
                        app.dispatch(app.api_spend, {'to': txm.segwit_address('regtest', 0, bytes(20)), 'fee_rate': 2})
                    queue.assert_not_called()

        # Empty 0-byte LOCK.spend.hex must fail closed in both _vault_check and not_spent()
        lock_file.write_text(json.dumps(base))
        spend_file.write_text('')
        s = app.state()
        self.assertIn('is empty', s['problem'])
        self.assertEqual(s['address'], '')
        with self.assertRaisesRegex(ValueError, 'spend is built already'):
            app.not_spent()

    def test_concurrent_http_spend_requests_allow_at_most_one_job(self):
        started, release, finished = threading.Event(), threading.Event(), threading.Event()
        calls = []

        def fake_run_job(kind, args, env_extra=None, done=None):
            with app.JOB_LOCK:
                if app.JOB['running']:
                    return 'another step is still running'
                app.JOB.update(kind=kind, running=True, code=None, log=[], started=time.time(), ended=None)
            calls.append(args)
            started.set()

            def finish():
                release.wait(5)
                with app.JOB_LOCK:
                    app.JOB.update(running=False, code=0, ended=time.time())
                finished.set()

            threading.Thread(target=finish, daemon=True).start()
            return None

        server = app.ThreadingHTTPServer(('127.0.0.1', 0), app.Handler)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            payload = json.dumps({'to': txm.segwit_address('regtest', 0, bytes(20)), 'fee_rate': 2}).encode()
            headers = {'X-Token': app.TOKEN, 'Content-Type': 'application/json'}
            statuses = []
            barrier = threading.Barrier(2)

            def post_spend():
                conn = http.client.HTTPConnection(*server.server_address, timeout=5)
                barrier.wait()
                conn.request('POST', '/api/spend', body=payload, headers=headers)
                with conn.getresponse() as res:
                    body = json.loads(res.read())
                    statuses.append((res.status, body))
                conn.close()

            with patch.object(app, 'run_job', side_effect=fake_run_job):
                t1 = threading.Thread(target=post_spend)
                t2 = threading.Thread(target=post_spend)
                t1.start(); t2.start()
                self.assertTrue(started.wait(5))
                t1.join(5); t2.join(5)
                release.set()
                self.assertTrue(finished.wait(5))
            self.assertEqual(len(calls), 1)
            self.assertEqual(sorted(code for code, _ in statuses), [200, 409])
        finally:
            release.set()
            server.shutdown()
            thread.join(5)
            server.server_close()

    def test_uncertain_broadcast_preserves_committed_spend_and_blocks_resign(self):
        app.STATE['network'] = 'main'
        lock_file = self.vault_dir / app.FILES['lock']
        rec = app.MODES['segwit'].to_json(self.lock_obj, 'main')
        addr = txm.p2wsh_address('main', self.lock_obj.script)
        fund = txm.Tx(2, 0)
        fund.inputs.append(txm.Input('11' * 32, 0))
        fund.outputs.append((100_000, txm.script_of_address(addr, 'main')))
        spend = _real_spend_tx(fund.txid(), 0, 95_000)
        raw_spend = spend.serialize().hex()
        rec.update(spent_by=spend.txid(), spend_hex=raw_spend)
        lock_file.write_text(json.dumps(rec))
        (self.vault_dir / app.FILES['kind']).write_text('segwit 64 main\n')
        (self.vault_dir / app.FILES['address']).write_text(addr + '\n')
        (self.vault_dir / app.FILES['funding']).write_text(fund.serialize().hex() + '\n')
        (self.vault_dir / app.FILES['outpoint']).write_text(f'{fund.txid()}:0 100000\n')
        (self.vault_dir / app.FILES['spend']).write_text(raw_spend + '\n')

        # Simulate uncertain/unknown/unseen broadcast outcome
        for status in (
            {'txid': spend.txid(), 'state': 'unknown', 'why': 'timeout'},
            {'txid': spend.txid(), 'state': 'unseen'},
            {'txid': spend.txid(), 'state': 'mempool'},
        ):
            with patch.object(app, 'tx_status', return_value=status):
                got = app.dispatch(app.api_spend_status, {})
            self.assertEqual(got['state'], status['state'])
            self.assertFalse((self.vault_dir / app.FILES['mined']).exists())
            self.assertEqual(app.state()['spend'], raw_spend)
            self.assertEqual(app.state()['address'], '')
            with patch.object(app, 'run_job') as queue:
                with self.assertRaisesRegex(ValueError, 'spend is built already'):
                    app.dispatch(app.api_spend, {'to': txm.segwit_address('main', 0, bytes(20)), 'fee_rate': 2, 'unmined_ok': True})
                queue.assert_not_called()


class CryptoDecompressTests(unittest.TestCase):
    def test_decompress_rejects_uncompressed_coordinates_at_or_above_field_prime(self):
        pt = next(ecc.lift_x(x, False) for x in range(1, 200) if ecc.lift_x(x, False) is not None)
        valid_uncomp = b'\x04' + pt[0].to_bytes(32, 'big') + pt[1].to_bytes(32, 'big')
        self.assertEqual(ecc.decompress(valid_uncomp), pt)
        # x = x0 + P < 2^256 satisfies y^2 == x^3 + 7 (mod P) but is invalid in secp256k1 / Bitcoin Core
        bad_x = b'\x04' + (pt[0] + ecc.P).to_bytes(32, 'big') + pt[1].to_bytes(32, 'big')
        self.assertIsNone(ecc.decompress(bad_x))
        # Find a point with y < 2^256 - P (or test y = P - 1? No, test P itself -> y = P fails y^2 = x^3 + 7 anyway,
        # so search x with small y if possible, or test (x, y) with y = P + y0 where y0 < 2^256 - P):
        # We can also test x = P (not on curve unless 7 is square mod P, wait: 7 is non-square? Let's test small y via P - y):
        self.assertIsNone(ecc.decompress(b'\x02' + (pt[0] + ecc.P).to_bytes(32, 'big')))
        # Construct explicit y_bad >= P with y_bad^2 == x^3 + 7 (mod P): pick y0 = 1 -> x^3 == 1 - 7 = -6 (mod P);
        # try small y0 until (y0^2 - 7) is a cube mod P (3 divides P - 1, ~1/3 chance -> fast!).
        for y0 in range(1, 200):
            rhs = (y0 * y0 - 7) % ecc.P
            # Check if rhs is a cubic residue: rhs^((P-1)//3) == 1 mod P
            if pow(rhs, (ecc.P - 1) // 3, ecc.P) == 1:
                # For P == 1 mod 3, find cube root via Tonelli-like or brute? Even simpler: P % 9 == 4 -> Wait check P % 9:
                # Actually we only need to check the check itself with a valid point if y0 < 2^256 - P:
                # For P % 9 == 7: (2*P - 1) // 9? Let's test directly!
                break
        # Verify y >= P check directly with exact cube root if P % 9 != 1 (for secp256k1, P % 9 == 7 -> cube root exponent (P+2)//9? Check!):
        # For P % 9 == 7: 3 * ((2*P + 1)//9) ? Let's check 3*e == 1 mod (P-1):
        # Just check if (y0^2 - 7) has a root by trying x = Gx.. or simply check y = P + y0 when (y0^2 - 7) is cube:
        # Since P = 3k + 1, if P % 9 == 7 then (P-1)//3 % 3 == 2, so e = (2*(P-1)//3 + 1)//3 -> 3e = 2(P-1)/3 + 1 -> x^3 = rhs^(2(P-1)/3 + 1) = rhs!
        e = (2 * ((ecc.P - 1) // 3) + 1) // 3
        x0 = pow((y0 * y0 - 7) % ecc.P, e, ecc.P)
        if (x0 * x0 * x0 + 7) % ecc.P == (y0 * y0) % ecc.P:
            self.assertEqual(ecc.decompress(b'\x04' + x0.to_bytes(32, 'big') + y0.to_bytes(32, 'big')), (x0, y0))
            bad_y = b'\x04' + x0.to_bytes(32, 'big') + (y0 + ecc.P).to_bytes(32, 'big')
            self.assertIsNone(ecc.decompress(bad_y))


if __name__ == '__main__':
    unittest.main()
