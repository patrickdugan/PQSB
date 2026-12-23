# EspressoSystems/PQSB Audit & Minimal Patches (`3580b12`)

Target commit: [`EspressoSystems/PQSB@3580b122962cca4089b92ae11cbd0ab1791682c5`](https://github.com/EspressoSystems/PQSB/tree/3580b122962cca4089b92ae11cbd0ab1791682c5) (original PQSB repository, not EspressoVM). All work performed strictly on local branches with disposable regtest/synthetic fixtures only; no real keys, funds, live networks, deployments, upstream interaction, or external contributor mentions.

| Workstream | Local Branch & Commit | Reviewable Patch (`git apply --reverse --check` = 0) | Key Verification |
| --- | --- | --- | --- |
| **1. Espresso core — Lean coverage & retry composition** | `lean-retry-composition` @ `c35eaf931cfabda5c1a734202dc370a203c314d4` ([branch](https://github.com/patrickdugan/PQSB/tree/lean-retry-composition)) | [commit diff `c35eaf9`](https://github.com/patrickdugan/PQSB/commit/c35eaf931cfabda5c1a734202dc370a203c314d4) (`98,954 B`) | `Paper/introspection-lean` (6,033 jobs) & `pqsb-lean` (3,636 jobs) built; `Audit.lean` (63 decls) clean; `CollectAxioms` sweep: `Introspection` `1,132/1,132`, `PQSB` `825/825` standard axioms only |
| **2. Implementation assurance** | `impl-assurance` @ `377b98a048fbe1fbe8f58a31e6a85d5d8925d662` ([branch](https://github.com/patrickdugan/PQSB/tree/impl-assurance)) | [commit diff `377b98a`](https://github.com/patrickdugan/PQSB/commit/377b98a048fbe1fbe8f58a31e6a85d5d8925d662) (`26,487 B`) | `impl_assurance.py` 13/13, `wallet_hardening.py` 61/61, `once/run/tags/pins/scan/hybrid.py`, `check-mainnet`, Bitcoin Core 26.0 `libbitcoinconsensus`, OpenSSL + BIP-143/66/173/350/RFC-6979 vectors: 0 failures |

---

# Part I — Espresso Core: Lean Coverage & Retry Composition

## 1. Cross-Document Comparison & Discrepancies

Sources compared at `3580b12`:
- Paper: [introspection-pqsb.tex](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/Paper/introspection-pqsb.tex) (2,259 lines, Sections 1–8 + Appendices A–G)
- Lean proof READMEs: [pqsb-lean/README.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/README.md) and [Paper/introspection-lean/README.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/Paper/introspection-lean/README.md)
- Security docs: [implementation-app/docs/security.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqai-btc-everything/implementation-app/docs/security.md) (and snapshots in `implementation-{main,cuda,metal}/docs/security.md`) plus [docs/tags.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqai-btc-everything/implementation-app/docs/tags.md)
- Lean declarations & audit script: [Paper/introspection-lean/Audit.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/Paper/introspection-lean/Audit.lean), `Paper/introspection-lean/Introspection/**/*.lean` (base: 59 files, 11,145 lines, 421 `theorem`/`lemma` decls), and `pqsb-lean/PQSB/**/*.lean` (22 modules + `PQSB.lean`, 10,085 lines, 559 `theorem` decls).

### Concrete Drift Found Across Documents

| Location | Reported / Written Claim | Ground Truth at `3580b12` |
| --- | --- | --- |
| [docs/security.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqai-btc-everything/implementation-app/docs/security.md#L33) | Writes forgery bound as `Q · α` | Drops `+ 1` final-output label (`(Q + 1) · α` in Theorem 2 / `Search.lean`) and omits base-layer `ε_H(Q)` and nonce `ε_ρ(Q)` terms |
| [docs/security.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqai-btc-everything/implementation-app/docs/security.md#L54) | Cites `2^-80.195 at level 80` | Stale figure from legacy unpinned 10-pos/90-comm lock (`segwit_nopins_target_80`), contradicting L7 & L21 (`2^-80.00` for current 113-comm tags lock) and L8 & L24 (`2^-80.09` for 79-comm pins lock) |
| [docs/security.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqai-btc-everything/implementation-app/docs/security.md#L62) | `"Machine-checked proofs. Not in this repository yet; they will be added."` | Contradicts L21–22 of the same file (`pqsb-lean/PQSB/MultiPins113.lean`) and both built Lean developments in-repo (also stale in `implementation-{main,cuda,metal}/docs/security.md`) |
| [pqsb-lean/README.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/README.md#L195-L196) | Says Proposition 1 in `introspection-lean` is only "for plain commitments" | Outdated: [HashChain.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/Paper/introspection-lean/Introspection/Malleable/HashChain.lean) already proves Proposition 1 for hash chains of arbitrary length `L = d + 1` (since commit `d58d59f`) |
| [pqsb-lean/README.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/README.md#L187-L194) | Notes Corollary 1 & Theorem 2 are not in `pqsb-lean` | Does not cross-reference `Paper/introspection-lean`, which proves Corollary 1 (`Introspection/Retry/`) and capped-`T` Theorem 2 (`Introspection/Script/`) |
| [pqsb-lean/README.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/README.md#L214-L215) | Says equal-subset-sizes case of Proposition 3 is "left open" by the paper | [introspection-pqsb.tex](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/Paper/introspection-pqsb.tex#L868-L873) now gives a prose bound (`Γ ≤ 5.43` at 124 bits, `≤ 4.67` at 132 bits); Appendix G ([L2257](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/Paper/introspection-pqsb.tex#L2257)) accurately notes it is prose-only |
| [pqsb-lean/README.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/README.md#L13) | Reports `558` `theorem` declarations | Actual count is `559` `theorem` declarations (`825` kernel `.thmInfo` entries including generated lemmas/defs) |
| [PQSB/Pins.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/PQSB/Pins.lean#L5) & [PinsParams.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/PQSB/PinsParams.lean#L7) | Docstrings call 105-comm layout (`MultiPins.lean`) "the current paper's" lock | Superseded by 113-comm layout in [MultiPins113.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/PQSB/MultiPins113.lean) |
| Paper Table 1 vs [docs/tags.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqai-btc-everything/implementation-app/docs/tags.md#L127) | Paper Table 1 places 95 bits (`μ = 2`) on `AllBlCllllf 422` (113-comm, `tag113_forgery_95`) | `implementation-app` builds level 95 (`cap 2`) with `AlBllCllllf 224` and levels 77/85/93 with 9-pos/82-comm `AllBlClllllf 424` (explicitly unformalized in Lean) |
| Paper Appendix A.4 vs [PQSB/Params.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/PQSB/Params.lean) | Table lists `Δ_54 ≈ 2^-121.42` alongside `Δ_55..Δ_59` | Standalone theorems exist only for `Delta_55`..`Delta_59` (though `excNum 54` is evaluated inside `ppt_target_95`/`96` and `tag113_forgery_95`/`96`) |
| `pqsb-lean` audit script | README mentions `Lean.collectAxioms` / `leanchecker` out of band | No in-repo `Audit.lean` exists in `pqsb-lean` (unlike `Paper/introspection-lean/Audit.lean`) |

---

## 2. Inventory: Theorem 2, Corollary 1, `CurveData`, and Remaining Arithmetic Assumptions

### A. Theorem 2 (`thm:script`) Step-by-Step Coverage

| Component | Baseline `3580b12` Status | Added by `RetryComposition.lean` (`c35eaf9`) | Still Outside Lean |
| --- | --- | --- | --- |
| **Abstract composition** | Missing (coupled only inside `Script.Construction.unforgeable`) | `AbstractRetryModel.compose_total`, `AbstractRetryModel.compose` (explicit `ε_ρ`, `Γ*(ε_base + ε_hid) + failRate^T * ε_bot`, `ε_search`) | — |
| **Step 1 (Fresh labels / nonce coupling)** | `Script.Construction.step1`, `bad_bound` — **worst-case cap `T` only**: `(Qc·T + T(T-1)/2)/\|R\|` (`bad` checks all `j : Fin T`) | `step1_stopped` (via `seqSwap` composition of per-round involutions), `badUpto_bound`, `badUpto_expected_bound`, `badUpto_expected_exp` (`(Qc·E[T_ρ] + E[T_ρ(T_ρ-1)]/2)/\|R\|`), `badUpto_uniform_bound` (`(Qc/θ + 1/θ²)/\|R\|`) | Unbounded `T → ∞` limit |
| **Step 2 (Base-signature reduction `B₁`, `B₂`)** | `Script.Construction.step2`, `rounds_dominated` — `ε_hid = 0`, **un-decayed** `+ 1 · Adv(B₂)` | `rounds_dominated_decay`, `step2_decay` — exponential timeout decay `(1 - θ)^T · Adv(B₂)` under `θ ≤ Pr[round succeeds]` | Nonzero `ε_hid` inside concrete `Script.Construction` (carried abstractly in `AbstractRetryModel.compose`; PQB only) |
| **Step 3 (Adaptive variant search)** | `Script.Construction.step3` (`introspection-lean`) and `PQSB.Strategy.search_bound`, `legacy_search_bound` (`pqsb-lean`) — `(Qc + 1)·α` | Preserved unchanged; composed into `unforgeable_expected`, `unforgeable_uniform`, `retry_compose_assumed`, `retry_compose_budgeted` | — |
| **Query accounting (`B₁`, `B₂`)** | `Script.Construction.simReduction_within` (`Qh + Qs`), `botReduction_within` (`Qh`) | Composed directly in `retry_compose_budgeted` against universally quantified query-budgeted `Malleable.Adversary`s | Wall-clock / RAM runtime bounds |
| **End-to-end instantiation** | `Script/Toy.lean` toy instance only | Preserved unchanged | Composing `Script.Construction` with `Malleable.HashChain` (Prop 1), `PQSB.Simulate` (Prop 3), and `PQSB.MultiPins113`/`Legacy` in one single theorem |

### B. Corollary 1 (`cor:retry` — Construction 1, `Introspection/Retry/`)

All finite-cap `T ≥ 1` forms are **proved** in `Paper/introspection-lean/Introspection/Retry/` over `Collision.Scheme` (lazy shared puzzle table):
- Capped form: `Retry.retry_bound`, `Retry.corollary_one` (`θ⁻¹ · Adv_1round + (q·T + T(T-1)/2)/|R|`).
- Stopping-time expectation form: `Retry.retry_bound_expected`, `Retry.corollary_one_expected` (`(q·E[T_ρ] + E[T_ρ(T_ρ-1)]/2)/|R|`, with `Retry.roundsMean_le`).
- Cap-independent geometric form: `Retry.roundsMean_id_le` (`E[T_ρ] ≤ θ⁻¹`), `Retry.roundsMean_sq_le` (`E[T_ρ(T_ρ-1)] ≤ 2/θ²`), `Retry.retry_bound_uniform`, `Retry.corollary_one_uniform` (`(q/θ + 1/θ²)/|R|`, independent of `T ≥ 1`).
- Simulated `θ` bound: `Retry.roundSuccess_ge`, `Retry.corollary_one_simulated` (`θ = (1 - (1 - 1/D)^B)^k - γ`).
- **Not formalized:** the unbounded limit `T → ∞` itself.

### C. `CurveData` ([pqsb-lean/PQSB/ECDSA.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/PQSB/ECDSA.lean)) & Remaining Arithmetic Assumptions

`CurveData q E` axiomatizes a group interface rather than constructing secp256k1 points:
- **Hypotheses inside `CurveData q E`:** `[Fact q.Prime]`, `[AddCommGroup E]`, `[Module (ZMod q) E]`, `G : E` with `G ≠ 0`, `xc : E → ZMod q` with `xc (-U) = xc U`, cutoff `c : ℕ`, finite fiber map `fib : ZMod q → Finset E` with `mem_fib : U ∈ fib (xc U)` and `card_fib : (fib x).card ≤ if x.val < c then 4 else 2`.
- **Additional hypotheses passed to every secp256k1 theorem** (`lemma1_secp`, `segwit_nopins_secp`, `arranged_secp`, `pinned_secp`, `tagged_secp`, `tag113_forgery_*`): `[Fact secpQ.Prime]`, `hr : C.r.val = secpR`, `hc : C.c = secpP - secpQ`, and existence of an elliptic-curve `CurveData secpQ E` instance. ([PQSB/Toy.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/pqsb-lean/PQSB/Toy.lean) checks satisfiability only via non-curve `U ↦ U²` on `ZMod q` with `c = 0`.)
- **Independent Python check performed (outside Lean):** confirmed `secpP` and `secpQ` pass Miller-Rabin primality; `R = (2⁻¹ mod q)·G` on `y² = x³ + 7 (mod secpP)` satisfies `R + R = G`, `R.x == secpR == 0x3b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63` (166 bits → 21-byte DER `r`), `secpR ≥ secpP - secpQ`, and `secpQ - secpR ≥ secpP - secpQ`.
- **Remaining arithmetic / modeling assumptions not checked in Lean:**
  1. Primality of `secpP`, `secpQ` and secp256k1 elliptic-curve group law + `x(G/2) = secpR`.
  2. SHA-256 mod-`q` reduction bias (`< 2^-127.65`, paper Remark / §5).
  3. Zero-key redraw corrections (`2h/q`, `(1 - 2h/q)^-1`, `< 2^-203`).
  4. Bucketed scalar conditional min-entropy (`χ = 244.99` / `249.36` bits) and PQSB-legacy numerical trial counts (`2^28.71`, etc.).
  5. Reused-subset-hash correction (`δ`, `Ψ_+`), correlated equal-subset-sizes `(4,4,4)` bound (`Γ ≤ 5.43` at 124 bits, `≤ 4.67` at 132 bits), and slot-factor multiplication.
  6. Lemma 2 / SegWit stack soundness, variable `OP_ROLL` out-of-pool rejection, and Bitcoin Core consensus Script interpreter semantics.
  7. Predictable locktime/sequence nonces (Remark 2) and multi-spend degradation (`r ≥ 2`).

---

## 3. Claim Classification: Proved vs. Assumed vs. Empirical vs. Prose-Only

| Category | Claims in Repo & Paper |
| --- | --- |
| **Proved (Machine-Checked in Lean 4.36.0, Standard Axioms Only)** | • Construction 1 one-round bound (`Introspection.theorem_five`, Claims 1–4, `Cost`, `Tapes`) and finite-cap `T ≥ 1` retry Corollary 1 (capped, expectation, cap-independent geometric, simulated `θ`).<br>• Proposition 1 (`Malleable.CommitReveal` plain commitments; `Malleable.HashChain` arbitrary length `L = d + 1` with level-separated random oracles).<br>• Theorem 2 (`Script.Construction.unforgeable` capped-`T`, plus **newly added** `AbstractRetryModel.compose`, `step2_decay`, `step1_stopped`, `unforgeable_expected`, `unforgeable_uniform`, `retry_compose_assumed`, `retry_compose_budgeted`).<br>• `pqsb-lean`: DER encoding & length bounds (`DER`, `Distance`), `Lemma1` fiber/signature-validity bounds given `CurveData`, `Search` adaptive `(Q+1)·α` bound, `Counting`/`Packing`/`Shared`/`Alpha`/`Legacy`/`Pins*`/`MultiPins`/`MultiPins113` exact rational/integer `decide +kernel` security-level bounds (`segwit_nopins_*`, `arranged_*`, `pinned_*`, `tagged_*`, `tag113_forgery_*`), `Simulate` (Prop 3 for distinct subset sizes), `Work`/`Resources`/`PinsResources`. |
| **Assumed (Explicit Hypotheses or Model Axioms)** | • Classical finite-domain random-oracle model (`H`, `chal`, `ρs` independent uniform finite tables).<br>• `[Fact secpQ.Prime]`, `CurveData secpQ E` existence with `hr : C.r.val = secpR` and `hc : C.c = secpP - secpQ`.<br>• Uniform fresh-round success lower bound `θ` (stopping assumption in Corollary 1 & `unforgeable_uniform`/`step2_decay`).<br>• Zero hidden oracle inputs (`ε_hid = 0`) in concrete `Script.Construction` theorems.<br>• Explicit `ε_ρ`, `ε_sim`, `ε_bot`, `ε_hid`, `ε_search` hypotheses in `AbstractRetryModel.compose`, `retry_compose_assumed`, `retry_compose_budgeted`.<br>• Underlying base-primitive hardness (SHA-256 / RIPEMD-160 preimage & collision resistance, secp256k1 hardness) — **not proved** in Lean. |
| **Empirical (Measured / Simulated / Benchmarked)** | • Monte Carlo signer completeness fractions `p_val`, `f`, `p_tot` and tag-distribution simulations (`research/tagfirst/`).<br>• Solver signing speeds (CPU / CUDA / Metal benchmarks) and hardware cost / watt / USD projections.<br>• Economic comparisons against Bitcoin mining block rewards.<br>• Testnet/mainnet broadcast transactions (`mainnet/*.hex`) verified via Bitcoin Core `libbitcoinconsensus`. |
| **Prose-Only (Informal Paper Proofs / Unformalized Arguments)** | • Unbounded `T → ∞` limit of retry signers (both Corollary 1 and Theorem 2).<br>• End-to-end composition stitching `Script.Construction` + `Malleable.HashChain` + `PQSB.Simulate` + `PQSB.MultiPins113`/`Legacy` into one unified theorem.<br>• Equal-subset-sizes `(4,4,4)` `Γ ≤ 5.43 / 4.67` bound (§5.2.6), reused-subset-hash `δ`/`Ψ_+`, SHA-256 mod-`q` bias, zero-key redraw factor, bucketed `χ` min-entropy.<br>• Lemma 2 / SegWit stack soundness, Bitcoin consensus Script semantics, Remark 2 predictable nonces.<br>• `implementation-app` alternate tag layouts (`AlBllCllllf 224` at 95 bits; `AllBlClllllf 424` 9-pos/82-comm at 77/85/93 bits).<br>• Quantum security estimates (Grover/BHT query scaling and post-quantum security-bit claims). |

---

## 4. Formalized Abstract & Stopping-Time Retry Composition (`c35eaf9`)

Added [RetryComposition.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/Paper/introspection-lean/Introspection/Script/RetryComposition.lean) (0 errors, 0 warnings, 0 `sorry`), imported by [Introspection.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/Paper/introspection-lean/Introspection.lean), audited in [Audit.lean](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/Paper/introspection-lean/Audit.lean), and summarized in [Paper/introspection-lean/README.md](https://github.com/patrickdugan/PQSB/blob/lean-retry-composition/Paper/introspection-lean/README.md). Zero existing theorem signatures were modified.

### Key Declarations Added
1. **Abstract retry composition:**
   - `AbstractRetryModel.compose_total` and `AbstractRetryModel.compose`: under explicit coupling (`realWin → idealWin ∨ nonceBad`) and dichotomy (`idealWin → baseBad ∨ varWin`) on `support world`, composes assumed bounds `ε_ρ`, `Γ · (ε_base + ε_hid) + failRate^T · ε_bot`, and `ε_search` into `Pr[realWin] ≤ Γ · (ε_base + ε_hid) + failRate^T · ε_bot + ε_ρ + ε_search`.
2. **Exponential timeout decay on Step 2:**
   - `Construction.rounds_dominated_decay` and `Construction.step2_decay`: under `θ ≤ Pr[w ← W; (c.search H k w).isSome]`, tightens the all-rounds-fail penalty from `+ 1 · Adv(B₂)` to `+ (1 - θ)^T · Adv(B₂)`.
3. **Stopping-time Step 1 coupling:**
   - `Construction.stepSwap` / `seqSwap`: finite sequential composition of per-round involutions (preserving the uniform joint measure on `(M × R → W) × (Fin (T + 1) → W)` while avoiding non-involutivity of a one-shot `ws`-dependent swap).
   - `Construction.step1_stopped`, `badUpto_bound`, `badUpto_expected_bound`, `badUpto_expected_exp`, `badUpto_uniform_bound`: charges nonce collisions and pre/post query hits only through `idealStopIdx`, establishing `E[T_ρ] ≤ θ⁻¹` (`scriptRoundsMean_id_le`) and `E[T_ρ(T_ρ - 1)] ≤ 2/θ²` (`scriptRoundsMean_sq_le`).
4. **Composed Theorem 2 forms:**
   - `Construction.unforgeable_expected`: `Adv(T + 1, A) ≤ Γ·Adv(B₁) + (1 - θ)^(T + 1)·Adv(B₂) + (Qc·E[T_ρ] + E[T_ρ(T_ρ - 1)]/2)/|R| + (Qc + 1)·α`.
   - `Construction.unforgeable_uniform`: cap-independent geometric nonce bound `(Qc·θ⁻¹ + θ⁻¹·θ⁻¹)/|R|` + `(1 - θ)^T·Adv(B₂)` for every finite `T ≥ 1`.
   - `Construction.retry_compose_assumed`: explicitly assumes `ε_ρ` on `badUpto` and `ε_sim`, `ε_bot` on `B₁`, `B₂`.
   - `Construction.retry_compose_budgeted`: combines `unforgeable_uniform` with `simReduction_within` (`Qh + Qs`) and `botReduction_within` (`Qh`) for universally quantified query-budgeted base adversaries.

### Dependence Assumptions, Stopping Assumptions, and Non-Claims
- **Dependence assumptions:** `H : X → V`, `chal : M × R → W`, and `ρs : Fin (T + 1) → R` are mutually independent uniform finite tables/tuples; `c.search H k w` depends on `(m, ρ)` solely through `w = chal (m, ρ)` (`ε_hid = 0` in concrete `Script.Construction`; carried explicitly in `AbstractRetryModel.compose`); conditioned on `(H, k)`, fresh challenges `ws j` are i.i.d. uniform on `W`.
- **Stopping assumptions:** Signer executes at most a finite cap `T ≥ 1` (or `T + 1`) rounds, stops at the first succeeding round, and returns `none` (`⊥`) if all rounds fail; adversary may continue after `none`. `unforgeable_uniform` and `retry_compose_budgeted` require a uniform per-round success lower bound `θ` across all supported `(H, k)` and yield a cap-independent bound for every finite `T ≥ 1`, without formalizing the unbounded limit `T → ∞`.
- **Explicit non-claims:** These theorems are classical, finite-domain probability inequalities in `ℝ≥0∞`. They do **not** prove computational hardness of SHA-256, RIPEMD-160, or secp256k1, do **not** prove Bitcoin Script consensus soundness, and make **no quantum-security claim**.

### Full Axiom Audit Results

| Scope | Build Status | Audit Method | Checked | Unexpected Axioms | Axioms Observed |
| --- | --- | --- | ---: | ---: | --- |
| `Paper/introspection-lean/Audit.lean` | `lake build` OK (6,033 jobs) | `lake env lean Audit.lean` | 63 decls (46 base + 17 new) | **0** | `propext`, `Classical.choice`, `Quot.sound` |
| Entire `Introspection` namespace | Built | `Lean.collectAxioms` sweep | **1,132** theorems | **0** | `propext` (848), `Quot.sound` (661), `Classical.choice` (446) |
| Entire `PQSB` namespace (`pqsb-lean`) | `lake build` OK (3,636 jobs) | `Lean.collectAxioms` sweep | **825** theorems | **0** | `propext` (659), `Quot.sound` (513), `Classical.choice` (480) |

---

# Part II — Implementation Assurance Audit (`377b98a`)

## 1. Existing One-Time Signing Interlock & Issue #21 Context
- **Issue #21 (CLOSED):** *"Proposition 1 for hash chains and about 150 bits per key at rest (classical forgers, random-oracle model): Lean proofs and exact statements"* — tracks Lean formalization of Proposition 1 and keygen redraw gaps (`legacy_four.py:99-108`, `p2wsh.py:69`), not the signing interlock. Related open issues: **#17** (docs follow-up for unmerged `--encrypt` PR #16 — confirmed zero encryption/KDF code at `3580b12`), **#10/#51/#52/#57** (OTS reuse/RBF/watchtower/P2A+TRUC hazards and `r ≥ 2` degradation).
- **Interlock architecture at `3580b12`:**
  - `qsb2/cli.py` (`_signing_lock`, `_sign_once`): resolves `os.path.realpath`, acquires non-blocking OS lock (`msvcrt.locking(LK_NBLCK)` Windows / `fcntl.flock(LOCK_EX|LOCK_NB)` POSIX) on `LOCK.json.signing.lock`, checks `spent_by` and `os.path.lexists(LOCK.spend.hex)`, runs `build(a, d)` inside `solver.signing_jobs(path)`, atomically commits `spent_by` + `spend_hex` to `LOCK.json` (`mkstemp` + `fsync` + `MoveFileExW(REPLACE_EXISTING|WRITE_THROUGH)` / `os.replace` + dir `fsync`), then atomically publishes `LOCK.spend.hex`.
  - `tools/pqsb_app.py`: serializes vault operations under `VAULT_LOCK` + `JOB_LOCK`, validates vault state via `_vault_check`/`sound_vault()`, delegates signing to `python -m qsb2 ... spend`.
  - **Honest bypass boundaries:** In-memory library functions (`p2wsh_build_spend`, `legacy_build_spend`, `Lock.search`, `legacy_four.search`) are stateless with no file interlock. CLI `cmd_legacy_fundtx` lacked spent checks (fixed in `377b98a`).

## 2. Durable Reservation, Recovery & Rollback Boundary
- **Pre-commit crash (`SIGKILL` / power loss during search):** No `spent_by` persisted yet (no openings published), OS releases `_signing_lock`, retry succeeds cleanly. *Caveat:* `LOCK.json.jobs/*.qsbjob` (containing plaintext `lock.s`) persists after hard kill until next signing run cleans the jobs directory.
- **Crash between `LOCK.json` commit and `LOCK.spend.hex` publish:** Verified via child `os._exit(79)` test — on restart `pqsb_app` surfaces committed `spend_hex`, hides funding address, and refuses re-signing; CLI restores exact validated `LOCK.spend.hex` without re-signing.
- **Concurrent requests:** Two simultaneous HTTP `POST /api/spend` yield `[200, 409]` (at most 1 job); `msvcrt.locking` blocks concurrent cross-process/cross-thread CLI invocations with case-normalized `realpath`.
- **Uncertain broadcast (`unknown`/`unseen`/`mempool`):** Committed spend remains durably locked in `LOCK.json` + `LOCK.spend.hex` for rebroadcast; `FUNDING_MINED` is in-memory only and fails closed on restart.
- **Local durability ≠ rollback protection:** Atomic local files + OS locks protect against crashes, concurrent signing, and partial rollback of `LOCK.json` beside an existing `LOCK.spend.hex`. They **cannot** detect full-directory rollback via disk/VM snapshots, ZFS/APFS/Btrfs/VSS clones, cloud-sync/Time Machine restore, or copying an unspent vault directory to another host. Preventing cross-snapshot/cross-host double-signing requires operational discipline or external hardware/monotonic-counter state.

## 3. Inventories: Plaintext Storage, RNG, Logging/Backup & Reproducible-Build Provenance
- **Plaintext storage:** `LOCK.json` (scalars `s`, legacy `x`, ECDSA `key`) and `DEPOSIT.key.json` are unencrypted plaintext JSON (`0o600` POSIX; NTFS user-profile ACLs on Windows). No `--encrypt`/KDF/cipher exists at `3580b12`. Plaintext secrets also transiently appear in `.pqsb-*` temps (`0o600`), `LOCK.json.jobs/*.qsbjob` (`0o600`), and session `TOKEN` in `pqsb-open-*.html` (`0o600`, 60s TTL) + browser URL history (`/?t=<TOKEN>`).
- **RNG sources:** All keygen/scalars/tokens use OS CSPRNG (`secrets.SystemRandom`, `secrets.randbelow`, `secrets.token_urlsafe`, `os.urandom`); ECDSA nonces use deterministic RFC 6979 HMAC-SHA256. Non-cryptographic PRNGs (`random.Random`, `<random>`, `Math.random`) appear only in simulations, tests, and the toy explainer.
- **Logging / network / backup exposure:** HTTP access logs suppressed; `pqsb_app.py` prints session token URL to stdout; `JOB['log']` truncates >=200-char hex runs and logs only scalar *indices* (`sol["pick"]`); 500 responses return `f'{type(e).__name__}: {e}'`; `qsb2/rpc.py` hides `.cookie` and blocks redirects; explicit Fetch/Check queries `mempool.space` with txids; Explorer loads full `quantum.espressosys.com/index.json` into a sandboxed `connect-src 'none'` iframe. `.gitignore` excludes vault/job/lock files, but backups/cloud-sync can still duplicate secrets or roll back spent state.
- **Reproducible-build provenance:** Python stdlib only (`>=3.12`, no lockfile); `verifier/Cargo.lock` (v4) pins exact crates + SHA-256 checksums (`bitcoinconsensus 0.106.0+26.0`, `hex 0.4.3`), but lacks `rust-toolchain.toml`, omits `--locked` in docs, embeds C/C++ Bitcoin Core 26.0 with unpinned host C++ compiler, and requires `-DSECP256K1_STATIC -DENABLE_MODULE_ELLSWIFT=1` on Windows MSVC; `solver/build.sh` uses unpinned host compilers (`g++`/`clang++`/`nvcc`/`xcrun`) with host-CPU-conditional flags and no SLSA/reproducibility flags.

## 4. Cryptographic Hygiene & Independent Public-Vector Checks
- `qsb2/ecc.py` is pure-Python variable-time secp256k1 + RFC 6979 + BIP-66 + low-S (explicitly non-constant-time, unsuitable against local timing side channels compared to `libsecp256k1`/`rust-bitcoin`).
- **Consensus mismatch found & fixed (`qsb2/ecc.py:165-166`):** 65-byte uncompressed pubkey `decompress` checked `y² ≡ x³ + 7 (mod P)` without enforcing `x < P` and `y < P`, accepting `(x₀ + P, y₀)` that OpenSSL and `libsecp256k1` reject.
- **Other documented limitations:** `ecc.sign` asserts `r and s` instead of looping per RFC 6979 §3.2h (`~2^-256` edge); `script.py` relies on OpenSSL `ripemd160` provider; `tx.py` implements `SIGHASH_ALL` only; `verifier` uses `VERIFY_ALL_PRE_TAPROOT` (matching legacy + P2WSH v0 scope).
- **Independent vector verification:** 0 failures across SEC2 params, 100-key bidirectional OpenSSL (`cryptography 50.0.2`) cross-checks, RFC 6979 secp256k1 vectors, BIP-66 positive + 12 malformed DER vectors, verbatim BIP-143 P2WPKH/legacy/P2SH-P2WPKH preimage/sighash/signature vectors, BIP-173/350 Bech32/Bech32m vectors, uncompressed `x ≥ P`/`y ≥ P` rejection, and all 4 `mainnet/*.hex` spends + tampered-locktime rejections under Bitcoin Core 26.0 `libbitcoinconsensus`.

## 5. Minimal Defensive Patch (`377b98a`, 4 files, +424/-10)
1. [qsb2/cli.py](https://github.com/patrickdugan/PQSB/blob/impl-assurance/pqai-btc-everything/implementation-app/qsb2/cli.py): `_sign_once` fails closed before creating `.signing.lock` on missing lockfile; rejects corrupt/non-dict JSON, non-string/blank `spent_by`, non-string `spend_hex`, and `spend_hex` without `spent_by`; validates `spend_hex` (valid ASCII hex + `parse_tx().txid() == spent_by` when parseable) before restoring `LOCK.spend.hex`. `cmd_legacy_fundtx` refuses to fund an already-spent lock or one beside `.spend.hex`.
2. [tools/pqsb_app.py](https://github.com/patrickdugan/PQSB/blob/impl-assurance/pqai-btc-everything/implementation-app/tools/pqsb_app.py): `_vault_check` fails closed on invalid/non-string spend markers, `spend_hex` without `spent_by`, and 0-byte/whitespace existing `LOCK.spend.hex`; `not_spent` checks `os.path.lexists(path('spend'))`.
3. [qsb2/ecc.py](https://github.com/patrickdugan/PQSB/blob/impl-assurance/pqai-btc-everything/implementation-app/qsb2/ecc.py): `decompress` enforces `pt[0] < P and pt[1] < P` on 65-byte uncompressed keys.
4. [tests/impl_assurance.py](https://github.com/patrickdugan/PQSB/blob/impl-assurance/pqai-btc-everything/implementation-app/tests/impl_assurance.py): 13 disposable regtest/synthetic regression tests covering missing lock, corrupt/partial markers, invalid restore hex, `os._exit` crash-after-commit recovery, abrupt kill lock release + retry, empty `LOCK.spend.hex`, `legacy fundtx` spent refusal, concurrent HTTP `POST /api/spend`, uncertain broadcast durability, and `ecc.decompress` bounds.
