# Erdős Problem #404 (`parts.iii`) — Disjoint Factorial Covers through Height 10, Interpolation Obstructions, and Spectral Reduction at $p = 53$

> **Scope, up front.** **Erdős Problem #404 (`parts.iii` / Question 3) remains OPEN.**
> Nothing in this repository proves the existence of an infinite strictly increasing sequence $a_1 < a_2 < \cdots$ with $v_p(\sum_{i \le k} a_i!) \to \infty$ for any prime $p$.
> What this repository packages and deterministically verifies are **partial computational certificates, structural obstructions, and exact conditional reductions** at $p = 53$, together with independent C/C++ replays and planted-fault self-tests. No Lean 4 formalization is claimed here.

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**License:** Apache-2.0 (`LICENSE`)  
**Formal target statement:** `Erdos404.erdos_404.parts.iii` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/46eee3e1f196a93e6e39056e7ca5157b0280baca/FormalConjectures/ErdosProblems/404.lean) (blob `e474a3ca94982dd7d140c29507d8aa0716cb295d`):
```lean
def partialSum (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (u i).factorial

theorem erdos_404.parts.iii : ∃ p : ℕ, p.Prime ∧ ∃ u : ℕ → ℕ,
      StrictMono u ∧ 1 ≤ u 0 ∧
        Tendsto (fun n => padicValNat p (partialSum u n)) atTop atTop
```

---

## Summary of Results

### 1. Uniform disjoint factorial covers through height $h = 10$ at $p = 53$ (`lifts/`, `windows_h5_h8/`)

* **Heights $5 \le h \le 8$** ([`docs/disjoint_windows_h5_h8.md`](docs/disjoint_windows_h5_h8.md), [`windows_h5_h8/verify_404_c.py`](windows_h5_h8/verify_404_c.py)):
  * Explicit disjoint full covers for every valuation jump of height $h \in \{5, 6, 7, 8\}$ uniformly in the endpoint (`windows_h5_h8/witnesses.txt`, 11,790 masks, SHA-256 `eb3c262084a4e1f6e65f4da4a62de6a6564392d9d61bf335f25bf61e744d4ab3`).
  * Verifies both parity hypotheses of the deepest Open Math Agents (OMA) reduction at heights $5$ and $6$, and directly establishes full coverage at heights $7$ and $8$, extending any prescribed subset of $\{1,\dots,44\}$ to a finite factorial sum divisible by $53^{63{,}456{,}992{,}150{,}032}$.
* **Heights $h = 9, 10$** ([`docs/disjoint_lifts_h9_h10.md`](docs/disjoint_lifts_h9_h10.md), [`lifts/verify_404_r2_lifts.py`](lifts/verify_404_r2_lifts.py)):
  * Two-digit-at-a-time uniform full covers (`lifts/masks.txt`, **94,591 masks**, SHA-256 `72e77b3551bbd4528b39f7885a91d71cbdc2adceaa5b226a425276d3e9b41de8`) verified over every endpoint multiplier $u \bmod 53^d$ ($d \in \{1, 2\}$, including $u \equiv 0 \pmod{53}$).
  * Combined with heights $1\text{–}8$, this extends any prescribed subset of $\{1,\dots,44\}$ (in particular starting with $1!$) to a finite factorial sum divisible by $53^{K_*}$, where
    $$K_* = v_{53}\bigl((53^{11} - 53)!\bigr) = 178{,}250{,}690{,}949{,}465{,}222.$$
  * Formulates a relaxed sufficient fiber-surplus condition `(F')` starting at height $h = 11$ (29 intervals per digit, exact tail loss $506571076113964/3299763591802133 \approx 0.1535 < 4/25$, entropy margin $251/46800$). Condition `(F')` remains **unproved**.

### 2. Interpolation bounds and structural obstructions for actual factorials (`docs/disjoint_lifts_h9_h10.md`, `docs/disjoint_windows_h5_h8.md`)

* **Rising-factorial interpolation lemma (prose proof; small-prime exhaustive probes verified in `independent_checks/ref_r2_probe.c`):**
  Let $g(X) = \sum_{i=0}^{K-1} c_i \prod_{a=1}^i (X - K + a)$ with $c_i \in \{-1, 0, 1\}$ and $c_0 = \pm 1$. At $p = 53$ ($B = 42$, since $55! < 53^{43}$), for any $x \ge 1$, the solutions $53^x \mid g(E)$ among $53 \mid E$ occupy at most $42$ residue classes modulo $53^{\lceil x/42 \rceil}$.
  * Consequence for fixed-menu lifting: covering all endpoints in the last interval of the original height-9 schedule requires at least $\lceil 52 \cdot 53^{10} / 42 \rceil = 216{,}527{,}344{,}262{,}063{,}775$ distinct signed differences.
* **Exponential-width necessity for disjoint single-digit high-digit corrections (prose proof):**
  For every $h \ge 9$, there exists an exact-height-$h$ endpoint $E$ such that every single-digit correction with $20000h \le K \le 53^h$ has more than $K/10^4$ nonzero coefficients (exact rate slack $5/(53\cdot 42) - 17/10^4 = 6079/11130000 > 1/2000$). Consequently, **any scheme that sets $\ge h/2$ high digits by pairwise disjoint single-digit corrections** requires width $\ge (D/(D-1))^{h/2 - o(h)}$ ($D = 10^4$), even allowing adaptive endpoint-dependent interleaving.
  * *Honest scope:* This is a lower bound for pairwise-disjoint single-digit correction schemes only. It is **not** a general lower bound on the width needed for full coverage `Cov(N, E)`, and does not apply to a single group correcting many digits jointly.
* **Additional obstructions (`docs/disjoint_windows_h5_h8.md` §§3–4):**
  * *Refutation of naive arbitrary-site pigeonhole:* At $E = 53^2$, the 7 offsets $\{0, 5, 16, 18, 35, 41, 48\}$ in row 1 yield $128 > 2\cdot 53$ subsets with 21 singleton fibers, 30 doubleton fibers, and **zero** triples.
  * *Bounded local precision countermodel:* Replacing $n!$ by $p^{v_p(n!)}$ times the least positive representative of its $p$-adic unit mod $p^q$ preserves every finite window certificate up to relative precision $q$ while defeating convergence to $0$ at $E = p^{q+2}$.
  * *Linear-width disjoint-span exclusion:* At $d = 600$ and linear span $L = 31{,}800$, disjoint spans would force width $\le 106$ with $31800^{106} < 53^{300}$.

### 3. Exact rational spectral reduction & finite-horizon random-origin coverage at $p = 53$ (`spectral/`, `docs/spectral_reduction.md`)

* **Two disjoint full covers through height $5$:**
  * Singletons $[2,17], [18,33]$ each cover $53^2$; $[2,22], [23,43]$ each cover $53^3$.
  * Four-row groups at multiples of $53^3$: first row $E-4p$ covers $53^3$ on both parities; last row even covers $53^4$ completely while odd misses $1822$ residues, which are filled using pair shifts $\{0,52\}$ (shift $4{,}773{,}426$ at $u=0$) and $\{10,28\}$ (needed at $14$ values of $u \bmod 53$); middle rows supply digit $7$ via **463 verified masks** (`242` side 0, `221` side 1, `spectral/masks.txt`, SHA-256 `3985c4248cc951d049b619910924ef834f5adba85f71b571422b984c00fb9ecd`, 5,618 projection conditions).
* **Explicit branch separation ($11! > 53^4$) and finite-horizon random-origin coverage (prose theorem with finite certificates verified):**
  * At ordinary singletons ($h \le 2$), $11! > 53^4$ forces at most one quiet continuation (independently checked by brute force over all $b \in [1, 53^4)$ in `independent_checks/ref_r2_probe.c`: $\min_b \max_{i \le 11} \|z_i\| = 876721/7890481 \ge 1/12$ at $b = 322{,}560$).
  * Joint exceptional list bound $\le 53^{s/250}$ for every tested length $s \ge 53^5 = 418{,}195{,}493$.
  * *Finite-horizon random-origin theorem (`docs/spectral_reduction.md` §§2–5):* For $p = 53$, $5 \le R \le R_* = 416{,}000{,}000$, $N = 53^R$, $K = v_{53}((53N)!)$, and $A$ uniform mod $53^K$ among multiples of $53^{R+1}$ with $v_{53}(A+53N) = R+1$, the subset sums of $(A+i)!/A!$ ($2 \le i < 53N$) cover $\mathbb{Z}/53^K$ with probability $> 1 - 53^{-100000}$ (exact slack $199 \cdot 53^5 - 200(R_* + 100002) = 902{,}707$).
* **Honest limitation (`docs/spectral_reduction.md` §6):** This covers **random, astronomically large origins** over a **finite horizon** and gives **no guarantee at $A = 0$**. Section 6 proves that even a single exceptional class recurs inside every root $R \ge k$, defeating simultaneous avoidance forever. Closing `parts.iii` via the spectral route requires the **unproved per-origin uniform weight bound `(W)`**, which is the same per-origin Fourier-mass barrier left open in Wang's work.

---

## What Is Mechanically Verified vs. Prose

| Component | Status | Verification artifact |
|---|---|---|
| Heights 5–8 covers, OMA parity checks ($h=5,6$), $K_* = 63{,}456{,}992{,}150{,}032$, $E=53^2$ counterexample, adaptive arithmetic ($h \le 40$) | **Mechanically verified** (Python + C++ record crosscheck + 9 planted faults) | `windows_h5_h8/verify_404_c.py`, `windows_h5_h8/replay.cpp` |
| Heights 9–10 two-digit covers (94,591 masks), $K_* = 178{,}250{,}690{,}949{,}465{,}222$, menu lower bound, allocation arithmetic ($h \le 40$) | **Mechanically verified** (Python + C++ record crosscheck + 11 planted faults) | `lifts/verify_404_r2_lifts.py`, `lifts/replay.cpp` |
| Spectral two-cover anchors through $h=5$ (463 masks, 5,618 projections), R1 separation min ($879843/7890481$), scale budgets & slack ($902{,}707$) | **Mechanically verified** (Python + C record crosscheck + 12 planted faults + independent byte-array DP) | `spectral/verify_404_r2.py`, `spectral/replay.c`, `independent_checks/ref_r2_covers.c` |
| Quiet-row separation ($b \in [1, 53^4)$) & small-prime interpolation checks ($p \in \{3, 5, 7\}$) | **Mechanically verified** (independent C brute force) | `independent_checks/ref_r2_probe.c` |
| Spectral induction & finite-horizon random-origin coverage (`docs/spectral_reduction.md` §§3–5) | **Prose proof** (cross-family audited; not Lean-formalized) | `docs/spectral_reduction.md` |
| Interpolation lemma, generic-endpoint sparsity, disjoint-correction width lower bound (`docs/disjoint_lifts_h9_h10.md` §3) | **Prose proof** (cross-family audited; not Lean-formalized) | `docs/disjoint_lifts_h9_h10.md` |
| Per-origin weight bound `(W)`, fiber-surplus `(F')`, and `erdos_404.parts.iii` | **OPEN** | See [`CONTINUE_PROMPT.md`](CONTINUE_PROMPT.md) |

---

## Quick Verification

Requires only Python 3.10+ (standard library only) and a C11 / C++17 compiler (`cc`, `g++`). Runs in under 20 seconds:

```sh
./verify.sh
```

`verify.sh` checks:
1. `SHA256SUMS` integrity for all source, certificate, and documentation files.
2. Exact Gate-0 verifier runs and stdout SHA-256 digests:
   * `spectral/verify_404_r2.py` → `b875d4701fd6ecc7bcc952d4fd1bb3087c4b3d834d354b1cdcecd2ca9a450a5a`
   * `lifts/verify_404_r2_lifts.py` → `69975959461499ddac2c0d961f3bed65b88bc3f01e600d016bcb965c050c6172`
   * `windows_h5_h8/verify_404_c.py` → `231ab2b75e75e230f7dcddbe919e456d472c9c8d03ba680a65ec09f8d88a7b6d`
3. All **32 planted-fault self-tests** (`12 + 11 + 9`), confirming every injected fault exits `10` with `VIOLATION:` and every restored control exits `0` with `CONTROL_OK`.
4. Byte-for-byte record-level cross-checks between Python and independent C/C++ replays (`24,592` spectral records, `94,597` lift records, `13` window summary records).
5. Independent C byte-array DP cover recomputation (`independent_checks/ref_r2_covers.c`) and exhaustive quiet-row / small-prime interpolation probes (`independent_checks/ref_r2_probe.c`).

---

## Prior Work & Context (checked 2026-12-30)

Checked live on 2026-12-30 across [`erdosledger.com`](https://erdosledger.com/problems/404), [`erdosproblems.ai`](https://erdosproblems.ai/problems/404), [`erdosproblemaday.com`](https://erdosproblemaday.com/), [`mathmining.xyz`](https://mathmining.xyz/), [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (including open PRs), [`BoltonBailey/formal-conjectures-ai-review`](https://github.com/BoltonBailey/formal-conjectures-ai-review), and GitHub. **Question 3 (`parts.iii`) remains open across all trackers and repositories.**

Related prior and concurrent work on Erdős #404:
* **S. Lin (1976):** $f(2,2) \le 254$ (Bell Laboratories internal memorandum).
* **T. Tao (Sep 2025, erdosproblems.com forum):** Block lifting lemma for sums of distinct factorials.
* **K. Kitamura (Jul 2026):** Exact values of $f(a,2)$ for $1 \le a \le 256$ ([`KitaKen1/erdos-404-p2-landscape`](https://github.com/KitaKen1/erdos-404-p2-landscape)) and odd-prime landscapes ([`KitaKen1/erdos-404-odd-prime-landscape`](https://github.com/KitaKen1/erdos-404-odd-prime-landscape)).
* **N. Durfee (Oct 2026):** Deep Fourier shells, certified lower bounds such as $f(1,13) \ge 67{,}977{,}552$, density-1 finiteness at $p=2$, and Hausdorff dimension bounds on $K_p$ ([`AstroCat93/erdos-404-research`](https://github.com/AstroCat93/erdos-404-research)).
* **Open Math Agents (Bado, `@01-1`, `@amtamaddon`, `@Falcury`):** Compactness reduction, chained reserve windows, and 4-digit anchor at $p = 53$ ([`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents/tree/7a46830da7cbad0e668778f7c70a81f5b753e1b3/reductions)). Our uniform covers at $p = 53$ build directly on this framework.
* **E. C. Wang (Dec 2026):** Lean 4 formalized $\mu(K_2)=0$, density-1 finiteness at $p=2$, superpolynomial fixed-start divisibility, uniform row words, and global Fourier $L^1$ / Q3 reductions ([`Ethan-prog-netizen/erdos-404-progress`](https://github.com/Ethan-prog-netizen/erdos-404-progress)); leaves Question 3 and per-origin Fourier-mass control open.
* **N. F. Martini (Dec 2026, companion repository for `parts.i`/`parts.ii` at $p=2$):** Triple-verified exact two-sided $f(a,2)$ table for $16{,}383/16{,}384$ integers in $[1, 16{,}384]$ with new exact record $f(10578,2) = 34{,}843$ ([`rolottr/erdos-404-p2-exact-table-16384`](https://github.com/rolottr/erdos-404-p2-exact-table-16384)).
* **J. Dunn (Dec 2026):** Standalone Lean 4 exact $f(a,p) = v_p(a!)$ residue classes for $p \mid a+r$ with $r \ne 2$, $p > r!$ ([`staccDOTsol/erdos-404-lean`](https://github.com/staccDOTsol/erdos-404-lean)).
* **M. Cebrian (Dec 2026):** Decoupling and averaging analysis at factorial gates ([`mateocebrian2-afk/erdos-404-research`](https://github.com/mateocebrian2-afk/erdos-404-research)).

---

## AI Disclosure

Mathematical exposition, C/C++ search and replay code, Python verifiers, and cross-family adversarial verification checks were produced with AI assistance and deterministically verified via exact integer/rational replays and independent implementations. No human mathematician has peer-reviewed the prose proofs in `docs/`; all mechanically checked claims are reproducible via `./verify.sh`.
