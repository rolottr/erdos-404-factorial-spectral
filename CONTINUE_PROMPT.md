# Continuation Guide — Erdős Problem #404 (`parts.iii`)

This repository parks two distinct lines of attack on `Erdos404.erdos_404.parts.iii` at $p = 53$ after extracting all finite covers, structural obstructions, and conditional reductions that current methods support.

## What Is Done vs. Where Both Lines Stop

1. **Spectral / Fourier line (`docs/spectral_reduction.md`, `spectral/`):**
   * *Completed:* Two disjoint full covers through height $5$; explicit branch separation ($11! > 53^4$) giving joint exceptional list size $\le 53^{s/250}$ for every $s \ge 53^5$; unconditional finite-horizon coverage for random origins $A$ through scale $R_* = 416{,}000{,}000$.
   * *Barrier `(W)`:* Proving `parts.iii` requires a **per-origin** bound at $a = 0$ (and all aligned sub-origins inside it). Simultaneous avoidance cannot work forever because a single exceptional class recurs in every root $R \ge k$ (`docs/spectral_reduction.md` §6). Pooling across lengths gives at most $p^{r-5}$ against up to $p^{s/250} \ge 53^{1.67 \times 10^6}$ allowed exceptional characters at a single origin, with no decay bound on $G_{s,b,\lambda_r}$ for low-energy characters. This is the same per-origin exponential-sum barrier left open in Wang's Fourier framework.

2. **Disjoint lifting / covering line (`docs/disjoint_lifts_h9_h10.md`, `lifts/`, `windows_h5_h8/`):**
   * *Completed:* Uniform full covers at $p = 53$ through height $h = 10$ ($K_* = 178{,}250{,}690{,}949{,}465{,}222$); interpolation lemma ($B = 42$ residue classes mod $53^{\lceil x/42\rceil}$); generic-endpoint sparsity and exponential-width necessity $(D/(D-1))^{h/2 - o(h)}$ ($D=10^4$) for pairwise-disjoint single-digit high-digit corrections; relaxed 29-interval schedule from $h = 11$.
   * *Barrier `(F')`:* Showing that for every exact-height-$h$ endpoint ($h \ge 11$) and each scheduled digit $t \in [10, h)$, the aggregate fiber surplus across the 29 free intervals satisfies $\sum_I (m_I(t) - 1) \ge 52$. Counting alone guarantees fibers of size $\ge 3$ modulo $p^{t+b(A)}$, not distinct lifts modulo $p^{t+b(A)+1}$ (and `docs/disjoint_windows_h5_h8.md` §3 exhibits both a finite-precision obstruction and an explicit $E = 53^2$ failure of arbitrary-site pigeonhole).

## Concrete Criteria for Reopening

Do **not** invest further effort in pooling `(W)` across lengths or in extending finite height-$h$ mask tables ($h = 11, 12, \dots$) without a new structural mechanism. Reopen only with one of the following:

1. **Per-origin spectral control at $a = 0$:** Either a proof that $D_s(t/p^k) \ge T_r$ at $a = 0$ (single-frequency polylog-energy lower bound for factorial phases), or a non-trivial decay estimate for the anchor/group transforms $|U_b(x)|^2$ on low-energy characters.
2. **All-height fiber surplus (`(F')`):** A structural proof using exact factorial recurrence (not bounded local $p$-adic precision, which is ruled out by `docs/disjoint_windows_h5_h8.md` §3) that long free intervals produce $\sum_I (m_I(t) - 1) \ge 52$ distinct lifts uniformly for all $h \ge 11$.
3. **Joint multi-digit gadget:** A covering construction that sets many high digits simultaneously within a single coupled group, escaping the pairwise-disjoint single-digit width lower bound of `docs/disjoint_lifts_h9_h10.md` §3.
