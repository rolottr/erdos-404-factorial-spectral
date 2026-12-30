# Erdős 404(iii) · Disjoint lifts at heights nine and ten

**VERDICT: CONCRETE_REDUCTION**

For \(p=53\), every jump of height nine or ten admits a full cover, uniformly in the endpoint. The construction controls two digits at a time. Combined with the [heights 5–8 covers](disjoint_windows_h5_h8.md), it extends any prescribed subset of the first 44 positive indices to a finite factorial sum divisible by \(53^{K_*}\), where
\[
 K_* = \text{<!-- const:precision -->178250690949465222<!-- /const -->}.
\]

There is also a limitation specific to **actual factorials**. Separate disjoint corrections for a positive proportion of high digits require exponential width in the worst case, even with endpoint-dependent, interleaved sites. In the last interval of the original schedule at height nine, any list supplying even a pair for every endpoint needs at least <!-- const:min_menu -->216527344262063775<!-- /const --> signed differences. The schedule allows much larger lists. Neither bound refutes the scheduled lift conjecture.

The infinite conclusion remains unresolved. Section 4 gives a sufficient test starting at height eleven with 29 intervals per digit and room for three of them to supply nothing if the rest supply triples. We have no uniform lower bound on the resulting number of distinct digits.

## 1. Target and inputs

The [FC statement](https://github.com/google-deepmind/formal-conjectures/blob/46eee3e1f196a93e6e39056e7ca5157b0280baca/FormalConjectures/ErdosProblems/404.lean) asks for one prime and one strictly increasing sequence of positive indices such that, for every \(k\), all sufficiently late partial sums of their factorials are divisible by \(p^k\). Positivity avoids the zero-input valuation convention. We use [OMA's compactness reduction](https://github.com/lefttosolve2/open-math-agents/blob/7a46830da7cbad0e668778f7c70a81f5b753e1b3/reductions/erdos-404.R1.lean) credited there to Bado and @01-1, and [@amtamaddon's chain](https://github.com/lefttosolve2/open-math-agents/blob/7a46830da7cbad0e668778f7c70a81f5b753e1b3/reductions/erdos-404.R1.H1.R1.lean). The internal chain imposes no length bound. The fixed-prime route builds on @Falcury's four-digit anchor and the [heights 5–8 certificate](disjoint_windows_h5_h8.md). See [`README.md`](../README.md) for the prior-work summary. No Lean formalization is claimed.

Write \(V(n)=v_p(n!)\), \(E=p^h u>0\), \(s=V(E-1)\). A jump of exact height \(h\) has \(p\nmid u\). Row \(j\) consists of the \(p\) indices starting at \(E-jp\). If \(jp\le p^h\), then
\[
 s-V(E-jp)=V(jp-1)=b(j)
\]
because \(v_p(E-i)=v_p(i)\) for \(0<i<p^h\). In particular \(b(j)=j-1\) for the first seven rows. A full cover on \([N,E)\) realizes all multiples of \(p^{V(N)}\) modulo \(p^{V(E)}\) by subset sums there. For higher endpoints we will also use a partial cover through modulus \(p^{s+h}\) when \(p^h\mid E\).

## 2. A certificate for two digits at once

For a group starting in row \(j\), let \(i\) denote distance from \(E-jp\), including distances larger than one row. Each selection gives an integer polynomial
\[
 f(X)=\sum_{i\text{ selected}}\prod_{a=1}^i(X-jp+a).
\]
Its sum of factorials equals \((E-jp)! f(E)\). Select masks with \(p^h\mid f(0)\). For \(d=1,2\), expansion gives
\[
 f(E)/p^h\equiv f(0)/p^h+u f'(0)\pmod {p^d},
\]
since \(2h\ge h+d\). Thus a full set of these affine values controls digits \(s+t,\ldots,s+t+d-1\), where \(t=h-j+1\). The normalization unit permutes the residues. Crucially, reducing \(u\) modulo \(p^d\) is done **after** division in this group.

Use \(r=h-3\) rows. In rows \(r\) and 1 reserve offsets 0 through 26 to cover four digits each. In rows \(2\) through \(r-4\) use offsets 0 through 7 for one digit each. In absolute positions relative to \(s\) these cover \(1-r,\ldots,3\) without gaps. They are checked by cyclic bitset addition using \(E=0\) modulo the indicated precision. The other sites used are as follows. Ranges include both ends. Mask bit zero is the first site in the indicated order.

| \(h\) | \(t\) | \(d\) | Sites by row | Masks |
|---|---|---|---|---|
| 9 | 4 | 1 | row 6 [27–52], 5 [0–22], 4 [0–19], 3 [0–10] | <!-- const:m9_4 -->152<!-- /const --> |
| 9 | 5 | 2 | row 5 [23–52], 4 [20–52], 3 [11–32] | <!-- const:m9_5 -->19031<!-- /const --> |
| 9 | 7 | 2 | row 3 [33–52], 2 [8–52], 1 [27–46] | <!-- const:m9_7 -->18796<!-- /const --> |
| 10 | 4 | 2 | row 7 [27–52], 6 [0–52], 5 [0–20] | <!-- const:m10_4 -->18821<!-- /const --> |
| 10 | 6 | 2 | row 5 [21–52], 4 [0–52], 3 [8–22] | <!-- const:m10_6 -->18900<!-- /const --> |
| 10 | 8 | 2 | row 3 [23–52], 2 [8–52], 1 [27–51] | <!-- const:m10_8 -->18891<!-- /const --> |

For each group the verifier checks every mask and every \(u\bmod p^d\), including multiples of 53. In the two-digit case it writes \(u=v+pw\). If the affine function is \(a+cu\), fix \(v\), bucket by \((a+cv)\bmod p\) and mark every pair
\[
 \big(w,\ \lfloor(a+cv)/p\rfloor+cw\bmod p\big).
\]
Every bucket contains all <!-- const:pairs -->2809<!-- /const --> pairs. This universal check uses one integer bitset per bucket. The sets are disjoint. Choosing masks from the lowest positions upwards corrects the desired digits and leaves earlier digits unchanged. This proves full coverage at exact heights nine and ten, and the same ten terminal digits at every greater height.

The last eight sites before 53 cover modulo 53. By induction on multiples of 53, the old covers through height eight and the two new covers give every residue on \([45,B)\) modulo \(p^{V(B)}\) for \(53\le B\le p^{11}-p=\) <!-- const:end -->9269035929372191544<!-- /const -->. Indeed use the induction hypothesis at the start of the final window and correct the rest inside it. Windows longer than one row start beyond 53. At \(E=p^{11}\) apply the height-ten construction at \(N=E-7p\) where the induction applies. This reaches
\[
 V(p^{11}-p)+10=\sum_{i=1}^{10}(p^i-1)+10=K_*.
\]
Hit the negative of the prescribed initial sum. This proves a finite lower bound also for a prescribed first index 1. The proof uses mixed parities and does not fill the OMA parity leaves.

## 3. How many different signed corrections are necessary?

A correction for position \(s+t\) is a difference of two subset sums of valuation **exactly** \(s+t\). Cancel their common sites, and let \(E-K\) be the earliest remaining site. The difference is \((E-K)!g(E)\) for
\[
 g(X)=\sum_{i=0}^{K-1} c_i\prod_{a=1}^{i}(X-K+a),
 \qquad c_i\in\{-1,0,1\},\quad c_0=\pm1.
\]
Selecting any two distinct next digits in a fiber gives such a correction. For \(K\le p^h\) it requires \(v_p(g(E))=t+V(K-1)\).

### A uniform bound on endpoint classes for one signed pattern

Let \(B=\) <!-- const:B -->42<!-- /const -->. For any \(x\ge1\), among integers \(E\) divisible by \(p\), the solutions to \(p^x\mid g(E)\) occupy at most \(B\) residue classes modulo \(p^L\), \(L=\lceil x/B\rceil\).

To see this, choose \(3\le r\le55\) congruent to \(K\) modulo \(p\) and set \(z=K-r\). At \(z\) all products of length at least \(r\) vanish. All positive lengths are divisible by \(r-1\), so \(g(z)\equiv\pm1\bmod (r-1)\) and
\[
 0<|g(z)|\le r(r-1)!\le55!<p^{B+1}.
\]
Suppose \(B+1\) solutions \(E_i\) are distinct modulo \(p^L\). Divide \(g\) by the monic product \(\prod_i(X-E_i)\). At \(z\) the discarded term is divisible by \(p^{B+1}\), since all \(z-E_i\) are divisible by \(p\). Evaluate the remainder by Lagrange interpolation. Each summand
\[
 g(E_i)\prod_{j\ne i}\frac{z-E_j}{E_i-E_j}
\]
has valuation at least \(x+B-B(L-1)\ge B+1\). This contradicts the displayed size bound. The argument does not assume a simple root or a nonvanishing derivative at the endpoint.

### Application to the scheduled fibers

If all sites are in \([E-Ap,E-ap)\), then \(K\ge ap+1\), so \(x=a+t\) is a valid lower bound on the required valuation of \(g(E)\). Set \(L=\lceil(a+t)/42\rceil\). For \(L>h\) there are \(52p^{L-h-1}\) exact-height endpoint classes modulo \(p^L\). Covering all endpoints by a fixed list of signed differences requires at least
\[
 \left\lceil 52p^{L-h-1}/42\right\rceil
\]
entries. This even allows choosing the winning entry after seeing \(E\). In particular a list of \(m\) masks with arbitrary pairing can supply at most \(\binom m2\) sign patterns up to negation.

For the last interval of Round 1 §5, height nine has \(a=\) <!-- const:a9 -->827<!-- /const --> and \(L-h-1=\) <!-- const:exp9 -->10<!-- /const -->. At height ten these become <!-- const:a10 -->43627<!-- /const --> and <!-- const:exp10 -->1028<!-- /const -->. For the revised layout below the last interval at eleven has \(a=\) <!-- const:a11 -->1034<!-- /const --> and exponent <!-- const:exp11 -->13<!-- /const -->. The paired groups in §2 avoid these intervals altogether. A proof of the original scheduled statement that checks one short fixed list of differences at all units already encounters this obstruction at nine.

### Even interleaved disjoint corrections need exponential width

Fix \(h\ge9\). There exists an endpoint of exact height \(h\) such that **every** correction with \(20000h\le K\le p^h\) and \(0\le t<h\) has more than \(K/D\) nonzero coefficients, where \(D=\) <!-- const:sparse -->10000<!-- /const -->. The endpoint may be taken arbitrarily large.

Indeed the number of patterns with at most \(K/D\) terms is bounded by
\[
 \sum_{m\le K/D}\binom Km2^m
 \le (2D)^{K/D}(1+1/D)^K<2^{17K/D}.
\]
Use \(2D<2^{15}\) and \((1+1/D)^D<4\). For each pattern it suffices to test \(x=\lfloor(K-1)/53\rfloor\), independent of \(t\). This lower bound follows from the factorial valuation. The fraction of exact-height endpoints is at most \((42/52)p^{h+1-\lceil x/42\rceil}\) for that test. For a finite probability space take a uniform exact-height class modulo \(p^M\) with \(M\) at least all the indicated precisions and \(h+1\). Every such class has arbitrarily large representatives. Using \(p>2^5\), \(\lceil x/42\rceil\ge K/(53\cdot42)-1\), and
\[
 5/(53\cdot42)-17/D =
 \text{<!-- const:slack -->6079/11130000<!-- /const -->}
 \simeq \text{<!-- const:slack_float -->0.000546181<!-- /const -->}>1/2000,
\]
the union fraction is at most
\[
 2^{6h+11}\sum_{K\ge20000h}2^{-K/2000}
 \le 2^{6h+11}\,4000\,2^{-10h}<1 .
\]
Group consecutive terms into blocks of 2000 to get the last bound. Here \(23-4h<0\) already at \(h=9\).

For short supports, fix \(0<\epsilon<1\). Uniformly for \(K<20000h\) and \(\epsilon h\le t<h\), the minimum number of nonzero coefficients tends to infinity. Write their offsets as \(0=i_1<\cdots<i_m\), and \(G_\ell\) for the sum through \(i_\ell\) at \(X=0\). The case \(K=1\) cannot work. For \(K\ge3\), \(G_\ell\equiv\pm1\bmod(K-1)\) is nonzero. For \(K=2\), exact cancellation at zero gives the last pair with equal signs, of valuation \(s+h\), which overshoots. Hence in every successful case
\[
 0<|G_\ell|\le K^{i_\ell+1},\qquad p^t\mid G_m .
\]
The divisibility follows from \(E\equiv0\bmod p^h\). Every term after the \(\ell\)-th is divisible at zero by \(p^{\lfloor i_{\ell+1}/p\rfloor}\), since it contains that many multiples of \(p\). Consequently
\[
 \min(t,\lfloor i_{\ell+1}/p\rfloor)
 \le (i_\ell+1)\log_p K,\qquad
 t\le(i_m+1)\log_p K .
\]
For bounded \(m\) the first inequality inductively gives \(i_\ell+1=O_m((1+\log h)^{\ell-1})\) as long as \(t\ge\epsilon h\), and then the second is impossible for large \(h\).

At the selected endpoint only \(o(h)\) disjoint high-digit corrections can fit in the final \(20000h\) sites. For the remaining \(n\) disjoint corrections sort by increasing \(K_i\). If any \(K_i>p^h\) the width is already exponential. Otherwise writing \(M_i\) for their cumulative support sizes gives \(K_i\ge M_i\) and
\[
 M_i-M_{i-1}>K_i/D\ge M_i/D.
\]
Thus \(K_n\ge M_n\ge(D/(D-1))^{n-1}\) for \(n\ge1\). Taking one correction per \(t=\lceil h/2\rceil,\ldots,h-1\) requires \(n\ge h/2-o(h)\). The argument allows arbitrary interleaving and adaptive choice of the sites. It does not apply to a single group correcting many digits jointly. The base of this exponential lower bound is far below the room allowed in Round 1.

## 4. A relaxed sufficient test from height eleven

Base windows use §2 and Round 1 through height ten, truncating every higher jump to its first ten positions \(s,\ldots,s+9\) via the height-ten packet. For heights five and above reserve their entire base windows, each at most seven rows. These windows are disjoint by spacing \(p^4\) in rows. They replace ordinary steps inside. For ordinary heights one through four take respectively the following row offsets, verified at \(E=0\bmod p^h\) for the actual height \(h\).

| Height | Offsets |
|---|---|
| 1 | 5, 39, 41, 44, 50, 52 |
| 2 | 0–12 and 14 |
| 3 | 0–20 |
| 4 | 0–26 |

Use 45–52 at the first row before 53. For each jump of exact height \(h\ge11\), allocate backwards, in increasing order of heights. Start at \(a=7\) rows. For each digit \(t=10,\ldots,h-1\) take 29 successive intervals, each time setting
\[
 A=\lceil(180a+23(h+1))/157\rceil,\qquad
 I=[E-Ap,E-ap),\qquad a\gets A .
\]
Take all sites of \(I\) left after earlier reservations. Choices of subsets within them can depend on the endpoint.

**Width and spare sites.** With \(c=h+1+157/23\), \(A+c\le(180/157)(a+c)\). The 29-step factor is about <!-- const:factor -->52.700256<!-- /const -->, below \(211/4\). Total width in rows is at most \(L_h=(h+16)(211/4)^{h-10}\). With \(r=211/(4p)\),
\[
 \sum_{k\ge11}\frac{L_k}{p^{k-1}}=
 \frac{r/(1-r)^2+26r/(1-r)}{p^9} =
 \text{<!-- const:tail -->50218/3299763591802133<!-- /const -->}<1/1000 .
\]
Thus equal heights cannot conflict, the first row is untouched, and \(Ap<p^h\).

Beyond six sites per row, the maximum loss on the interval is bounded by \(A\) times
\[
 \frac8p+\frac7{p^2}+\frac6{p^3}+\frac{47\cdot7}{p^4}
 +47\sum_{k\ge11}\frac{L_k}{p^{k-1}}
 =\text{<!-- const:loss -->506571076113964/3299763591802133<!-- /const -->}
 \simeq\text{<!-- const:loss_float -->0.153517385<!-- /const -->}<4/25 .
\]
Indeed ordinary extra costs are nested by divisibility. Earlier endpoints of height at least \(k\le h\) are positive multiples of \(p^{k-1}\) rows back, so at most \(A/p^{k-1}\) can contribute. A later lower-height window cannot reach past \(E\) by spacing. The current base window is excluded by \(a\ge7\).

The number of free sites is at least \(47(A-a)-4A/25\). Since \(180(A-a)\ge23(A+h+1)\), \(b(A)\le53A/52\), and \(p^{100}<2^{573}\), this exceeds \(1+(t+b(A))\log_2 p\). The coefficient margin is
\[
 47\cdot23/180-4/25-(573/100)(53/52)
 =\text{<!-- const:entropy -->251/46800<!-- /const -->}
 \simeq\text{<!-- const:entropy_float -->0.005363248<!-- /const -->}.
\]
Three subsets agree in some low residue, with no conclusion yet on distinct digits.

**Remaining hypothesis.** For each free set let \(m_I(t)\) be the largest number of distinct next digits among subsets with a common low residue modulo \(p^{t+b(A)}\), after division by \((E-Ap)!\). Require for every such endpoint and each scheduled \(t\)
\[
 \sum_{I\text{ assigned to }t}\big(m_I(t)-1\big)\ \ge\ 52. \tag{F'}
\]
This tolerates three empty contributions among 29 when the other 26 give triples. For any fixed layout one may also reassign intervals between terminal digits when the displayed sums hold for their new assignments, with \(m_I\) recomputed at the assigned digit. The estimates on counting alone do not prove (F').

**Conditional implication.** For any finite prefix ending at a multiple of \(p\), choose a maximizing fiber and one initial subset per interval. Correct digits in ascending order, starting with the negative of any prescribed sum through index 44. Base windows supply their assigned consecutive ranges. On each extra interval switching within its fiber changes nothing below \(s+t\), and its available changes at that digit constitute a translate and unit multiple of a set of size \(m_I(t)\). Cauchy–Davenport in the prime field and (F') give the complete digit. These choices do not disturb prior digits, even when scheduled earlier in index order. All windows needed through the endpoint are available inside the prefix.

Consequently (F') would give finite solutions of every precision starting with \(1!\). Along an increasing sequence of precisions take a diagonal subsequence stabilizing membership on every finite prefix. For fixed \(k\) the tail starting at \(pk\) vanishes modulo \(p^k\), so the limit support solves every congruence. Its support is infinite since it contains 1 and a finite positive sum cannot be divisible by all powers of 53. Enumerating this support gives FC. The implication is conditional and is not an all-height proof.

## 5. Verification and search scope

The Python verifier (`lifts/verify_404_r2_lifts.py`) reads <!-- const:total -->94591<!-- /const --> masks in `lifts/masks.txt`, SHA-256 `72e77b3551bbd4528b39f7885a91d71cbdc2adceaa5b226a425276d3e9b41de8`. It verifies the disjoint layouts, polynomial values, projections, anchors, endpoint arithmetic, coefficient bounds and allocation arithmetic through height 40. The infinite interpolation, sparsity and chaining arguments are prose proofs. The numerical checks do not certify them or (F'). The heights 5–8 inputs have their own verifier in `windows_h5_h8/verify_404_c.py`.

From the repository root run `./verify.sh`, or replay this component directly:

```sh
python3 lifts/verify_404_r2_lifts.py --self-test
python3 lifts/verify_404_r2_lifts.py
python3 windows_h5_h8/verify_404_c.py
```

The verifier produces stdout SHA-256 `69975959461499ddac2c0d961f3bed65b88bc3f01e600d016bcb965c050c6172`. Eleven self-test children check the factorial cutoff, class separation, width, sparse count, anchor, overlap, origin, changed mask, missing digit, wrong slope and out-of-range bit. Each must return 10 and a violation, then the restored control must return 0.

The deterministic search (`lifts/search.cpp`, `lifts/compress.cpp`) is for positive witnesses only. It splits mask positions by index modulo four. In each list it takes at most the first 19 million binary selections. Two pairs of lists are joined separately at zero modulo \(p^{h-6}\) and then matched on complementary residuals modulo \(p^6\). These restrictions discard candidates. No failed search would establish infeasibility. The compression pass greedily retains lines marking enough previously uncovered projection pairs, successively halving the threshold to one. The final masks are checked without relying on search completeness or on the compression heuristic.

Optional regeneration (requires ~16 GiB RAM for `search.cpp`) and independent C++ arithmetic replay from a copy of `lifts/`:

```sh
for x in search compress replay; do g++ -O3 -std=c++17 "$x.cpp" -o "$x"; done
for ht in 94 95 97 104 106 108; do
  h=${ht%?}
  t=${ht: -1}
  ./search "$h" "$t" > "$ht"
  ./compress "$h" "$t" < "$ht"
done > regenerated.txt
cmp regenerated.txt masks.txt
./replay > replay.records
python3 verify_404_r2_lifts.py --records > python.records
cmp replay.records python.records
```

The C++ replay uses positive representatives \(E=p^h(p^d+u)\), computes the rising products directly there, checks low divisibility and all digit values, and verifies the slope by finite differences. Both programs share layouts, mask bytes and the mathematical reduction. The two record outputs agree byte-for-byte on all 94,597 lines (SHA-256 `39eddf203b8e0695cbc59bcfd5f364449c0364285875d5300018462850e94d3f`). In addition, `independent_checks/ref_r2_probe.c` exhaustively checks small-prime analogs of the Section 3 interpolation lemma at \(p \in \{3, 5, 7\}\).
