# Erdős 404(iii) · Disjoint factorial windows (heights 5–8)

**Partial result.** For \(p=53\), all valuation jumps through height eight admit full covers, uniformly in the endpoint. In particular any prescribed subset of the first 44 positive indices extends to a finite factorial sum divisible by
\(53^{K_*}\), where \(K_* =\) <!-- const:bound -->63456992150032<!-- /const -->. Both parity hypotheses of the deepest OMA reduction hold at heights five and six. At heights seven and eight we prove the earlier covering condition directly.

**The infinite assertion remains unresolved here.** Section 4 excludes disjoint short intervals supplying separate high digits at linear total length. Section 5 gives an exponential allocation with room for all ordinary lifts. That argument still needs a distinct-digit lemma. We give an actual factorial counterexample to its naive counting justification and a countermodel to any transfer relying only on bounded local precision.

## 1. Statement and provenance

The [pinned FC statement](https://github.com/google-deepmind/formal-conjectures/blob/46eee3e1f196a93e6e39056e7ca5157b0280baca/FormalConjectures/ErdosProblems/404.lean) in namespace Erdos404, blob e474a3ca94982dd7d140c29507d8aa0716cb295d, asks for one prime and one strictly increasing sequence of positive integers. For each fixed \(K\), every sufficiently late sum of the first \(n+1\) factorials must be divisible by \(p^K\). The sums are positive, so this is equivalent to the valuation limit. For example \(1!+2!=3\) for the first two indices 1 and 2. A good sum at a single precision does not establish this limit. This comparison with [OMA's statement](https://github.com/lefttosolve2/open-math-agents/blob/7a46830da7cbad0e668778f7c70a81f5b753e1b3/statements/erdos-404.lean) is textual. No Lean build or blind statement audit is claimed.

We use the following chain, crediting Bado's *A p-adic Reduction for Subsums of Factorials* as cited by OMA and the OMA contributors including @01-1, @amtamaddon and @Falcury. We read the three native reductions at 7a46830d.

1. [R1](https://github.com/lefttosolve2/open-math-agents/blob/7a46830da7cbad0e668778f7c70a81f5b753e1b3/reductions/erdos-404.R1.lean) fixes \(p,m\) and asks for solutions starting at \(m\) inside \([m,m+pk+1)\) for every precision \(k\). Higher indices can be dropped because \(p^k\mid(pk)!\). A diagonal subsequence of the binary choices stabilizes on each finite prefix. The limit solves every congruence and cannot have finite support since a positive integer is not divisible by every power of \(p\). Enumerating the support gives the FC limit since sufficiently late terms vanish at each fixed precision.
2. [R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/7a46830da7cbad0e668778f7c70a81f5b753e1b3/reductions/erdos-404.R1.H1.R1.lean) asks for one prime, a suitable starting multiple \(m\), and full reserve windows of length at most \(C p d\) at every jump \(d\ge2\). Its internal `chain` uses only the coverage and endpoints. Longer full windows can use that argument directly. The allocation in Section 5 instead corrects a whole finite prefix at once. Ordinary jumps and the compactness implication have separate H2 proof files at this pin.
3. [R1.H1.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/7a46830da7cbad0e668778f7c70a81f5b753e1b3/reductions/erdos-404.R1.H1.R1.H1.R1.lean) covers heights through four using 27 offsets. For every \(d\ge5\), set \(L=53d, b=v_{53}((L-1)!), M=53^{d+b}\). For **each** \(0\le u<53^b\) prime to 53 and **each** offset parity, H1 and H2 demand more than \(M/2\) distinct sums of rising products from start \(53^d u-L+1\) modulo \(M\). Global offset parity switches local parity in every successive row.

Uniform two-digit anchors (consecutive blocks of 16 sites each and two 12-site half covers at all 53 row parameters) are rechecked directly here; they mix parities and by themselves say nothing about the higher digits. See [`README.md`](../README.md) for the prior-work summary, including [Wang's conditional Q3 criteria](https://github.com/Ethan-prog-netizen/erdos-404-progress) and [Davis's partial bounds](https://itsdavis.com/solved-conjectures/results/erdos-404-factorial-sums/). This note uses no spectral criterion.

## 2. Normalization and certificates

Write \(p=53, V(n)=v_p(n!), E=p^d u, s=V(E-1)\). A row numbered \(j\) backwards from the jump is \([E-jp,E-(j-1)p)\). For \(rp\le p^d\),
\[
 b(r)=V(rp-1)=s-V(E-rp).
\]
Indeed \(v_p(E-i)=v_p(i)\) for \(0<i<p^d\). For \(r\le6\), \(b(r)=r-1\). Full coverage on \([N,E)\) means all multiples of \(p^{V(N)}\) modulo \(p^{V(E)}\) are represented. Divide by the factorial at the start, meaning cancel its p-power and invert its unit. All normalized weights are rising products.

For sites at offsets \(i\) from \(E-jp\), use
\[
 F_i(X)=\prod_{a=1}^{i}(X-jp+a),\qquad f(X)=\sum_{i\text{ chosen}} F_i(X).
\]
Then the actual sum is \((E-jp)! f(E)\), even for offsets extending into later rows. For every integer \(u\),
\[
 f(p^d u)\equiv f(0)+p^d u f'(0)\pmod {p^{2d}} .
\]
This is a polynomial identity by expansion. Reducing the multiplier \(u\) modulo 53 in the tests below is justified **after** the displayed divisions. It would be false in general for the whole window modulus.

On disjoint sets of sites, counts for consecutive digit ranges multiply if each later set contributes zero to all earlier digits. Pick one representative per attained value at each stage. Distinct tuples differ in their first unequal digit range, regardless of higher carries. Unit multipliers are bijections on their respective ranges. Two disjoint families each attaining a strict majority of a finite cyclic group fill it by addition, since one meets every reflected translate of the other.

### Heights five and six · both parity leaves

Take \(r=d\) rows, hence \(b=d-1\). Fix a global parity. Local parity at row 1 equals that at row 3, say \(e\). The other rows use the required alternating parity.

* Rows \(r,r-1,\ldots,5\) supply one low digit each. Row 4 supplies three. This covers the first \(b\) digits. The verifier checks each local parity separately using the row's own normalization at zero modulo \(p\) or \(p^3\).
* Row 1 supplies four further digits at absolute positions \(s,\ldots,s+3\). The two parity counts modulo \(p^4\) are <!-- const:last_even -->7890481<!-- /const --> and <!-- const:last_odd -->7888659<!-- /const -->.
* Rows 3 and 2 jointly supply the top \(d-4\) digits. In `witnesses.txt` the rows labeled `6 e mask` use the 53 offsets \(e,e+2,\ldots,e+104\) from \(E-3p\). The least significant bit selects the first offset. For each of the <!-- const:mask_count -->2200<!-- /const --> masks per parity the verifier checks \(p^6\mid f(0)\) and \(p\mid f'(0)\). Put \(a=f(0)/p^6, c=f'(0)/p\). At height five, \(f(E)/p^6\equiv a+uc\pmod p\). At height six, \(f(E)/p^6\equiv a+puc\pmod{p^2}\). Since \(V(E-3p)=s-2\), these start at exactly the desired position \(s+4\), allowing a zero digit.

Over all \(u\bmod p\), including zero, minima in the two local parities are <!-- const:min5_0 -->53<!-- /const --> and <!-- const:min5_1 -->53<!-- /const --> at height five, <!-- const:min6_0 -->1505<!-- /const --> and <!-- const:min6_1 -->1492<!-- /const --> at height six. If \(D_e\) is the corresponding minimum and \(B_e\) the row-1 count, the verifier checks \(2B_eD_e>p^d\). Multiplying by \(p^b\) proves both OMA inequalities. These counts apply to all allowed units and do not rely on an enumeration of \(p^b\) endpoints.

The original referee snapshot `masks5.txt` is also checked. Each line gives parity, digit and mask with \(f(0)\equiv\mathrm{digit}\cdot p^6\pmod {p^7}\) and \(p^2\mid f'(0)\). It gives <!-- const:snapshot_even -->50<!-- /const --> and <!-- const:snapshot_odd -->47<!-- /const --> distinct constant digits. The shared certificate above supersedes this smaller witness.

### Heights seven and eight · full cover without a parity restriction

Take \(h=7,8\) respectively and any positive \(E\) divisible by \(p^h\). We cover through modulus \(p^{s+h}\) on \(r=h-2\) rows. Set \(u=E/p^h\), including multiples of \(p\). Each range of sites in the following table is inclusive.

| Height | Sites | Absolute positions controlled |
|---|---|---|
| Both | row \(r\), offsets 0–26 | \(s-(r-1)\) through \(s-(r-1)+3\) |
| 8 only | row 2, offsets 45–52 | \(s-1\) |
| Both | row 1, offsets 0–26 | \(s\) through \(s+3\) |
| 7 | for each \(j=2,3,4\), row \(j\), offsets 0–49 | \(s+7-j+1\) |
| 8 | \(j=2\), row 2 offsets 0–44 plus row 1 offsets 27–37 | \(s+7\) |
| 8 | each \(j=3,4,5\), row \(j\) offsets 0–52 plus row 1 offsets \(38+3(j-3)\) through \(40+3(j-3)\) | \(s+8-j+1\) |

The first three lines are checked by cyclic subset-sum dynamic programming. For the other lines the files use labels `h j mask`, with sites in increasing order and least significant bit first. For each mask we check \(p^h\mid f(0)\). For each \(u\bmod p\), \(f(0)/p^h+u f'(0)\) runs through **all** residues modulo \(p\) over the masks of each group. This controls precisely one digit because \(V(E-jp)=s-j+1\). Process groups in decreasing \(j\). All prior positions are unchanged and later carries are unrestricted. The verifier checks disjointness and containment. In particular the height-eight construction works through its eight terminal digits even when the actual height is higher.

### Consequence for prescribed starts

For heights one to four a single row suffices by the OMA check, replayed here. The last eight indices before 53 cover modulo 53. By induction on multiples \(B\) of 53 from 53 through \(p^9-p=\) <!-- const:end -->3299763591802080<!-- /const -->, the sums on \([45,B)\) cover every residue modulo \(p^{V(B)}\). At each subsequent step take the window above for the actual height of \(B\), invoke the induction hypothesis at its start, then correct the remaining digits inside it. Every multirow window starts beyond 53. At the final endpoint,
\[
 V(p^9-p)=\sum_{i=1}^{8}(p^i-1)=K_* .
\]
Apply the result to the negative of the prescribed initial sum. In fact at \(E=p^9\), apply the height-eight window with \(u=p\), starting at \(p^9-6p\) where the induction already gives full coverage. This even yields \(f(1,53)\ge K_*+8\) in the FC convention and the same precision for each prescribed prefix. The ninth terminal digit is outside this argument.

## 3. What fails in induction by counting

**Actual factorial obstruction.** Use \(E=p^2\) and offsets \(0,5,16,18,35,41,48\) in row 1. The normalized weights modulo \(p^2\) are \(1,2452,440,1027,356,1384,2767\). There are \(128>2p\) subsets. Direct enumeration gives <!-- const:singletons -->21<!-- /const --> low residues with one distinct lift and <!-- const:doubles -->30<!-- /const --> with two. No fiber has three, even though neither of the final two sites is used. This refutes the arbitrary-site pigeonhole implication. It does not refute the specific long-interval hypothesis in Section 5.

**Any fixed local precision is insufficient in the general weight model.** Replace \(n!\) by \(p^{V(n)}\) times the least positive representative of its unit modulo \(p^q\). The valuations and first \(q\) unit digits agree everywhere. Thus all relative-precision checks through \(q\) survive, including both two-digit anchors, and for \(q\ge13\) every finite window certificate of Section 2. At \(E=p^d\) with \(d\ge q+2\) the sum of *all* earlier replacement terms is less than
\[
 p^{q+1}\sum_{i=0}^s p^i < p^{s+d}/(p-1),
\]
since each valuation occurs at most \(p\) times. All later terms vanish modulo \(p^{s+d}\). Taking \(E\) beyond any proposed first term defeats convergence to zero. Even the whole preceding window cannot give a majority. This model changes exact factorial recurrence beyond the retained precision. It pinpoints why the uniform anchors alone cannot establish the transfer.

## 4. A limitation for actual factorials at linear width

Suppose an interval of span \(w\) inside \([E-L,E)\), \(L\ge2\), gives two subsets whose difference has valuation exactly \(s+t\) with \(0\le t<d\). Here \(p^d\mid E\) and \(E\ge L\). Write its left end as \(E-a\). Divide by \((E-a)!\). The difference is \(F(E)\) for a signed sum of the first \(w\) rising products starting at \(E-a+1\). Then \(p^t\mid F(0)\), since \(V(E-a)\le s\) and \(F(E)\equiv F(0)\pmod{p^d}\).

In fact \(F(0)\ne0\). Otherwise factor out the product at the first nonzero coefficient. If this coefficient is last, vanishing is impossible. Otherwise the next factor must divide \(\pm1\), so it must be \(-1\). This leaves only the last two sites \(E-2,E-1\) with equal signs. Their sum \(E(E-2)!\) has valuation at least \(s+d\), a contradiction. Consequently
\[
 p^t\le |F(0)|\le w L^{w-1}\le L^w.
\]
Thus a disjoint interval for each \(t=\lceil d/2\rceil,\ldots,d-1\) requires \(L\log_p L\ge\lfloor d/2\rfloor\lceil d/2\rceil\). This excludes every fixed linear width \(Cpd\) eventually. At \(d=\) <!-- const:span_d -->600<!-- /const --> and OMA length <!-- const:span_length -->31800<!-- /const --> at least one such interval would have width at most <!-- const:span_width -->106<!-- /const -->, yet \(31800^{106}<53^{300}\). This is an obstruction to disjoint **spans** with separate toggles. OMA permits interleaving, many digits per group and entirely different proofs.

A separate cost obstruction applies to the specific 26-interval counting budget even at exponential width. Assume row alignment and at least 12 sites withheld in every row. An interval from distance \(A\) rows out to distance \(a\) has at most \(41(A-a)\) bits. To force a triple of subsets by cardinality alone at terminal digit \(t\ge2\) requires
\[
 2^{41(A-a)}>2p^{t+b(A)},\qquad
 b(A)\ge A-1+\lfloor(A-1)/53\rfloor .
\]
Hence \(t+b(A)\ge54A/53\). Since \(\log_2 p>57/10\), the expansion factor from \(a>0\) exceeds <!-- const:fixed_ratio -->10865/9326<!-- /const -->. Its 26th power is about <!-- const:fixed_factor -->53.050845<!-- /const -->, strictly above 53 by exact comparison. Starting at a positive distance, doing this for 26 intervals per digit for \(d-O(1)\) digits eventually exceeds \(p^{d-1}\) rows. Neither 26 intervals nor this counting threshold is necessary for arbitrary constructions.

## 5. Conditional adaptive allocation for the infinite problem

Here is a precise surviving question. Use the row immediately before each ordinary endpoint, reserving 8, 16, 21 or 27 initial sites for heights one through four respectively. The verifier checks all four covers at their actual endpoint precision. At 53 use offsets 45–52 in the row starting at zero. For heights five through eight reserve the entire Section 2 windows. For higher jumps use the six-row height-eight window. These larger windows are separated because their endpoints are multiples of \(p^5\). They replace the elementary steps inside them.

In increasing height \(h\ge9\), at each endpoint of exact height \(h\), form intervals backwards from distance \(a=6\) rows. For each \(t=8,\ldots,h-1\), form 26 successive intervals by the rule
\[
 A=\left\lceil(50a+7(h+1))/43\right\rceil,
 \quad I=[E-Ap,E-ap),\quad w=A-a,
\]
then replace \(a\) by \(A\). Take every site of the interval still free after all previous allocations. This choice depends only on the arithmetic layout.

**Room.** With \(c=h+1+43/7\) we have \(A+c\le (50/43)(a+c)\). The 26-step factor is about <!-- const:growth -->50.470809<!-- /const -->, below 51. Thus the whole allocation uses at most \(L_h=(h+14)51^{h-8}<p^{h-1}-1\) rows, since \(L_h/p^{h-1}\) is bounded by the sum of those ratios over all \(h\ge9\), less than \(1/1000\) by the geometric series below. Equal-height allocations cannot overlap and the first row is untouched.

Beyond the eight sites budgeted in every row, extra losses on \(I\) are at most
\[
 A\left(\frac{19}{53}+\frac{45\cdot6}{53^4}
    +45\sum_{k\ge9}\frac{L_k}{53^{k-1}}\right)
 < 2A/5.
\]
The exact coefficient is <!-- const:loss -->1684652455579/4698844559348<!-- /const -->. Indeed previous ordinary endpoints of height at least two are spaced by 53 rows. Large base windows have endpoints spaced by \(53^4\) rows. For previously allocated height \(k<h\), earlier endpoints are positive multiples of \(53^{k-1}\) rows back from \(E\). Only those within \(A\) rows can contribute. Later ones are at least that spacing away and their windows are shorter. The present base window is excluded by \(a\ge6\). The displayed sum uses \(\sum_{n\ge1}(n+22)r^n=r/(1-r)^2+22r/(1-r)\) with \(r=51/53\).

**Counting.** At least \(45w-2A/5\) sites remain. Since \(50w\ge7(A+h+1)\), \(b(A)\le53A/52\) and \(\log_2 p<23/4\), their number exceeds \(1+(t+b(A))\log_2 p\). Thus at least three subsets agree modulo \(p^{t+b(A)}\) after normalization by \((E-Ap)!\).

**Missing hypothesis.** In each specified free set, some such fiber has at least three *distinct* lifts modulo \(p^{t+b(A)+1}\). Neither the count nor the finite experiments give this.

**Why it suffices.** At any finite endpoint take the base windows and all extra groups for jumps through that endpoint. Start with one choice per fiber, and empty subsets for the base windows. Correct digits from low to high. Each base window covers its assigned range. In each extra group the differences from its initial choice vanish below \(s+t\) and permit three values at that position, up to a unit. The 26 groups span the whole next digit by Cauchy–Davenport, since \(1+26(3-1)=53\). These changes preserve all previous corrections even though they may occur earlier in index order. This gives each finite congruence with first index 1 fixed, hence the FC assertion by Section 1. This implication uses no linear length requirement.

## 6. Reproduction and limits

The deterministic verifier (`windows_h5_h8/verify_404_c.py`) reads <!-- const:masks -->11790<!-- /const --> masks in `windows_h5_h8/witnesses.txt` plus `windows_h5_h8/masks5.txt`. It uses exact cyclic bitsets and integer Taylor coefficients. It checks the adaptive arithmetic for heights 9 through <!-- const:layout_max -->40<!-- /const --> and truncated normalized windows at precisions 2, 4, 8, 13, 30. These are arithmetic checks only. The distinct-lift hypothesis is unverified.

From `windows_h5_h8/` run (or run `./verify.sh` from the repository root):

```sh
python3 verify_404_c.py --self-test
python3 verify_404_c.py
g++ -O3 -std=c++17 replay.cpp -o /tmp/replay_h5_h8
cmp <(python3 verify_404_c.py --records) <(/tmp/replay_h5_h8)
```

The verifier produces stdout SHA-256 `231ab2b75e75e230f7dcddbe919e456d472c9c8d03ba680a65ec09f8d88a7b6d`. The self-test launches nine negative children and a restored control, checking exits 10 and 0 and the required tokens. The negative cases alter the lift count, reserved width, span cutoff, anchor size, packet origin, disjointness, available carries, parity coverage and one snapshot bit. The verifier checks both mask file hashes (`witnesses.txt` SHA-256 `eb3c262084a4e1f6e65f4da4a62de6a6564392d9d61bf335f25bf61e744d4ab3`).

The independent C++ arithmetic path in `windows_h5_h8/replay.cpp` substitutes actual positive endpoints, computes products from the whole window's origin and counts lifts directly at all 53 representative values. It also checks the arbitrary-site example and the two final parity counts. The Python and C++ record outputs agree byte-for-byte on all 13 lines (SHA-256 `eeee2cdb509167f91e09d3540b2c7b25ecf46f20e8b1141421a64ab524e4a9ea`). Both programs share the masks and mathematical layout. The comparison covers these projections, not the infinite step.
