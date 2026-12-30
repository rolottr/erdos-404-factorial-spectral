# Erdős 404(iii) · How far can one avoid exceptional origins?

**VERDICT: CONCRETE_REDUCTION.** Neither the uniform bound (R) nor FC part (iii) is proved.

Here is an unconditional finite result. Put \(p=\) <!-- const:prime -->53<!-- /const -->,
\(R_*=\) <!-- const:scale -->416000000<!-- /const --> and \(J(m)=v_p(m!)\).
For \(5\le R\le R_*\) let \(N=p^R,\ K=J(pN)\).
Choose \(A\) uniformly modulo \(p^K\) subject to \(p^{R+1}\mid A\) and
\(v_p(A+pN)=R+1\), taking nonnegative representatives. With probability
greater than \(1-p^{-100000}\), the subset sums of
\[
  \frac{(A+i)!}{A!},\qquad 2\le i<pN,
\]
cover every residue modulo \(p^K\). In particular, adjoining \((A+1)!\)
to a subset realizing \(-(A+1)\) gives a positive factorial sum of valuation
at least \(J(A+1)+K\), since \(p\nmid A+1\). This is a gain over the valuation
of the first term. The origin may be very large.

The proof avoids all small-energy subtests *simultaneously*. It uses two
disjoint full covers at jumps through five, and an explicit upper bound
\(p^{s/250}\) for the number of exceptional origin and frequency pairs
at every tested length \(s\). Section 6 shows why a fixed exceptional class,
if present, would eventually defeat this particular avoidance scheme.
The upper bound gives no guarantee for \(A=0\).

## 1. Target and scope

Inside namespace `Erdos404`, the [upstream text at 46eee3e1](https://github.com/google-deepmind/formal-conjectures/blob/46eee3e1f196a93e6e39056e7ca5157b0280baca/FormalConjectures/ErdosProblems/404.lean)
has blob `e474a3ca94982dd7d140c29507d8aa0716cb295d`.

```lean
def partialSum (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (u i).factorial

@[category research open, AMS 11, question]
theorem erdos_404.parts.iii : ∃ p : ℕ, p.Prime ∧ ∃ u : ℕ → ℕ,
      StrictMono u ∧ 1 ≤ u 0 ∧
        Tendsto (fun n => padicValNat p (partialSum u n)) atTop atTop := by
  sorry
```

The same prime and the same sequence must work at all precisions.
This is a text check; there is no Lean formalization here. The
earlier stage of this reduction credits Bado and Open Math Agents (OMA)
for the compactness and window arguments, and Durfee and Wang for
earlier Fourier methods. See the prior-work summary in
[`README.md`](../README.md).
The [OMA chain](https://github.com/lefttosolve2/open-math-agents/blob/7a46830da7cbad0e668778f7c70a81f5b753e1b3/reductions/erdos-404.R1.H1.R1.lean)
does not need a linear length bound for FC. The two parity conditions
from the following OMA reduction are sufficient conditions.
The disjoint sets below need not be the OMA parities.

Earlier review corrected both the initial anchors and the
autocorrelation identity: anchor residues must be computed at
a row ending at zero modulo the actual local power, never at an
arbitrary row base modulo \(p^3\). Sections 2–4 give the details again,
including the argument for the last differing row. Section 4 also gives
a density bound starting at the first initial scale \(r=3\). This addresses
the size of that list only; the per-origin weight objection remains.

> **Notation note:** Throughout this note, \(V_j = J(pj) = v_p((pj)!)\)
> denotes the valuation at row boundary \(pj\), whereas
> [`disjoint_lifts_h9_h10.md`](disjoint_lifts_h9_h10.md) and
> [`disjoint_windows_h5_h8.md`](disjoint_windows_h5_h8.md) write
> \(V(n) = v_p(n!)\). Also, the planted-fault label `missing fifth digit`
> in `verify_404_r2.py` refers to digit 7 (the fifth digit beyond the first
> two cover digits / the top digit of the group).

## 2. Intervals and the two disjoint covers

Write
\[
 V_j=J(pj)=j+J(j),\qquad h_j=V_j-V_{j-1}=1+v_p(j)\quad(j>0).
\]
An interval at scale \(R\ge4\) has origin \(a\ge0\), \(p^{R+1}\mid a\),
and \(1\le n\le p^R\) rows with \(v_p(a+pn)=h_n\).
Every right boundary \(E_j=a+pj\), \(1\le j\le n\), then has height \(h_j\).
Row \(j\) contains offsets \(0\le i<p\) with weights
\[
 w_{j,i}=\prod_{d=1}^{p(j-1)+i}(a+d),\qquad v_p(w_{j,i})=V_{j-1}.
\]
The product with no factors is 1. Group the four rows ending at each
multiple \(j\) of \(p^3\). The groups are disjoint. All other rows are
singletons. We use only intervals ending between groups, meaning
\(n\bmod p^3\notin\{p^3-3,p^3-2,p^3-1\}\).

For each singleton or group with first row \(b+1\) and last row \(j\),
divide all weights by \(w_{b+1,0}\). We need two disjoint sets of sites
whose individual subset sums each cover all residues modulo
\(p^{V_{j-1}-V_b+\min(5,h_j)}\).

* A singleton of height at most two uses \([2,17]\) and \([18,33]\).
  At height three use \([2,22]\) and \([23,43]\). These inclusive ranges
  cover \(p^2\) and \(p^3\), respectively, for the weights
  \(\prod_{d=1}^i(d-p)\). At the desired precision the actual ratios equal
  these weights because \(p^{h_j}\mid E_j\). Reserve every later offset
  in the singleton as a spare, namely \([34,52]\) or \([44,52]\).
* A group has terminal height \(h\ge4\) and normalized modulus \(p^{3+\min(5,h)}\).
  There are no spares in it. Put \(E=E_j\) and
  \(F_{m,i}(X)=\prod_{d=1}^i(X-mp+d)\).
  Relative to the first factorial at \(E-mp\), site \(i\) has weight \(F_{m,i}(E)\).
  Going from \(E-4p\) to \(E-mp\) multiplies the normalized weights by
  \(C_m=F_{4,(4-m)p}(E)\), of valuation \(4-m\) for \(1\le m\le4\).

Here are the successive choices in the group. Call the two sides 0 and 1.

1. In the first row use offset parity equal to the side. Both parities
   of \(F_{4,i}(0)\) cover \(p^3\), so this settles the first three digits.
2. In the last row use local offset parity equal to the side.
   Modulo \(p^4\), the even subset sums of \(F_{1,i}(0)\) fill everything,
   and the odd sums miss <!-- const:odd_missing -->1822<!-- /const --> residues.
   On side 1 also allow the pair of offsets \(\{0,52\}\) in row \(E-2p\).
   At \(h=4\) allow \(\{10,28\}\) there as another alternative. Choose at
   most one pair. Its shift relative to the last row is
   \[
    t_{i,j}=\frac{F_{2,i}(E)+F_{2,j}(E)}p
       \left(\frac{F_{2,p}(E)}p\right)^{-1}\pmod{p^4}.
   \]
   The first division is exact and the second quotient a unit.
   Indeed the verifier checks these claims modulo \(p^5\) for all
   \(E=p^4u\), \(0\le u<p\), which exhaust the dependence.
   At \(u=0\) the first shift is <!-- const:shift -->4773426<!-- /const -->
   and the odd cover together with its translate is full.
   At <!-- const:second_needed -->14<!-- /const --> values of \(u\)
   the second shift is needed, and the three translates including zero
   always suffice. Thus any residual multiple of \(p^3\) can be matched
   modulo \(p^7\), since \(C_1/p^3\) is a unit.
3. When \(h\ge5\), write \(E=p^5v\), allowing \(p\mid v\).
   The middle two rows start at \(E-3p\). On side \(b\in\{0,1\}\)
   take subsets of their offsets \(2i+b,\ 0\le i<p\).
   A bit \(i\) of a mask selects that offset. Side 1 forbids bits 26 and
   52 so the pair from step 2 stays free. No side 0 mask uses either site.
   For a mask put \(f(X)=\sum F_{3,2i+b}(X)\) over its set bits.
   The supplied masks satisfy \(p^6\mid f(0)\), \(p\mid f'(0)\).
   For every \(v\bmod p\) and each side,
   \[
    \left\{f(E)/p^6\bmod p\right\}
    =\left\{ f(0)/p^6+v f'(0)/p\bmod p\right\}=\mathbb F_p .
   \]
   Terms of degree at least two vanish modulo \(p^7\).
   Multiplying by \(C_3\) supplies digit seven without altering any lower
   digit. This completes the group.

The finite checks use a cyclic bitset starting at bit zero. At each
site the old bits are joined with their cyclic translate, exactly the
two subset choices. The pair test checks the intersection of translated
missing sets. [`spectral/masks.txt`](../spectral/masks.txt) contains
<!-- const:masks0 -->242<!-- /const --> and <!-- const:masks1 -->221<!-- /const -->
masks, extracted from the height-six witnesses in
[`windows_h5_h8/witnesses.txt`](../windows_h5_h8/witnesses.txt). We retained rows with first
column 6, omitted side 1 masks touching the pair, and kept a mask if it
added a previously missing input and output pair on its side. These are
<!-- const:projections -->5618<!-- /const --> verified projection conditions.
The augmentation by earlier pairs makes these full covers. The sides
mix global offset parities.

## 3. Spectral induction with a later first test

For \(x\in\mathbb R/\mathbb Z\), write \(\|x\|\) for distance to zero and
\[
 H(x)=\{x\}^2(1-\{x\})^2,\quad K_\lambda(x)=1-\lambda H(x),\quad
 \lambda_r=4(1-4/r)\quad(r\ge4).
\]
Write \(D_s(x)\) for the sum of \(H(wx)\) on the spare sites through row \(s\)
and \(L_{s,\lambda}(x)\) for the corresponding product of \(K_\lambda(wx)\).
Use the R2 spares from Section 2 throughout unless explicitly marked R1.
For each side \(b\), each group or singleton uses a uniform word, one mask
per residue of its normalized cover, for example the least bit mask in
each class. Let \(U_b(x)\) for this block be the mean of \(e^{2\pi i x S}\)
over the *actual* selected sums \(S\). Choices depend only on the block's
local normalized weights and heights. Write
\[
 G_{n,b,\lambda}(x)=L_{n,\lambda}(x)\prod_{\text{blocks through }n}|U_b(x)|^2 .
\]

For each \(r\ge5\), test lengths \(p^{r-1}<s\le p^r\) with \(p^5\mid s\).
Use \(p^{r+1}\mid a,\ v_p(a+ps)=h_s\). Test the characters
\[
  x=t/p^k,\quad k=V_{s-1}+\ell,\quad 6\le\ell\le h_s,\quad
  0<t<p^k,\quad p\nmid t .
\]
Call a character exceptional when \(D_s(x)<T_r=3r^2(r-1)/4\).
The first possible test is \(r=5,\ s=p^5=\) <!-- const:first -->418195493<!-- /const -->.
The following sufficient hypothesis remains **unproved**.

**(W)** For each \(r\) and fixed \(a\), on each side, the sum of
\(G_{s,b,\lambda_r}(x)\) over the exceptional characters and **all**
tested lengths at that scale and origin is at most \(1/(pr(r-1))\).
Omit lengths failing the endpoint condition.

The budget here is pooled at each scale. It allows the actual anchor
transforms. The changes to spares and grouping mean (W) is a different
test from R1's (R). We will also use a local version. For one root interval
it suffices that (W) hold on all aligned subintervals inside it, counting
only lengths contained there. In particular it suffices to have no
exceptional characters there.

For \(0\le\lambda\le4\), \(K_\lambda\in[0,1]\) has nonnegative Fourier
coefficients. In fact for \(g(u)=\{u\}(1-\{u\})\), the difference
\(g(u+x)-g(u)\) at \(0\le x\le1\) is \(x(1-x-2u)\) on \([0,1-x)\)
and \((1-x)(2y-x)\) at \(u=1-x+y,\ 0\le y<x\).
Integrating the squares gives \(H(x)/3\). Since \(\int_0^1g^2=1/30\),
\[
 K_\lambda(x)=1-\lambda/5+6\lambda\int_0^1g(u+x)g(u)\,du.
\]
The autocorrelation coefficients are squared moduli, summable by Parseval.
The same nonnegativity and summability hold for finite products with
integer dilations and squared word transforms, the latter by expanding
pairs of sums. Consequently any such product \(G\) satisfies
\[
 \sum_{v=0}^{q-1}G(y+v/q)\le\sum_{v=0}^{q-1}G(v/q) . \tag{1}
\]
Indeed only Fourier indices divisible by \(q\) survive summation.
Also \(|\cos(\pi x)|\le 1-4\|x\|^2\le K_\lambda(x)\), by
\(1-\cos(\pi u)=2\sin^2(\pi u/2)\) and the chord bound for sine
on \([0,\pi/4]\), with \(u=\|x\|\).

**Induction claim.** Under the local hypothesis, for each root as in Section 2,
\[
 \sum_{v=0}^{p^{V_n}-1}G_{n,b,\lambda_R}(v/p^{V_n})\le1+1/p . \tag{2}
\]
For a nonzero character locate its reduced denominator \(p^k\) by
\(k=V_{s-1}+\ell,\ 1\le\ell\le h_s\). The block containing row \(s\)
annihilates it whenever its covered exponent reaches \(k\) after accounting
for the initial weight valuation. This follows by summing a nontrivial
character on a complete residue system with a unit multiplier. The only
survivors can be at the end of a group with \(\ell\ge6\), giving the tests
above. All later blocks give 1. This proves the \(R=4\) base and covers
smaller lengths too.

At scale \(r\le R\) the prefix has the stated alignment. Since
\(\lambda_R\ge\lambda_r\), the exceptional part costs at most the (W)
budget. On the other characters lower \(\lambda_r\) to \(\lambda_{r-1}\).
Each spare kernel ratio is at most
\(1-(\lambda_r-\lambda_{r-1})H\), so the total ratio is at most
\[
 \exp\{-16T_r/[r(r-1)]\}=e^{-12r}\le p^{-3r}.
\]
Here \(\sum_{j=0}^{11}4^j/j!>53\).
Discard the final four-row group and enlarge to the grid modulo \(p^{V_s}\).
Split the first \(s-4\) rows into full lengths \(p^{r-1}\) and one remainder.
Each cut is between groups, since the remainder is \(-4\bmod p^3\).
There are at most \(p\) children, fewer than \(p\) full ones. Each full
child's endpoint has exact height \(r\). All child origins are multiples
of \(p^r\), and their relative boundary heights agree with the parent.
Their normalized blocks and spares are unchanged.

If a child starts after \(c\) rows and has length \(m\), its initial
factor has valuation \(V_c\) and \(V_{c+m}-V_c=V_m\).
Sum the highest \(V_m\) still free numerator digits for each child from
left to right. At this step the remaining denominator exponent is
\(V_s-V_c\) after the initial factor is removed. Later children do not
depend on those digits. This child sees a shifted complete grid modulo
\(p^{V_m}\), up to a unit permutation. Apply (1) and the induction bound.
The unassigned final exponent is \(V_s-V_{s-4}=h_s+3\). Thus the enlarged
sum costs at most \(p^{h_s+3}(1+1/p)^p<3p^{r+4}\).
There are at most \(p^{r-5}\) tested lengths. The total nonconstant mass
is bounded by
\[
 \sum_{r\ge5}\left(\frac1{pr(r-1)}+3p^{-r-1}\right)
 =\frac1{4p}+\frac{3p^{-6}}{1-1/p}<\frac1p .
\]
The zero character supplies 1, proving (2).

Choose both sides independently in every block, and independently include
each spare with probability \(1/2\). The modulus of the characteristic
function of this subset sum is bounded by the mean of the two \(G\)'s,
by the cosine inequality and \(2xy\le x^2+y^2\). Fourier inversion now
gives positive mass to every residue. In the first row both offsets 0
and 1 are unused.

**What (W) would prove.** Under universal (W) take \(a=0,\ n=p^R\)
for arbitrary \(R\). Each interval is allowed. Hit \(-1\) and adjoin
\(1!\). For each fixed finite set of indices pass successively to an
infinite subsequence stabilizing membership, and take a diagonal subsequence.
The limiting support contains 1 and excludes 0. For every integer \(K\ge1\)
all factorials from \(pK\) onward vanish modulo \(p^K\), so the stabilized
sum below \(pK\) vanishes modulo \(p^K\). Finite support would give a
positive integer divisible by every \(p^K\), impossible. Its increasing
enumeration \(u\) is strictly increasing with \(u(0)=1\). Once \(u(n)\ge pK\),
the sum of the first \(n+1\) terms contains every selected index below
\(pK\) and the remaining terms vanish modulo \(p^K\). This holds for every
later \(n\), and \(K=0\) is automatic. Positivity avoids the convention
at valuation of zero. This proves precisely the target **conditional on (W)**.

## 4. Explicit bounds for the two exceptional lists

Fix one \(r,s,\ell\). Count pairs of an admissible \(a\bmod p^k\) and a
unit \(t\bmod p^k\). A suffix records all phases \(xw_{j,i}\bmod1\) on
whole rows, including unused sites. Write \(m_j=k-V_{j-1}\).
The first phase of row \(j\) has unit numerator modulo \(p^{m_j}\).
Together with its immediate successor it recovers \(a\bmod p^{m_j}\)
by division and subtraction. At row 1 this recovers the full pair.

Work backwards. At the final row there are at most \(p^{2\ell}\) choices.
For \(j<s\) each fixed later suffix admits at most \(p^{2h_j}\) possible
preceding rows. Indeed lift the origin by \(h_j\) digits. For each lift
the row's first numerator \(b_j\) satisfies
\[
 b_j\left(\prod_{i=1}^{p}(a+p(j-1)+i)/p^{h_j}\right)
   \equiv b_{j+1}\pmod{p^{m_{j+1}}}.
\]
The factor in parentheses is the entire product divided by \(p^{h_j}\)
and is a unit. Thus there are at most \(p^{h_j}\) numerator lifts.
Imposing alignment can only reduce the count.

**Last differing row.** For two continuations of a fixed suffix,
reverse the two phase paths from the last position of row \(j\),
calling them \(x_i,x'_i\). With \(E=a+pj,\ E'=a'+pj,\ h=h_j\),
\[
 x_{i-1}=(E-i)x_i,\qquad x'_{i-1}=(E'-i)x'_i.
\]
Extend to indices \(-1,-2\). The two paths agree there by the common
suffix, or both vanish there at the terminal row. Write
\(z=x-x'\), \(Dz_i=z_{i-1}+i z_i\), and
\[
 v_i=(z_i,Dz_i)^{\mathsf T},\quad
 M=\begin{pmatrix}0&1\\-EE'&E+E'\end{pmatrix},\qquad
 v_{i-1}=(M-iI)v_i.
\]
This follows from \(Dx=Ex\), \(Dx'=E'x'\).
Then \(Mv_0=(Dz_0,D^2z_0)^{\mathsf T}=0\).
For \(1\le i<p\) the determinant of \(M-iI\) is a unit on \(p\)-primary
torsion. Hence \(Mv_i=0\) throughout that row. If \(z_0=0\), then
\(v_0=0\) and the whole row agrees. Otherwise, by the adjugate of \(M\),
\[
  p^{2h}z_0=0,\qquad z_{i-1}=-i z_i\quad(1\le i<p).       \tag{3}
\]
The two branches therefore cannot be arbitrarily close at every site.

**Original R1 list, including its initial scales.** The R1 test has
\(\ell\ge4,\ p^3\mid s\), the last nine sites of every row as spares,
and threshold \(3r(r-1)(r+2)\). At \(h=1\), enumerate \(z_0=b/p^2\)
for \(1\le b<p^2\) by (3), using inverses of \(i!\) modulo \(p^2\). The
minimum of \(\sum_{i=0}^8\|z_i\|^2\) is
<!-- const:separation_num -->879843<!-- /const --> / <!-- const:separation_den -->7890481<!-- /const -->
at \(b=\) <!-- const:minimizer -->144<!-- /const -->, greater than \(1/9\).
If both paths had row energy below \(1/64\), all these phases of each path
would have norm below \(1/6\) since \(H(1/6)>1/64\). Each squared norm
would then be bounded by \(36H/25\). By the triangle inequality the
sum of squared differences would be at most \(4(36/25)/64<1/9\).
Thus there is at most one such continuation.

Mark height-one rows with energy at least \(1/64\). The count is bounded
by \(m=192r(r-1)(r+2)\le s/20\). Check \(r=3,4,5\) at respective
lower bounds \(p^3,2p^3,p^4\) for \(s\). Thereafter the polynomial grows
by a factor below 4 per step while the lower bound \(p^{r-1}\) grows by
\(p\). Raw branching at all higher jumps costs exponent at most
\(2(\lfloor s/p\rfloor+J(s))\le(2/p+2/(p-1))s\).
Mark patterns number at most \(16^m(17/16)^s\) by the binomial theorem.
Use \(16^7<p^5,\ (17/16)^{60}<p\) and charge two digits per mark.
The total base-\(p\) exponent is at most
\[
 s\left(\frac2p+\frac2{p-1}+\frac1{60}+\frac{2+5/7}{20}\right)<s/4.
\]
This bounds the R1 joint list by \(p^{s/4}\) starting at \(r=3\).
Even this count does not bound its weight at a prescribed origin.

**R2 list.** Call the singletons with \(h\le2\) ordinary.
At most one continuation at such a row has energy below \(1/640\).
Otherwise on both paths the last twelve sites have norm below \(1/24\),
because \(H(1/24)>1/640\) and \(H\) increases with norm.
Use centered representatives for the differences in (3).
They have magnitude below \(1/12\), so the relations through \(i=11\)
hold in the reals, since the absolute value of each integer error
is strictly below 1. Hence \(z_0=-11!z_{11}\) as real numbers.
The nonzero \(z_{11}\) has magnitude at least \(1/p^4\), contradicting
\(11!>p^4\).

Mark ordinary rows of energy at least \(1/640\). Each retained path
has at most \(M_r=640T_r=480r^2(r-1)\) marks. With the pattern fixed,
pay at most four digits per mark. The number of patterns is at most
\(s^{M_r}(1+1/s)^s\le3p^{rM_r}\). At the other rows charge all possible
digits, an exponent of at most
\[
 2\sum_{p^2\mid j,\ j\le s}h_j + 6\lfloor s/p^3\rfloor
 \le s\left(\frac4{p^2}+\frac2{p(p-1)}+\frac6{p^3}\right).
\]
Indeed \(h_{p^2i}=3+v_p(i)\) and the three extra rows of each group
have height one. No independence of marks is assumed.
For \(r=5,6\), the mark budgets are <!-- const:marks5 -->48000<!-- /const -->
and <!-- const:marks6 -->86400<!-- /const --> and the lengths are at
least \(p^5,2p^5\), respectively. These bases and \(r=7,\ s\ge p^6\)
satisfy \(800(1+(r+4)M_r)\le s\). From \(r=7\) the left side grows
by a factor below 4 at each step, by taking the ratios of the factors,
while \(p^{r-1}\) grows by \(p\). Since
\[
 \frac4{p^2}+\frac2{p(p-1)}+\frac6{p^3}+\frac1{800}
   <\frac1{250},
\]
the joint R2 list has at most \(p^{s/d}\) entries for **every** test,
where \(d=\) <!-- const:denominator -->250<!-- /const -->.

**Asymptotic refinement.** The R1 quasipolynomial bound also survives
the missing spare sites in the groups. We include the details because
a reference to the original detector alone would skip this issue.
For \(h\ge2\) there are at least \(p^{h-1}\ge 2h+5\) rows through \(j\)
and \(2hp<p^h\). Some \(Mv_i\ne0\) for \(i\le2hp\). Otherwise
\(v_0=(2hp)!\,v_{2hp}=0\) since \(p^{2h}v_{2hp}=0\), a contradiction.
At the first such \(i\), \((M-iI)Mv_i=0\), so \(p\mid i\) and
the order of \(Mv_i\) is at most \(p^{2v_p(i)}\le(2hp)^2\) by the
adjugate, as both endpoints have height \(h\).

If the row \(j-i/p\) is grouped, continue backwards to the first
singleton, at distance \(d\le4\) rows. Otherwise put \(d=0\).
In these additional steps each crossed multiple \(i+bp,\ 1\le b\le d\),
corresponds to a height-one boundary. This follows by subtracting
one to four from the group's terminal row, a multiple of \(p^3\).
Each determinant has valuation two there and zero at intervening steps.
Since \(M\) commutes with the transition, \(Mv\) stays nonzero and its
order grows by at most \(p^{2d}\) by the adjugate. Take two more unit
steps. At \(m=i+dp+2\) the coordinates of \(Mv_m\) are
\[
 z_{m-1}+mz_m,\qquad z_{m-2}+(2m-1)z_{m-1}+m^2z_m .
\]
Thus some one of the last three spare positions has difference norm
at least \(\delta_r=p^{-8}(2p(r+1)+4p+3)^{-4}\).
For \(h=1\) use the nonzero \(v_0\) itself, of order at most \(p^2\),
and move back to the first singleton in the same way, using \(v\)
in place of \(Mv\). This only needs the last two sites. A grouped row
has room for this move because the first group ends at \(p^3\).

Mark the last-three singleton sites with norm at least \(\delta_r/4\).
Since \(H(x)\ge\|x\|^2/4\), there are at most \(64T_r/\delta_r^2=O(r^{11})\)
marks. Record their locations and fractional parts rounded down to
bins of width \(\delta_r/4\). Identical codes would have differences
strictly below \(\delta_r\) everywhere observed, impossible by the
last differing row argument. This gives \(\exp(O(r^{12}))\) codes
as each mark costs \(O(r)\) bits. A suffix-only code confines any
disagreement to its first \(2(r+1)+4\) rows, since the detector needs
no earlier row than that far back. The remaining lifts cost
\(p^{O(r^2)}\) per code. Backward traversal pruning at the threshold
therefore still takes \(\exp(O(r^{12}))\) bit operations, including
the rejected immediate children, since all arithmetic per path is
polynomial in \(s\). This estimate is separate from the explicit
all-scales bound above.

## 5. Simultaneous avoidance through a finite horizon

First choose \(A\bmod p^K\) uniformly among multiples of \(p^{R+1}\)
without imposing the last endpoint condition. At scale \(r\le R\) consider
all candidate origins \(a=A+pb\), with
\(b\in\{0,p^r,\ldots,p^R-p^r\}\).
Every aligned subtest of the root is included. We may overcount tests
extending beyond the right edge. For a fixed \(s,\ell\) the exponent
\(k=V_{s-1}+\ell\le K\). When also averaging uniformly over \(b\),
the resulting \(a\bmod p^k\) is exactly uniform among multiples of
\(p^{r+1}\). The offset supplies all base-\(p\) digits from \(r+1\)
through \(R\), while \(A\) supplies the higher digits. Truncation at
a smaller \(k\) preserves uniformity.

There are \(p^{R-r}\) candidate starts, and \(k\ge s\).
Thus the expected number of starts having any exceptional path for
this test is at most
\[
 p^{R-r}p^{s/250}p^{-(k-r-1)}
     \le p^{R+1-249s/250}.
\]
This uses a count across all origins only once. There is only one
\(r\) for each \(s\) and at most \(s\) choices of \(\ell\).
For \(s\ge p^5\), \(s\le p^{s/1000}\). Indeed
\(p^d\ge1000(d+1)\) for integers \(d\ge6\) by induction, so take
\(d=\lfloor s/1000\rfloor\). The union bound therefore gives
\[
 \Pr(\text{some exception})
 \le\sum_{s\ge p^5}p^{R+1-199s/200}
 <2p^{R+1-199p^5/200}.
\]
The exact slack \(199p^5-200(R_*+100002)\) equals
<!-- const:safety -->902707<!-- /const -->. Conditioning on the terminal
height of the root costs a factor \(p/(p-1)\) because \(K\ge R+2\).
Consequently the probability of any exception after conditioning is
less than \(p^{-100000}\). In the complementary event (2) applies by
absence of every low term in (W). This proves the finite result.

## 6. Why this does not yield one infinite sequence

Fix any one allowed test \((r,s,\ell)\) and a single exceptional
origin class \(a_0\bmod p^k\), if there is one. The factorial ratios
and characters in this test depend only on this residue. Also
\(k\ge r+2\) so the endpoint condition repeats. For any root
\(R\ge k\) and any \(A\equiv0\bmod p^{R+1}\), take
\(b=(a_0\bmod p^k)/p\). This is a multiple of \(p^r\), and
\[
 b\le p^{k-1}-p^r,\qquad b+s\le p^{k-1}.
\]
The bad test therefore occurs inside that root. Even a single
forbidden class would prevent avoiding **all** aligned subtests
forever. This applies also to a class violating a local weight test,
with the precision increased to the maximum needed by its finite sum.
It does not prove that any such class exists, or that a failing
sufficient test prevents actual coverage.

Nor does choosing a subsequence of endpoints remove every intervening
obligation. For any solution and any integer \(E\ge1\),
\[
 \sum_{u(i)<E}u(i)!\equiv0\pmod{p^{J(E)}} .
\]
Take a sufficiently late partial sum and delete terms with index
at least \(E\). Each deleted factorial is already a multiple of the
modulus. This identity constrains earlier choices even at a skipped
endpoint. Finally, allowing the minimum to go to infinity in a diagonal
argument can give the empty support.

**Remaining step.** One can prove (W) by showing \(D_s\ge T_r\)
everywhere on its test domain, or by controlling the weights of the
survivors. Neither follows from separation of distinct paths.
The terminal relation \(Mv_0=0\) used in Section 4 need not hold on an
interior stretch of a single path. The current result controls how many
origins can be involved and supplies the finite horizon, while leaving
the needed uniform weight estimate unresolved.

## 7. Exact replay and limits

From the repository root run `./verify.sh`, or replay this component directly:

```sh
python3 spectral/verify_404_r2.py --self-test
python3 spectral/verify_404_r2.py --self-test control
python3 spectral/verify_404_r2.py
cc -std=c11 -O2 -Wall -Wextra spectral/replay.c -o /tmp/verify404r2
cmp <(python3 spectral/verify_404_r2.py --records) <(/tmp/verify404r2 < spectral/masks.txt)
```

The first command deliberately exits 10 after twelve named failures.
The restored control exits zero. The ordinary verifier checks a
script-bound manifest (`spectral/constants.json`), regenerated by `--emit`,
and produces stdout SHA-256
`b875d4701fd6ecc7bcc952d4fd1bb3087c4b3d834d354b1cdcecd2ca9a450a5a`.
The C checkpoint builds the last-row subset sums by direct enumeration of
distinct residues, tests intersections by multiplying gaps by the row unit,
and evaluates the middle masks at \(E=p^5(p+u)\) starting from \(E-4p\).
The Python records use the normalized jets with the first-row unit.
The 24,592 records agree byte-for-byte (SHA-256
`1f2d008094528459a7dbeb539145c5ed3848161aafa2b842da914d7cd0e53c4e`).
An additional independent C implementation using byte-array DP rather than
cyclic bitsets (`independent_checks/ref_r2_covers.c`) independently confirms
all singleton covers, parity covers, the 1822 missing odd residues, the
\(u=0\) shift 4773426, and the 14 values of \(u\) requiring `{10,28}`.

The verifier also checks the R1 minimum on all 2,808 nonzero differences,
the threshold and growth bases and sample boundaries out to \(r=10000\).
Companion tests use constructed endpoint pairs at heights
\(1,2,3,4,5,6,27,53,107\). Offset tests use
<!-- const:averages -->8<!-- /const --> cases on four small grids with
\(p=3,5\) and moduli below or above the root alignment precision.
The huge finite horizon is obtained by the inequalities of Section 5.
The verifier does not enumerate its roots, check (R) or (W), or construct
an infinite witness.
