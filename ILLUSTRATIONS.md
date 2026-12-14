# Unnumbered illustrations in the paper

This audit accompanies the sources identified by [statements.json](statements.json).
All seven numbered examples have entries in the [proof guide](THEOREMS.md).
An entry can link several general results. Line numbers refer to the TeX files in the paper’s `sections/` directory.

## Quantifier elimination in the reduct, Section 2.4

In `scalar_calculus.tex`, lines 221–228, the paper compares the modulars
of multiples of two positive unit vectors. [Their quantifier-free types](ConditionalKernelsPaper/ReductFormula.lean#L56)
in the Banach-lattice language agree because each positive unit vector
gives a lattice isometric embedding of the real line.

For $r<s$, use the [product model](Library/NakanoLattices/MetricImaginaries/BinaryProductModel.lean#L36)
of Section 10. Choose two distinct values $d<e$ in its dense exponent
sequence. Each level has positive mass. The [normalized indicators](ConditionalKernelsPaper/ReductExample.lean#L48)
$x,y$ satisfy $\Theta(2x)=2^d<2^e=\Theta(2y)$.

To verify the failure of quantifier elimination directly, Lean also gives
a [formula in the reduct](ConditionalKernelsPaper/ReductFormula.lean#L28). For $x\geq 0$ of norm one it computes

$$
\frac14\sup_{0\leq z\leq x}\min(\|z\|,\|x-z\|).
$$

The quantified variable $w$ ranges over the unit ball and $z=x\wedge |w|$.
The factor $1/4$ comes from the metric on the ball of radius two.
On the $d$-level, [the sum of the two norm powers](ConditionalKernelsPaper/ReductBands.lean#L32)
is at most one. Bisecting that level attains $2^{-1/d}/4$ for the
normalized indicator. The [values differ](ConditionalKernelsPaper/ReductExample.lean#L114)
at $x,y$, ruling out [uniform approximation by quantifier-free formulas](ConditionalKernelsPaper/ReductExample.lean#L138).
At constant exponent $p_0$, [a quantifier-free connective](ConditionalKernelsPaper/ReductBands.lean#L78)
recovers the normalized modular on each ball from $\Theta(f)=\|f\|^{p_0}$.

## Constant-exponent Bernoulli example, Sections 6 and 9

For $a>0$, put $A=\{a\}$, $u=a\chi_E$, $v=a\chi_F$ and $B=\{a,u\}$.
At constant exponent, [the mass at one](ConditionalKernelsPaper/ConstantBernoulli.lean#L149)
of $u/a$ over $A$ is $\nu_a(E)/\Theta(a)$. Suppose this is $1/2$.

In `geometric_extensions.tex`, lines 10–26, [the two atoms](ConditionalKernelsPaper/ConstantBernoulli.lean#L141)
after naming $u$ are $E$ and its complement relative to $e_a$.
The [full law of the copy](ConditionalKernelsPaper/ConstantBernoulli.lean#L183)
over $B$ agrees with that of $u$ over $A$ exactly when
$\nu_a(F\wedge E)=\nu_a(F\wedge E^c)=\Theta(a)/4$.
Lean [constructs such a pair](ConditionalKernelsPaper/ConstantBernoulli.lean#L63)
by splitting the original atomless algebra. For any such pair it proves
[the probability identities](ConditionalKernelsPaper/ConstantBernoulli.lean#L191)
and [$v\equiv_A u$ with $v\ne u$](ConditionalKernelsPaper/ConstantBernoulliSlices.lean#L47).

In `canonical_bases.tex`, lines 128–145, [the lower slices](ConditionalKernelsPaper/ConstantBernoulliSlices.lean#L66)
are computed at every real level $0<t<1$.

| Slice | $0<t\leq 1/2$ | $1/2<t<1$ |
| --- | --- | --- |
| $S_t(u/A)$ and $S_t(v/A)$ | $0$ | $a$ |
| $S_t(u/B)$ | $u$ | $u$ |
| $S_t(v/B)$ | $0$ | $a$ |

The [join of the supports](ConditionalKernelsPaper/ConstantBernoulliSlices.lean#L84)
of the slices of $u$ over $A$ is $e_a$, strictly larger than $E$.
The construction uses the Boolean splitting hypothesis. The type and slice
theorems use the same saturation and homogeneity hypotheses as the general
results in the paper.

## Weighted Bernoulli example, Sections 5–7 and 9

The construction uses the paper’s product with coordinates $(q,x,y)$.
[The exponent law](Library/NakanoLattices/MetricImaginaries/BinaryProductLaw.lean#L23)
puts mass $2^{-j}$ at the $j$th point of a dense sequence in $K$, starting
with $j=1$. [The product model](ConditionalKernelsPaper/WeightedModel.lean#L152)
is atomless and has essential range $K$.
[The elementary embedding](ConditionalKernelsPaper/WeightedModel.lean#L169)
and [the transported coordinates](ConditionalKernelsPaper/WeightedModel.lean#L179)
give a positive anchor in the unit ball of the saturated model with modular one.
The subsequent theorems work with any realization of these coordinates.
The hypotheses on the two conditional probabilities are proved from the product law.

Write $d=[p>\beta]$, $c=a\chi_d$, $u_\alpha=c\chi_{[x\le\alpha]}$,
$u=u_{1/\sqrt 2}$ and $v=c\chi_{[y\le 1/2]}$. The parameter sets
are $A=\{a\}$ and $B=\{a,u\}$.

| Paper passage | What Lean proves |
| --- | --- |
| §5, `conditional_kernels.tex` 59–90 | The [anchor](ConditionalKernelsPaper/WeightedProduct.lean#L72) is $(2x)^{1/q}$. It has [full support](ConditionalKernelsPaper/WeightedModel.lean#L86). On $d$ the [original probabilities](ConditionalKernelsPaper/WeightedModel.lean#L121) are $1/\sqrt 2$ and $1/2$. The [change of weight](ConditionalKernelsPaper/WeightedProduct.lean#L84) gives $2x\,d\mu$, so the [weighted probabilities](ConditionalKernelsPaper/WeightedCoordinates.lean#L154) are both $1/2$ there and zero elsewhere. For an interior cut, [the vector $c$](ConditionalKernelsPaper/WeightedExample.lean#L68) is definable over $a$ and lies outside its generated closed sublattice. |
| §6, `geometric_extensions.tex` 28–38 | [Over $B$](ConditionalKernelsPaper/WeightedCoordinates.lean#L164), $u/a$ has mass $u/a$ at one. The entire law of $v/a$ over $B$ agrees with that of $u/a$ over $A$. The [Bernoulli law criterion](ConditionalKernelsPaper/WeightedLaws.lean#L117) covers all bounded Borel tests. |
| §7, `nondividing.tex` 211–223 | [The two components](ConditionalKernelsPaper/WeightedExample.lean#L133) have equal types over $A$. Over $B$ the type of $u$ divides over $A$ and that of $v$ does not. For [any nonzero $h$ disjoint from $a$](ConditionalKernelsPaper/WeightedExample.lean#L140), adjoining $h$ leaves the law of $v$ unchanged, but the projection of $v+h$ changes from $v$ to $v+h$ and its type divides. |
| §9, `canonical_bases.tex` 591–601 | [The three slices](ConditionalKernelsPaper/WeightedExample.lean#L78) at $3/4$ are $c,c,u$ in the order of the display. The conditional mass for $u_\alpha$ is [$\alpha^2\chi_d$](ConditionalKernelsPaper/WeightedCoordinates.lean#L139). For $0<\alpha<1$, [the types are pairwise distinct](ConditionalKernelsPaper/WeightedExample.lean#L91) with [common least definably closed real base](ConditionalKernelsPaper/WeightedExample.lean#L102) $\operatorname{dcl}(c)$. The [automorphism criterion](ConditionalKernelsPaper/WeightedExample.lean#L112) identifies $c$ as a real canonical base for each global nondividing extension. |

The real bases are named in every ball containing their elements. As in the
general criteria, saturation, homogeneity and the relevant smallness hypotheses
are explicit. The least-base assertion is an `IsLeast` statement among real
definably closed subsets of $\operatorname{dcl}(a)$.

## Two global extensions in the equality language, Section 7

The example after Theorem 7.5 (`nondividing.tex`, line 168) uses
[a discrete two-point structure](ConditionalKernelsPaper/FiniteEquality.lean#L47)
with no named elements. Finiteness gives [stability](ConditionalKernelsPaper/FiniteEquality.lean#L113).
The [unique one-type over the empty set](ConditionalKernelsPaper/FiniteEquality.lean#L171)
has [two distinct global extensions](ConditionalKernelsPaper/FiniteEquality.lean#L200).
[Every global one-type](ConditionalKernelsPaper/FiniteEquality.lean#L206) is one of these,
and the [transposition](ConditionalKernelsPaper/FiniteEquality.lean#L221) exchanges them.

Both points belong to [the imaginary algebraic closure of the empty set](ConditionalKernelsPaper/FiniteEquality.lean#L302).
Thus [both extensions are nonforking](ConditionalKernelsPaper/FiniteEquality.lean#L348)
in the sense of Section 7. Their interpretations in the imaginary expansion
are invariant over $\operatorname{acl}^{\mathrm{eq}}(\varnothing)$.
Neither extension has the invariance over $\varnothing$ required by Theorem 7.5.

## Moving thresholds over a fixed model, Section 9

In §9 (`canonical_bases.tex`, lines 390–413) the product and anchor
$a=(2x)^{1/q}$ are those of §5. Here $K$ may be a singleton. The
[$(q,x)$-space](ConditionalKernelsPaper/MovingBase.lean#L67) is atomless
because of the $x$-coordinate. Pullback by the first projection
[preserves the modular](ConditionalKernelsPaper/MovingBase.lean#L58) and
[is elementary](ConditionalKernelsPaper/MovingBase.lean#L94). Its
[image in each ball](ConditionalKernelsPaper/MovingBase.lean#L101) consists
of [the functions of $(q,x)$ alone](ConditionalKernelsPaper/MovingBase.lean#L112).
Call this fixed submodel $M$.

The anchor [belongs to $M$](ConditionalKernelsPaper/MovingBase.lean#L135).
On its support, [the conditioning algebra](ConditionalKernelsPaper/MovingBase.lean#L151)
is exactly the algebra of $(q,x)$-events. The ratio cuts of vectors in $M$
belong to that algebra. Conversely, for every cylinder $D$ over $(q,x)$,
the component $a\chi_D$ belongs to $M$ and its ratio cut at zero recovers $D$.

Under the weighted measure $y$ is [conditionally uniform](ConditionalKernelsPaper/MovingSlices.lean#L107).
For [the vector $w_\alpha=a\chi_{\{y\le\alpha\}}$](ConditionalKernelsPaper/MovingSlices.lean#L93),
the conditional mass of $w_\alpha/a$ at [zero](ConditionalKernelsPaper/MovingSlices.lean#L128)
is $1-\alpha$ and at [one](ConditionalKernelsPaper/MovingSlices.lean#L123)
is $\alpha$. The [lower quantile](ConditionalKernelsPaper/MovingSlices.lean#L149)
is $Q_\alpha(z)=\mathbf 1_{\{z>1-\alpha\}}$, including the value zero at equality.
[Changing the covering anchor](ConditionalKernelsPaper/MovingSlices.lean#L25)
identifies the calculation at $a$ with the intrinsic slice over $M$.
For $0<\varepsilon<t<1$, Lean proves [the jump](ConditionalKernelsPaper/MovingSlices.lean#L197)

$$
S_t(w_{1-t}/M)=0,\qquad S_t(w_{1-t+\varepsilon}/M)=a,\qquad
\Theta(w_{1-t+\varepsilon}-w_{1-t})=\varepsilon.
$$

The inputs [converge in norm](ConditionalKernelsPaper/MovingSlices.lean#L210)
as $\varepsilon\downarrow0$, while the slices stay distance one apart.
The map is [discontinuous within the unit ball](ConditionalKernelsPaper/MovingSlices.lean#L216).
Lean checks [failure of uniform continuity on this sort](ConditionalKernelsPaper/MovingSlices.lean#L224).
This excludes the slice as a coordinate of a uniform canonical base by
[Ben Yaacov, Lemma 1.7](https://math.hawaii.edu/home/jla/169-530-1-PB.pdf#page=5).
The general necessity of uniform continuity is the cited result.

For the same quantile, Lean verifies [the integrated power and its continuity](ConditionalKernelsPaper/MovingSlices.lean#L167)
in $\alpha\in(0,1)$ for each $q\in K$,

$$
\int_0^t Q_\alpha(z)^q\,dz=\max(t-1+\alpha,0).
$$

## Identical slices and different types, Section 9

In `canonical_bases.tex`, lines 415–422, [equal band projections](ConditionalKernelsPaper/ZeroSlices.lean#L69)
give equal slices for every parameter-free lattice term at every rational
level in $(0,1)$. If the projection vanishes, [every such slice is zero](Library/NakanoLattices/CanonicalBases/SmallestRealBase.lean#L152).

For $0\ne x\perp A$, [the comparison with zero](ConditionalKernelsPaper/ZeroSlices.lean#L41)
uses the norm predicate in any ball containing $x$. Lean proves

$$
\mathcal S_A(0)=\mathcal S_A(x),\qquad
\operatorname{tp}(0/A)\ne\operatorname{tp}(x/A).
$$

In fact, $S_t(0/A)=S_t(x/A)=0$ for every real $0<t<1$.
This comparison needs no saturation. Under the paper’s saturation and
homogeneity hypotheses, Lean [constructs a witness in the unit ball](ConditionalKernelsPaper/ZeroSlices.lean#L120)
for every small $A$. The extension from the empty set preserves the
nonzero norm and keeps the projection onto the parameter band zero.

## One positive generator at constant exponent, Section 9

The first claim after Example 9.10 (`canonical_bases.tex`, lines 648–652)
specializes Propositions 9.8 and 9.9 to $K=\{p_0\}$. The
[weighted exponent law](ConditionalKernelsPaper/ConstantBases.lean#L38)
is $\lambda_a=\Theta(a)\delta_{p_0}$. Hence $a\,h(p)=h(p_0)a$ in the
generator isometry and [the real definable closure](ConditionalKernelsPaper/ConstantBases.lean#L70)
of $a$ is $\mathbb R a$.

The [conditioning algebra](ConditionalKernelsPaper/ConstantBernoulli.lean#L110)
has only the empty and full events on the support of $a$. Lean proves
[the classification in both directions](ConditionalKernelsPaper/ConstantBases.lean#L99)

$$
D\subseteq\operatorname{dcl}(a)\ \text{and}\ \operatorname{dcl}(D)=D
\quad\Longleftrightarrow\quad D=\{0\}\ \text{or}\ D=\mathbb R a.
$$

For any finite tuple, [the closure of its term slices](ConditionalKernelsPaper/ConstantBases.lean#L131)
is the least such $D$ over which its type over $\operatorname{dcl}(a)$
does not divide. The proof uses the general theorem’s smallness hypothesis
on $\operatorname{dcl}(a)$. The two possibilities coincide when $a=0$.

## Two generators at constant exponent, Section 9

The last sentence of §9 (`canonical_bases.tex`, lines 652–654) takes
$1$ and $t$ in real $L^{p_0}([0,1])$, where $1\le p_0<\infty$.
The [atomless model](ConditionalKernelsPaper/IntervalLp.lean#L37) uses
the Lebesgue measure algebra. Sending an $L^{p_0}$ class to its rational cuts
gives a [surjective linear isometry](ConditionalKernelsPaper/IntervalLp.lean#L97)
that [preserves absolute values](ConditionalKernelsPaper/IntervalLp.lean#L111)
and [identifies the modular](ConditionalKernelsPaper/IntervalLp.lean#L119)
with $\int_0^1 |f(t)|^{p_0}\,dt$.
Lean identifies the images of [the constant one](ConditionalKernelsPaper/IntervalLp.lean#L132)
and [the coordinate function](ConditionalKernelsPaper/IntervalLp.lean#L135).

The support of $1$ is full. The [ratio $t/1$](ConditionalKernelsPaper/TwoGenerators.lean#L48)
has rational upper cuts $\{t>r\}$, $r\in\mathbb Q$. These cuts
[generate the whole measure algebra](ConditionalKernelsPaper/TwoGenerators.lean#L57)
under Boolean operations and countable joins.

Let $J$ be an [elementary embedding](ConditionalKernelsPaper/TwoGenerators.lean#L79)
into a sufficiently saturated and strongly homogeneous Boolean model $M$.
Pulling the conditioning algebra of $J1,Jt$ back along $J$ gives an algebra
containing those cuts. Hence every $x/1$ is measurable over the pullback,
and the ratio criterion gives definability of $Jx$ over $J1,Jt$.
Conversely, the elementary image contains the parameters and is definably
closed. Lean proves [the equality](ConditionalKernelsPaper/TwoGenerators.lean#L105)
in every ball sort,

$$
\operatorname{dcl}_M(J1,Jt)=J\bigl(L^{p_0}([0,1])\bigr).
$$

## Short calculations in the exposition

The calculation with $x_1-x_2$ in Section 9 is already covered by
[the two norm identities](Library/ConditionalKernelsNondividing/FairBitNakanoWitnesses.lean#L109)
and [the fair-bit argument](ConditionalKernelsPaper/Joint.lean).

The opening ratio-cut identity in Section 2 has a
[rational-threshold proof](Library/NakanoLattices/ParameterBands/SupportRatioTransport.lean#L75).
The [positive truncation argument](Library/NakanoLattices/ParameterBands/BandProjectionTransport.lean#L66)
is related to Section 2.6. The index does not separately certify the signed
clipping and increasing-support limits in lines 317–320. The calculation of
$\Theta(u-b)$ before Proposition 5.3 illustrates the more general modular
integral argument there.
