# Dimension-free bounds for half deletion

[Solution.lean](../Solution.lean) gives the challenge statements. The bound comes from
an estimate for every positive deletion budget $m \le n$. The estimate uses
one carefully chosen survivor to control the stochastic latent. The resulting
deterministic code works for **every** survivor.

## Choosing a survivor

Let $A,B$ be conditionally independent copies of a latent given the full word $X$.
Under this joint law write

$$
t = \operatorname{TC}(X\mid A),\qquad
d = I(B;X\mid A),\qquad
r = \max_{|D|=m} I(A;X_D\mid X_{-D}).
$$

For a set $S$ of coordinates define

$$
F(S)=\sum_{i\in S}H(X_i\mid A)-H(X_S\mid A,B).
$$

By the chain rule, the sum of the decreases upon removing one coordinate is

$$
\sum_{i\in S} [F(S)-F(S\setminus\{i\})]
= F(S) + H(X_S\mid A,B)
-\sum_{i\in S}H(X_i\mid X_{S\setminus\{i\}},A,B)
\ \ge\ F(S).
$$

The last two terms form the conditional dual total correlation, which is
nonnegative. Each removal of a coordinate with largest decrease therefore
retains at most the fraction $(|S|-1)/|S|$ of the previous value.
Starting with $F([n])=t+d$ and removing $m$ coordinates gives a survivor
$Z=X_S$ with

$$
n I(B;Z\mid A) \le n F(S) \le (n-m)(t+d).
$$

The first inequality is conditional subadditivity on $S$.
[BlockSelection.lean](BlockSelection.lean) implements the argument using
the upstream masked words. The proof uses multiplication throughout, including
at an empty survivor.

For $D=[n]\setminus S$, the chain rule and $I(B;A\mid X)=0$ give

$$
d-I(B;Z\mid A)
= I(B;X_D\mid Z,A)
= I(B;X_D\mid Z)-I(B;A\mid Z)
\le r.
$$

Here $(B,X)$ has the same law as $(A,X)$. Combining both inequalities yields

$$
\boxed{m(t+d)\le n(t+r).}
$$

This is [scaled_defect](BlockReplica.lean). It needs no assumption of optimality
of the stochastic latent.

## Grouping posterior samples

Now draw $A,D,B$ independently from the posterior $q_x$ given $X=x$.
In this part $D$ denotes a third draw. Write $w_a=P(A=a)$,
$R_a(b)=P(B=b\mid A=a)$, and $J(a,b)=w_aR_a(b)$. The edge law $J$ is
symmetric. Set

$$
v=\sum_{a,b}J(a,b)\operatorname{TV}(R_a,R_b).
$$

We use $v\le1.951\ln(2)d$. To see where the constant comes from,
let $M(a,b,c)=\mathbb E[q_X(a)q_X(b)q_X(c)]$. Then
$$
M(a,b,c)-J(a,b)R_a(c)
=\mathbb E[q_X(a)(q_X(b)-R_a(b))(q_X(c)-R_a(c))].
$$

For fixed $X$ write $q=q_X$. For a given row $a$, abbreviate $r=R_a$.
Use both signs $s_{bc}$ for the comparison $R_b(c)-R_a(c)$,
assigning all ties $+1$ in one sum and $-1$ in the other. Define
$$
L=\sum_{b,c}(q_b-r_b)(q_c-r_c)s_{bc}.
$$
The mean of $L$ over $X$, $a\sim q_X$ and the two tie rules equals $v$.
Indeed, exchange $a,b$ in the second sum. The three-draw terms cancel
and the remaining difference gives $J(a,b)|R_a(c)-R_b(c)|$.
See [Rows.lean](Coupling/Rows.lean),
[Covariance.lean](Coupling/Covariance.lean) and [Signed.lean](Coupling/Signed.lean).

### Loss from the ordering of each column

Put $w_i=(q_i+2r_i)/3$, $u_i=(q_i-r_i)/w_i$, $E_i=w_i u_i^2$,
$T=\sum_i E_i$, and let $D_q$ denote the relative entropy from $q$ to $r$
in nats. Terms with zero weight contribute zero.
[Rational.lean](Coupling/Rational.lean) and [Energy.lean](Coupling/Energy.lean)
give
$$
T+T^2/18\le 2D_q.
$$
For each coordinate the relative entropy contribution with linear
correction, multiplied by two, is at least $E_i+E_i^2/(18v_i)$
for $v_i=(7q_i+8r_i)/15$. After dividing by $r_i>0$ the difference
has nonnegative second derivative as a function of $q_i/r_i$, and both
the value and first derivative vanish at one. Sum the scalar bounds,
using $E_i^2/v_i\ge 2T E_i-T^2v_i$.

Fix a column $c$ and write
$m_c=\sum_b w_b s_{bc}$, $H_c=\sum_b(q_b-r_b)s_{bc}$ and
$Q_c=\sum_b q_b s_{bc}=m_c+2H_c/3$. Completing squares with weights
$w_b$ gives
$$
H_c^2\le T,\qquad
u_c^2m_c^2\le T+u_c^2-2u_cH_c.
$$
For the second inequality use the square of $u_b-u_c(s_{bc}-m_c)$.
The scalar inequality
$49Q_c^2\le250m_c^2+(1951/72)H_c^2$
then yields, after weighting by $E_c$ and summing over $c$,
$$
49\sum_c E_c Q_c^2+500L
\le 500T+(1951/72)T^2
\le (49/4)T+975.5D_q .
$$
See [Alignment.lean](Coupling/Alignment.lean).

For fixed $c$, order the rows by $R_a(c)$ and average over $a\sim q$
and both tie rules. The average of $E_c Q_c^2$ is at least a quarter
of the average of $E_c$. The weight $E_c$ decreases up to $q_c$ and
increases thereafter, so apply a prefix estimate on each side,
reversing the order on the right. For a tie block occupying the
interval $[l,u]$ of cumulative mass, the two signed averages are
$1-2l$ and $1-2u$. The polynomial $P(t)=t(4t-3)^2$ is nonnegative and
$$
P(u)-P(l)\le (u-l)\big[6((1-2l)^2+(1-2u)^2)-3\big].
$$
Induction removing the final tie block gives the estimate with
decreasing nonnegative weights. See [Ordering.lean](Coupling/Ordering.lean)
and [Position.lean](Coupling/Position.lean). Thus after averaging the
$T$ term is covered by the $Q_c^2$ terms. [Signs.lean](Coupling/Signs.lean)
bounds the average of $L$ by $1.951$ times that of $D_q$. The latter
average is $\ln(2)d$ by the conditional information identity in
[Rows.lean](Coupling/Rows.lean).

We also need a directed estimate. In natural units put

$$
D(x,y)=x(\ln x-\ln y)-x+y,\qquad
L(P,Q)=\sum_i D(\min(P_i,Q_i),Q_i).
$$

Then $\sum_{a,b}J(a,b)L(R_a,R_b)\le\ln(2)d$. The key inequality is
for three nonnegative numbers $x,y,z$, with $x,y>0$ whenever $z>0$.
Write $b_z(x)=(x-z)/z$ for $x\le z$ and $b_z(x)=\ln(x/z)$ otherwise
when $z>0$. At $z=0$ omit the term with $b_z$. Then

$$
D(\min(x,y),\max(x,y))+z b_z(x)b_z(y)\le D(z,x)+D(z,y).
$$

[Directed.lean](Coupling/Directed.lean) proves this by taking $x\le y$.
For $x\le z$ the logarithmic mean is at most the arithmetic mean.
For $z<x$ use $e^t\ge1+t+t^2/2$ at $t=\ln(x/z)$.
For a fixed observation $w$ and index $i$ take $z=q_w(i)$ and let
$x,y$ be independent draws of $R_A(i)$ under $A\sim q_w$.
The product term averages to a nonnegative square. The first term is
the sum of the two directed costs, which have equal means. Sum over
$i$ and average over $w$ to get the estimate in
[Shortfall.lean](Coupling/Shortfall.lean).

### A higher acceptance threshold

Allow each transition up to a multiple of the representative row,
using a cap $h\ge1$. Write
$$
L_h(P,Q)=\sum_i D(\min(P_i,hQ_i),Q_i),\qquad
R_h(P,Q)=\sum_i (P_i-hQ_i)_+ .
$$
The choice of $h$ balances relative entropy against rejection probability.
For $k>0$ choose $A_0,B_0\ge0$, $c>0$ satisfying
$$
k\ln h\le4,\quad
A_0(1-c)+B_0\ge4,\quad
B_0-A_0\ln c\le k(h-1).
$$
[Endpoint.lean](Coupling/Endpoint.lean) and
[Threshold.lean](Coupling/Threshold.lean) give
$$
kL_h(P,Q)+4R_h(P,Q)\le
kL(P,Q)+A_0 L(Q,P)+B_0\operatorname{TV}(P,Q).
$$
For a coordinate with masses $x\ge hy$ the left side costs at most
$4x-k(h-1)y$, which is covered by the tangent
$D(y,x)\ge(1-c)x+y\ln c$. For $y\le x\le hy$, the bound at the upper
endpoint extends to the interval. Indeed, for $y>0$ set
$F(x)=kD(x,y)-A_0D(y,x)-B_0(x-y)$. The inequality
$D(x,y)\le\sqrt{x/y}\,D(y,x)$ gives $F(x)\le0$ when
$k\sqrt{x/y}\le A_0$. Otherwise the tangent to $F$ at $x$ lies
below $F$ at both endpoints. This follows by expanding the two
remainders using the same square-root inequality and
$D(x,hy)\le D(hy,x)$. When $x\le y$ the forward term alone suffices.

[Pivot.lean](Coupling/Pivot.lean) and [Group.lean](Coupling/Group.lean)
give an assignment $g$ with
$$
k\eta+4\delta+2\gamma\le(k+A_0)\ln(2)d+(B_0+4)v,\qquad
\begin{aligned}
\eta&=\sum_a w_a L_h(R_a,R_{g(a)}),\\
\delta&=\sum_a w_a R_h(R_a,R_{g(a)}),\\
\gamma&=P(g(A)\ne g(D)).
\end{aligned}
$$
Minimize the left side. For each label $j$ and threshold $t\in(0,1]$,
offer label $j$ simultaneously to all rows with $R_a(j)\ge t$.
The objective cannot decrease. Average over $t$ and sum over $j$.
The first two terms are compared with their means on adjacent rows.
The two directed costs there have equal means by reversibility.
A pair can be newly separated only when the threshold falls between
two probabilities. A separated pair is joined whenever both accept.
Thus the change in $\gamma$ is at most $2v-\gamma$. The proof uses
a finite sum of lengths of threshold intervals.

## Clipping and sampling a label

On a positive edge $(A,D)=(a,d')$, accept with probability
$$
\frac{\min(R_a(d'),hR_{g(a)}(d'))}{R_a(d')}.
$$
On acceptance the label $C$ reveals only $g(a)$. On rejection it
reveals $a$ in a separate alphabet. The probability of rejection is
$\delta$. Compare the accepted mass of $A,D,C$ to the product of
the prior of $A$ restricted to the group and the transition row of
the representative. On rejection use the actual joint mass, already
a product for each label. The sum of the divergences $D$ to this
comparison measure is exactly $\eta$. It bounds
$\ln(2)I(D;A\mid C)$ by logarithmic scoring and nonnegativity of
the divergence of the $(A,C)$ marginal. See
[Comparison.lean](Coupling/Comparison.lean), [Clip.lean](Coupling/Clip.lean)
and [Clipped.lean](Coupling/Clipped.lean).

The two samples used for clipping are also useful for refinement.
Choose $J$ from $A,D$ so that $y=I(C;X\mid J)$ is smaller. Write
$K$ for the other sample and set $x=I(J;X\mid C)$, $l=I(C;X\mid B)$.
Then

$$
0\le y\le d,\qquad x+y\le d+\eta/\ln(2),\qquad l\le d+y.
$$

Indeed, $C$ is generated from $J,K$, so $y\le I(K;X\mid J)=d$ and

$$
I(J;X\mid K,C) = d-I(C;X\mid K) \le d-y.
$$

Adding $K$ to the information about $X$ gives
$x\le I(J;K\mid C)+I(J;X\mid K,C)$. The clipping inequality bounds
the first term. For the final estimate,
$l\le I(J;X\mid B)+I(C;X\mid J,B)\le d+y$ since the separate test
draw $B$ is independent of $(J,C)$ given $X$. See
[Information.lean](Coupling/Information.lean) and [Soft.lean](Coupling/Soft.lean).

Use the upstream shared Gumbel race on the posterior of $C$ given $X$.
[Race.lean](Coupling/Race.lean) and [Closure.lean](Coupling/Closure.lean)
give a finite random map $F$ with $F(X)$ distributed as $C$ conditionally
on $X$. Smoothing and compactness allow zero probabilities in any row.
The same distribution of maps works for every input law, in particular
every law of $X$ given $B$. Hence, with $G=f(X)$ for a fixed map $f$,

$$
e=\mathbb E_f H(G\mid B)\le 2l+\gamma+2\delta.
$$

The mismatch term is bounded by $\gamma+2\delta$ because two independent
labels given the word agree whenever both accept and their representatives
agree. See [Mismatch.lean](Coupling/Mismatch.lean) and
[Racing.lean](Coupling/Racing.lean).

## A code for all deletions

For every deletion with survivor $W$, data processing gives
$H(G\mid W)\le r+H(G\mid B)$. This controls the maximum for each $f$
before averaging. There are two ways to complete the argument.

* [Direct charge](Coupling/Direct.lean). Each $H(X_i\mid G)$ is at
  most $H(X_i\mid C)$ on average. This in turn is at most
  $H(X_i\mid J)+x$ by data processing. Choose one coordinate $j$.
  In the negative term use
  $H(X\mid G)=H(X\mid B)-H(G\mid B)+I(B;X\mid G)$.
  The last information is at least $I(B;X_j\mid G)$, so it reduces
  the cost of coordinate $j$ to $H(X_j\mid B,G)\le H(X_j\mid B)$.
  This gives a hard score at most $r+t+(n-1)x+2e$.
* [Refinement](Coupling/Refinement.lean). Apply
  [conditional rounding](Rounding/Entropy.lean) in the stochastic cells
  of $C$ to obtain a refinement $U=u(C,X)$ with
  $\operatorname{TC}(X\mid C,U)+H(U\mid C)\le4.6(t+y)+6.6x$.
  Expand the left side as
  $2H(U\mid C)+\sum_i H(X_i\mid C,U)-H(X\mid C)$.
  After fixing a map and using $u(G,X)$ the positive terms do not
  increase on average. For the negative term use
  $H(X\mid G)\ge H(X\mid B)-H(G\mid B)$ and
  $H(X\mid C)-H(X\mid B)=x-y$. Adding the recovery cost gives at most
  $r+4.6t+7.6x+3.6y+2e$.

[Price.lean](Coupling/Price.lean) sets $k=a/\ln(2)$ to get
$$
a(x+y)+2(\gamma+2\delta)\le(2a+f(a))d,\qquad
f(a)\ge(A_0+1.951B_0+7.804)\ln(2).
$$
[Rates.lean](Coupling/Rates.lean) verifies the following choices.

| $a$ | $h$ | $A_0$ | $B_0$ | $c$ | $f(a)$ |
|---|---|---|---|---|---|
| $1$ | $16$ | $512/127$ | $0$ | $1/128$ | $8.20375$ |
| $2$ | $4$ | $4.8$ | $0$ | $1/6$ | $8.73643$ |
| $3$ | $2.518$ | $4$ | $1$ | $1/4$ | $9.53424$ |
| $7.6$ | $1.4402$ | $1.298$ | $3.0265$ | $1/4$ | $10.4019$ |
| Other positive $a$ | $1+4/k$ | $0$ | $4$ | $1$ | $10.81865$ |

For the refined estimate use $a=7.6$ and $l\le d+y$. This gives
$r+4.6t+29.6019d$. For the direct estimate use $a=\max(n-1,1)$ and
bound $(4-a)y$ by $\max(4-a,0)d$.
With $P(n)=\min(\max(a+8,2a+4)+f(a),29.6019)$ this yields
$$
T(p)\le t+r+P(n)(t+d).
$$
The survivor inequality at the start and the infimum over latents now give
$T(p)\le(1+nP(n)/m)\tau(p)$ for every positive budget $m\le n$.
For $m=\lfloor n/2\rfloor$ the coefficient is at most $67.605$.
The proof uses $n\le2m+1$ and treats $2\le n\le7$ separately. No step divides by
the stochastic optimum. [Baseline.lean](Baseline.lean) specializes
the same estimate at two, three and four variables.

## Rounding by a product approximation

Here we work with natural logarithms inside one cell. Write
$p=\sum_j w_j q_j$, $P_j=\prod_i q_{ji}$ for the product of the
marginals of $q_j$, and $r_x$ for the posterior on $j$. Set

$$
I_x=D(r_x\Vert w),\quad
s_x=\log p(x)-\sum_j r_x(j)\log P_j(x)+2 I_x,\quad
F(x)=\sum_j w_j\sqrt{P_j(x)}.
$$

The mean of $s_x$ is $b=\operatorname{TC}(X\mid j)+I(X;j)$.
At each observation in the support, compare the posterior with
the distribution proportional to $w_j\sqrt{P_j(x)}$. Nonnegative
divergence gives $s_x\ge\log p(x)-2\log F(x)$.
See [Mixture.lean](Spectrum/Mixture.lean).

### Geometry of the product

The vector $F$ is a convex combination of nonnegative unit products.
Choose a nonnegative unit product $U=\bigotimes_i u_i$ maximizing
$c=\langle F,U\rangle$. Then $\|F\|^2\le c\le1$ and

$$
\|F-cU\|^2\le 2(1-c)^2(2+c)/3.
$$

Here is the reason the error is quadratic in $1-c$. For a single
product $V=\bigotimes_i v_i$ let $s_i=\langle u_i,v_i\rangle$ and
$a=\prod_i s_i$. Project $V$ onto $U$ and onto the directions
obtained by changing just one factor of $U$ orthogonally to that
factor. The squared norm left over is

$$
1-a^2-\sum_i(1-s_i^2)\prod_{j\ne i}s_j^2 \le 2(1-a)^2(2+a)/3.
$$

This is the probability of at least two failures with independent
success probabilities $s_i^2$. [Residual.lean](Spectrum/Residual.lean)
proves the inequality by induction. [Maximum.lean](Spectrum/Maximum.lean)
shows that $F-cU$ is perpendicular to all the directions removed in
the projection. Indeed, optimizing one factor aligns it with the
nonnegative linear functional obtained by holding the others fixed.
Take the inner product with $F-cU$ and average over the products
in $F$. Cauchy–Schwarz with weights $w_j(1-a_j)$ and
$\sum_j w_j(1-a_j)^2\ge(1-c)^2$ give the stated bound. See [Approximation.lean](Spectrum/Approximation.lean).

### Two regions and an auxiliary measure

[Offer.lean](Spectrum/Offer.lean) gives a mass $t\in[0,1]$, a set $C$,
and a nonnegative measure $z$ of mass at most one such that

$$
F^{23}\le z^9(tU)^5 \quad\text{on }C,\qquad
2^5 F^{18}\le z^9(1-t)^5\quad\text{outside }C.
$$

For $3/4\le c<1$ take $t=c$, $L=2/(1-c)$ and
$C=\{F\le LcU\}$. Put $a=cU(x)$, $b=F(x)$ and use the quadratic
$$
z(x)=a^2+\frac{23}{9}a(b-a)+\left(\frac L2-\frac3{16}\right)(b-a)^2.
$$
The middle term sums to zero by orthogonality. The error estimate
gives a mass bound of
$c^2+(L/2-3/16)\,2(1-c)^2(2+c)/3\le 1$.
[Power.lean](Spectrum/Power.lean) and [Cutoff.lean](Spectrum/Cutoff.lean)
prove the power inequalities. For $b/a\le8$, substitute $s=(b/a)^{1/9}$
in the bound for $(b/a)^{23/9}$. The polynomial difference factors as
$(s-1)^2$ times a sum of nonnegative terms on $0\le s\le63/50$.
For $b\ge La$ use $z\ge b^2(3.176+(L-8)/4)\ge b^2 L^{5/9}$.
For $8\le b/a\le L$ apply the last inequality at $b/a$ in place of $L$.

For $c\le3/4$, $\|F\|^2\le\min(c,c^2+2(1-c)^2(2+c)/3)\le0.68$.
Take $t=0$, $C$ empty and $z=1.47 F^2$. At $c=1$ we have $F=U$
and can take $t=1$, $C$ full and $z=U^2$.

### Fitting the partition

Give the region $C$ a single codeword of weight $t$ with product model
$U^2$. On its complement run the shared race with rows $r_x$. For each
fixed map, split the remaining weight $1-t$ in proportion to the output
law conditional on the complement, and use product $P_j$ for output $j$.
The objective $H(d)+\operatorname{TC}(X\mid d)$ for the fitted code
is at most the expected log loss against these models with twice the
log weight subtracted. See [Partition.lean](Spectrum/Partition.lean).

The mean race entropy on the complement is at most twice the
conditional information plus $\ln 2$. Comparing the conditional
posterior mean to the original prior bounds this information by
the conditional mean of $I_x$. Thus the costs on the two regions,
after averaging, are bounded by the respective sums against $p$ of

$$
\begin{aligned}
&\log p(x)-2\log(tU(x)),\\
&s_x+2I_x+2\log 2-2\log(1-t).
\end{aligned}
$$

The two power inequalities bound each expression by
$4.6s_x+2I_x-3.6\log(p(x)/z(x))$. The last term has nonpositive mean
since $z$ has mass at most one. [Prices.lean](Spectrum/Prices.lean)
and [Rounding.lean](Spectrum/Rounding.lean) give

$$
\min_d\bigl[H(d)+\operatorname{TC}(X\mid d)\bigr]
\le 4.6b+2I(X;j)=4.6\operatorname{TC}(X\mid j)+6.6I(X;j).
$$

The coefficients are unchanged in bits. Applying this to the selected
sample $J$ in each cell of the stochastic label gives the refinement
used above.

## Lower bounds in dimensions two through four

The [two](Certificate/Two.lean), [three](Certificate/Three.lean) and
[four](Certificate/Four.lean) variable certificates have 4, 8 and 9
atoms, respectively. Each has two rows of nonnegative integer counts.
Their sum gives the source weights, and the row index is the stochastic
latent. The two smaller problems delete one coordinate. The four-variable
certificate uses **all six** ways to delete two coordinates.

For a set of atoms $S$ and an observable $f$, write

$$
E(S,f)=-\sum_{i\in S}p_i\log_2
  \sum_{j\in S:\ f(j)=f(i)}p_j .
$$

A row of the hard certificate specifies a deletion, its survivor $W$,
and prices $a_i$. For each code cell $S$ require

$$
\sum_{i\in S} a_i+(n-1)E(S,\mathrm{const})
\le \sum_j E(S,X_j)+E(S,W).
$$

Only a **single row** may be used for the whole partition. Mark a
distinguished atom. For every subset containing it, verify that some row
works and that the sum of all the prices on that row covers
$H(X)+H(W)$ plus the claimed hard cost. For every subset missing the
atom, verify the inequality for *every* row. The cell containing the
atom picks the row, which then works for every other cell of the
partition. In dimension four one deletion has two price vectors.
[Prices.lean](Certificate/Prices.lean) proves this selection rule.
Since $\sum_S E(S,f)=H(g,f)$ for the code $g$, summing the inequalities
bounds $\operatorname{TC}(X\mid g)+H(g\mid W)$ from below. See
[Hard.lean](Certificate/Hard.lean).

For the stochastic upper bound, expand the cost for each survivor as

$$
H(X)-H(W)+\sum_b P(B=b)\left[
\operatorname{TC}(X\mid B=b)-H(X\mid B=b)+H(W\mid B=b)\right].
$$

[Source.lean](Certificate/Source.lean) checks the representation of the
survivor on the support and coverage of the deletion sets.
[Latent.lean](Certificate/Latent.lean) and [Soft.lean](Certificate/Soft.lean)
use the displayed identity to certify the upper bound for every deletion.

[Bits.lean](Certificate/Bits.lean) bounds logarithms by repeated squaring
with directed integer rounding. At each step, divide by a power of two and
add back its exponent in the logarithm. The final integer binary logarithm
gives bounds one unit apart. The resulting directed estimates have scale
$2^{24}$ for the tables. [Integer.lean](Certificate/Integer.lean) sums them
with integer weights. All subset and deletion checks are reductions in the
kernel. The strict comparisons yield $C(2)>2.852$, $C(3)>3.911$ and
$C(4)>3.128$.

## A lower bound in every dimension

For $m=\lfloor n/2\rfloor\ge2$ set $s=0.1444$ and $\lambda=0.91$.
Choose two disjoint blocks of $m$ bits each. A fair coin $B$ picks
the active block. With probability $\lambda$ use independent bits on
this block, each zero with probability $t=s^{1/m}$. Otherwise output
the all-zero word. Every bit outside the active block stays zero.
Write $b(x)=1-\lambda+\lambda x$. The origin has mass $q=b(s)=0.221404$
and each arm, the nonzero part of one block, has mass $a=(1-q)/2$.
See [Layout.lean](Arms/Layout.lean) and [View.lean](Arms/View.lean).

### The cost of the extra atom

In natural units define
$$
L(x)=b(x)\ln(b(x)/x)+\lambda(1-x)\ln\lambda,\qquad
c=1-\lambda+\lambda\ln\lambda.
$$
Given either value of the coin, the divergence to the original product
equals $L(s)$, and each active bit contributes marginal divergence $L(t)$.
By differentiation $L(t)\ge-c\ln t+0.00392(-\ln t-1+t)$ for $0<t\le1$.
The derivative bound uses $\ln\lambda\le-0.0943105$ and
$t\ln(b(t)/t)\le b(t)-t$. The logarithmic mean inequality gives
$2(1-t)\le-(1+t)\ln t$. Hence $m(-\ln t-1+t)\ge-(1-t)\ln(s)/2$.
Subtract the marginal divergences using the product projection identity.
In bits this gives
$$
\operatorname{TC}(X\mid B)=\frac{L(s)-mL(t)}{\ln2}
\le 0.019-0.0054(1-t).
$$
See [Marginal.lean](Arms/Marginal.lean) and
[Conditional.lean](Arms/Conditional.lean).

Write $h(x)=-x\log_2 x$ and $M(x,y)=h(x)+h(y)-h(x+y)$.
Given a survivor $W$, the coin is known unless the surviving bits
are all zero. If the survivor has $k_0,k_1$ bits from the two blocks,
write $x=t^{k_0}$, $y=t^{k_1}$, $u=b(x)$ and $v=b(y)$. The all-zero
outcome has joint masses $u/2,v/2$ with the two coin values. Since
$k_0+k_1\ge m$ we have $xy\le s$ and $x+y\le1+s$. These imply
$$
2(u+v)\ln(2)(u+v-0.8716)\le (u-v)^2
\le 2(u+v)\ln(2)(u+v-M(u,v)).
$$
For the first inequality use $2(u+v)\ln2\le\lambda(x+y+0.76)$
when $u+v\ge0.8716$. The second is Pinsker's inequality. Hence
$H(B\mid W)=M(u,v)/2\le0.4358$, whereas $H(B\mid X)=q$.
For $m\ge4$ the stochastic score is at most
$0.233396-0.0054(1-t)$. At $m=2,3$ use Pinsker on each tilted bit,
$L(t)\ge2(b(t)-t)^2$, with $t=0.38$ and $t\le0.525$ respectively.
Since $L(s)\le0.02121$, conditional total correlation is at most
$0.0148$ bits and the stochastic score is at most $0.229196$.
See [Silence.lean](Arms/Silence.lean) and [Latent.lean](Arms/Latent.lean).

### The cell containing the origin

Given any deterministic code $g$, let $x\le y$ be the arm masses
retained in the cell containing the origin, and put $z=a-x$.
Delete the whole block corresponding to $x$. On the zero survivor,
membership in the origin cell alone costs $M(z,q+x)$ by
[Cost.lean](Arms/Cost.lean). For total correlation, split first between
the two blocks, then bisect each block. At each split keep the mutual
information between the indicators that the two pieces contain a nonzero
bit. [Split.lean](Arms/Split.lean) shows that these three conditional
mutual informations add to at most the conditional total correlation.

The first split gives at least the contribution of the origin cell,
with masses $(q,x,y,0)$. [Counts.lean](Arms/Counts.lean) and
[Origin.lean](Arms/Origin.lean) give

$$
M(x,q+y)-M(x,q)\ge D(x)\ge D(a)-1.43z \ge 0.38735-1.43z,
\qquad D(s)=2h(q+s)-h(q+2s)-h(q).
$$

For each block, write $u=t^{\lfloor m/2\rfloor}$ and $v=s/u$.
Within the origin cell the four unnormalized masses for the two
indicators, in order $11,10,01,00$, are $J,A,B',W'$. By
[Flags.lean](Arms/Flags.lean), the zero entry is at least $q+a-z$,
the other entries sum to at least $a-z$, and the two off-diagonal
entries are at most $\lambda(v-s)/2$ and $\lambda(u-s)/2$.
Put $J_0=\lambda(1-u)(1-v)/2$, $G=(1-\lambda/2)J_0$ and
$p=\lambda(1-u)/2$. [Interval.lean](Arms/Interval.lean) gives
$$
JW'-AB'\ge G-0.786z+z^2,\qquad J+A\le p,\qquad 0.38\le u\le0.525.
$$
The bounds on $u$ follow from $v\le u$ and $u^3\le s$.
When $m\ne3$, $5\lfloor m/2\rfloor\ge2m$, so $u^5\le s^2$ gives
$u\le0.462$. This improves the estimates at both ends of the proof.
For each pair $(r,c_r)$ in the table below,
[Cubic.lean](Arms/Cubic.lean) bounds $G-rp(1-p)/2$ below by $c_r$.
After multiplication by $u$ it suffices to check a cubic at both
endpoints and verify that it lies above its chord.

Apply Pinsker to the two conditional rows, then take a tangent to
each quadratic. [Tangent.lean](Arms/Tangent.lean) and
[Interior.lean](Arms/Interior.lean) bound each within-block information
$I$ by
$$
(\ln 2) I\ge 4r(JW'-AB')-2r^2p(1-p)\ge4r(c_r-0.786z+z^2).
$$
Combine both blocks with the cross-block estimate and the following
chords for the concave recognition cost. Use $z^2\ge 2wz-w^2$ with
$w=0,0.0475,0.0825,0.105$ in the first four intervals respectively.
For $x\ge0.18$ we have $z\le0.21$. The resulting score is at least
$0.63265$ bits when $m=3$ and $0.645$ bits otherwise.

| Range of $z$ | $r$ | $c_r$ at $m=3$ | $c_r$ elsewhere | Lower bound on $M(z,q+a-z)$ |
|---|---|---|---|---|
| $[0,0.03]$ | $0.47$ | $0.04557$ | $0.04772$ | $5.75z$ |
| $[0.03,0.065]$ | $0.295$ | $0.06040$ | $0.06444$ | $3.6z+0.0645$ |
| $[0.065,0.1]$ | $0.18$ | $0.07014$ | $0.07507$ | $2.69z+0.12365$ |
| $[0.1,0.12]$ | $0.14$ | $0.07353$ | $0.07877$ | $2.19z+0.17365$ |
| $[0.12,0.21]$ | $0$ | $0$ | $0$ | $1.43z+0.264$ |

### A product comparison on the nonzero words

Write $Z=1$ when the word belongs to the deleted arm and lies outside
the origin cell. This event has mass $z=a-x$. On every non-origin cell
each block indicator determines $Z$ and the other indicator. The cross-block
information therefore pays for $H(Z\mid g)$ in addition to $D(x)$.
On the zero survivor, $Z=1$ means exactly that the word lies outside the
origin cell. The recovery cost therefore pays for $zH(g\mid Z=1)$ in
addition to $M(z,q+x)$. See [Remainder.lean](Arms/Remainder.lean).

Conditioning the within-block total correlation on the extra flag $Z$
can increase it by at most $H(Z\mid g)$, by the entropy chain rule.
Keep only $Z=1$. Write $v_j=P(g=j\mid Z=1)$ and $P_j$ for the conditional
law there given $g=j$. Thus the score is bounded below by
$$
D(x)+M(z,q+x)+z\sum_{j:v_j>0} v_j
  (\operatorname{TC}(P_j)-\log_2 v_j).
$$
See [RestrictedBlock.lean](Arms/RestrictedBlock.lean)
and [Reserve.lean](Arms/Reserve.lean).

To bound the sum take a single cell with probability $v$ and hit
probabilities $p_i$. Start with the product of these marginals.
Discard the zero word and multiply the mass of each other word by
$(7/8)^k$ where $k$ is its number of hits. The new mass is
$$
R(p)=\prod_i(1-p_i/8)-\prod_i(1-p_i).
$$
The log-sum inequality on the nonzero support gives
$(\ln 2)\operatorname{TC}(P_j)\ge -\ln R(p)-\rho\sum_i p_i$
with $\rho=-\ln(7/8)$. By induction, $vR(p)\le R(vp)$.
In fact when a position of hit probability $r$ is added the expression
becomes $(1-r/8)R(p)+(7r/8)\prod_i(1-p_i)$.

Put $E(w)=(8\ln(1-w/8)-\ln(1-w))/7$ and $K=\rho+3\ln(2)/7$.
For $A>B>0$, the logarithm tangent inequality applied to
$8(A-B)/(7A)$ and $8B/A$ gives
$\ln(A-B)\le(8\ln A-\ln B)/7-K$. Applying this to the two products
in $R(vp)$ gives $\ln R(vp)\le\sum_i E(vp_i)-K$.
See [Discount.lean](Arms/Discount.lean) and
[Exclusion.lean](Arms/Exclusion.lean).

Let $h=1-t$ and $b=0.455h$. The unconditional mass of a hit at each
position is $b$, so $vp_i\le b/z$. Also the total hit count weighted
by mass on $Z=1$ is at most $mb-x$, because each retained nonzero word
on this arm has at least one hit. Since $E$ is increasing, the extra
term in the score, beyond $D(x)+M(z,q+x)$, is at least
$$
\frac{zK-mzE(b/z)-\rho(mb-x)}{\ln 2}
$$
when $b<z$. See [RestHits.lean](Arms/RestHits.lean) and
[AllHits.lean](Arms/AllHits.lean).

The function $E$ is convex. The bound is therefore concave in $x$
by the perspective inequality in [Debit.lean](Arms/Debit.lean).
For $m\ge4$, $h\le0.384$. At $x=0$ and $x=0.095$, respectively,
[DebitBounds.lean](Arms/DebitBounds.lean) gives
$$
zE(b/z)+\rho b\le (0.06076+r h)(-\ln t),\qquad
r=0.00875,\ 0.035.
$$
Use $E(w)\le w^2/16+3w^3/(64(1-0.805w))$ for $w\le0.6$
and the first four terms of the series for $-\ln(1-h)$.
Both follow by differentiating in [RationalLoss.lean](Arms/RationalLoss.lean).
Now $-m\ln t=-\ln s\le1.93518$. For $m=3$, use $h\le0.4754$ and
evaluate $E$ directly at upper bounds for $b/z$ at $x=0,0.073$.
[ReservePrice.lean](Arms/ReservePrice.lean) then gives these lower
bounds for the extra term.

| Block size | Range | Extra cost in bits |
|---|---|---|
| $3$ | $x\le0.073$ | $0.0595-0.817x$ |
| $\ge4$ | $x\le0.095$ | $0.0681-0.015h-0.73x$ |

For $m=2$ instead use the two individual hit indicators on $Z=1$.
Their mutual information, weighted by $z$, is paid by the conditional
total correlation and code entropy by [Transfer.lean](Arms/Transfer.lean).
Their unnormalized table has entries $j,r,w,0$ with $j>0$ when
$x\le0.073$. In natural units the information is at least
$2rw/(2j+r+w)$ by [Corner.lean](Arms/Corner.lean). Before removing $x$
the off-diagonal product is $J_0\lambda s/2$. Removal can decrease
it by at most $0.144508x$, while $2j+r+w\le J_0+a$ and $J_0\ge0.16827$.
This gives at least $0.0572-0.75x$ bits by
[OffDiagonal.lean](Arms/OffDiagonal.lean).

[Retention.lean](Arms/Retention.lean) differentiates
$D(x)+M(a-x,q+x)$. The sum starts at no less than $0.57695$ and
its slope is at least $0.8$ up to $0.05$, $0.7$ up to $0.075$,
$0.6$ up to $0.095$ and nonnegative up to $0.18$.
[Recognition.lean](Arms/Recognition.lean) and [Hard.lean](Arms/Hard.lean)
combine the estimates. For $m=2,3$ this gives
$T\ge0.63265>2.76\cdot0.229196$. For $m\ge4$ it gives
$T\ge0.645-0.015h>2.76(0.233396-0.0054h)$.
[Witness.lean](Arms/Witness.lean) gives the strict bound for $n\ge4$.
The stronger certificates above cover $n=2,3$.
