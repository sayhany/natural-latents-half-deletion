> **Note carried over from the previous repository (challenge A2, ONE deleted coordinate).**
> This file is `Solution/Proof.md` at commit `68979f6` of `sayhany/d1-prover-estimator-debate`,
> copied unchanged below this box. Everything in it is about the one-deletion score
> (`deletionMaxT (m := 1)`), not about the half-deletion score of this repository. The modules it
> describes were copied into `Solution/` as a library; the theorems that proved A2's claims
> (`Solution.lean` there: `linear_lower`, `linear_upper`, `growth`, `resolution`, …) were not.
> The links to `../Solution.lean` below point at that old file and are stale here.

# Linear growth of the one-deletion constant

For every $n\ge 2$, the bounds in [Solution.lean](../Solution.lean) give

$$
\frac{n}{100}< C(n)\le 350{,}000\,n.
$$

Here $C(n)$ denotes the best factor in $T(p)\le C(n)\tau(p)$, uniformly over all finite alphabets. The formal statements use `UpperAt` and `LowerAt`, so they also cover the case $\tau(p)=0$ without a division. The coefficients leave room for improvement. The exponent is exact.

| Theorem in the `Solution` namespace | Conclusion |
| --- | --- |
| `linear_lower` | Binary laws suffice for the strict lower bound. |
| `linear_upper` | The upper bound holds for all the laws in the challenge. |
| `exponent_le_one` | Any strictly positive coefficient in `GrowsAt` requires exponent at most one. |
| `growth_iff` | For $0<c\le 1/100$, `GrowsAt c e` holds exactly when $e\le1$. |
| `growth` and `resolution` | The advertised growth claim and `Unbounded`. |
| `upper_3` | A separate estimate gives $C(3)\le 1165$. |

The challenge format has a field for a general lower growth rate and fields for fixed-size upper bounds. The proof of `growth` uses `growth_iff`, which includes the general upper bound in the dependency chain of a checked claim.

## Lower bound by a two-sample test

Choose a fair sign $A$. Given $A$, the $n$ spins are independent with probabilities proportional to $\exp(A s x_i)$ for $x_i\in\{-1,1\}$ and $s=1/(2\sqrt n)$. The marginal law has density

$$
p(x) = b\cosh\left(s\sum_i x_i\right),\qquad b=(2\cosh s)^{-n}.
$$

Using $A$ itself as the stochastic latent gives $\tau(p)\le (73/100)s^2=73/(400n)$ bits. See [Signal](Signal.lean) and [Scores](Scores.lean).

Take any deterministic code and write $T_g$ for its hard score. In a positive-mass cell let $R$ be the conditional law and $Q=\prod_i R_i$. The mean of $D(R\Vert Q)$ over cells is at most $T_g$. Also the mean of $\sum_i(1-H(R_i))$ is at most $n(s^2+T_g)$. Indeed the missing spin has entropy at least $1-s^2$ given the others, and a cheap code has little entropy given the same observations. See [Hard](Hard.lean).

Split the coordinates into two blocks $S,S^c$ of sizes differing by at most one. For a pair of words $(x,y)$, write $\Delta_S=\sum_{i\in S}(x_i-y_i)$ and exchange their $S$ coordinates to obtain $(x',y')$. The pair density under $Q$ is invariant. For the original law,

$$
p(x)p(y)-p(x')p(y')=b^2\sinh(s\Delta_S)\sinh(s\Delta_{S^c}).
$$

Inside a hard cell, each word has density either zero or a common multiple of its original density. If both pairs remain in the cell, then their odds are unchanged. If exactly one survives, the magnitude of the relative difference becomes one. This is the step that uses determinism.

Let $d$ be the difference of the two original pair densities divided by their sum. A two-point divergence inequality on each exchange orbit gives

$$
\frac{39}{50}\,\mathbb E_{Q\otimes Q}d^2\le 4\log(2) D_{\rm bits}(R\Vert Q).
$$

To bound this expectation from below, put $a=s\Delta_S$, $c=s\Delta_{S^c}$ and $u=s\sum_i(x_i+y_i)/2$. The determinant and its companion sum give

$$
d=\frac{\sinh a\,\sinh c}{\cosh(2u)+\cosh a\cosh c},\qquad
d^2\ge\frac{a^2c^2}{4}\exp\left(-\frac{a^2+c^2}{4}-2u^2\right).
$$

Use a tangent to the exponential and evaluate the resulting polynomial under independent coordinates. The second and fourth moments of the jumps follow by exchanging one coordinate at a time to cancel odd powers. In the mixed midpoint term each surviving summand selects two differing coordinates, one per block. Neither contributes to the midpoint. A one-sided exponential test bounds the remaining midpoint moment in terms of the corresponding spin sum under $R$, the entropy deficit and the total correlation. Averaging over cells now uses a second moment of the original mixture.

This gives $T_g\ge183/100{,}000$ for $n\ge100$, and $T_g\ge1/3000$ for $2\le n<100$. The smaller sizes only need strict positivity because $\tau\le T$. The algebra starts in [Rectangle](Rectangle.lean) and [Cell](Cell.lean), with the odds estimate in [Odds](Moments/Odds.lean) and [Hyperbolic](Moments/Hyperbolic.lean). The moment estimates culminate in [Cells](Moments/Cells.lean) and [Estimate](Moments/Estimate.lean).

## Upper bound by a coarse code and refinement

For a latent $A$ write $t=\operatorname{TC}(X\mid A)$ and $r=\max_i I(A;X_i\mid X_{-i})$. Draw $B$ independently from the posterior of $A$ given $X$. Then

$$
I(B;X\mid A)\le(n-1)t+nr.
$$

[Replica](Replica.lean) expands the left side by dual total correlation. The dual total correlation given $A$ is at most $(n-1)t$, and the one given $(A,B)$ is nonnegative. For each remaining coordinate the entropy drop is at most $r$ by conditional independence of $A,B$ given $X$.

The pinned one-sided coding theorem now gives a deterministic coarse code $G(X)$ with

$$
\ell+e\le194n(t+r),\qquad \ell=I(A;X\mid G),\quad e=H(G\mid A).
$$

By [Quadratic](Quadratic.lean), every deletion has recovery entropy at most $r+e$. A direct bound on the conditional total correlation adds $(n-1)\ell+e$ to $t$, giving the useful small-size factor $1+194n\max(2,n-1)$.

To avoid charging $\ell$ once per coordinate, refine $G$ separately within each cell. The rounding theorem below gives a deterministic refinement $D$ satisfying

$$
\operatorname{TC}(X\mid G,D)+H(D\mid G)
\le 1800\,(t+\ell+e).
$$

Indeed the average information budget within cells is $\ell+\operatorname{TC}(X\mid A,G)$, and conditioning on $G$ raises the latter total correlation by at most $e$. Recovering the pair $(D,G)$ costs at most $H(D\mid G)+r+e$. [Linear](Linear.lean) combines the bounds and takes the infimum over the original latent.

## The rounding theorem

For an arbitrary mixture $p=\sum_a \lambda_a q_a$ on words, set $S_a=\prod_i q_{ai}$ and

$$
b=\sum_a\lambda_a\big[D(q_a\Vert p)+D(q_a\Vert S_a)\big]
= I(A;X)+\operatorname{TC}(X\mid A).
$$

The rounding argument uses natural logarithms. [Entropy](Rounding/Entropy.lean) converts back to bits, with the same factor on both sides. We show that some deterministic code $d$ has

$$
H(d)+\operatorname{TC}(X\mid d)\le 1800\,b.
$$

### A comparison for an optimal partition

Minimize the left side over partitions. With cell masses $w_j$ and fitted products $R_j$ of conditional marginals, the objective in nats is $\sum_x p(x)(\log p(x)-L(x))$, where $L(x)=2\log w_{d(x)}+\log R_{d(x)}(x)$. Gibbs' inequality justifies fitting those weights and products.

For any product $R$, a submeasure $s\le w p$ supported on $R$, mass $m=\sum s$, and $0<a<1$, optimality gives

$$
\sum_x s(x)(\log R(x)-L(x))
\le -2m\log a-2(w-m)\log(1-a).
$$

Allocate mass $a$ to a new cell, scale the old masses by $1-a$, and switch every supported observation for which this improves the log likelihood. This deterministic switch does at least as well as switching fractions $s(x)/(wp(x))$. See [Coding](Rounding/Coding.lean) and [Switch](Rounding/Switch.lean).

### Controlling the cost on rare observations

Fix a component $q$ and let $R=\prod_i q_i$. Offer the extra cell at odds $t>0$ against the fitted cells, so $a=t/(1+t)$. Write $z=(\log R-L+2\log t)/4$ on the support of $R$, zero elsewhere. Switching precisely when $z>0$ gives

$$
\mathbb E_p z_+\le \tfrac12\log(1+t).
$$

Write $F(t)=\mathbb E_p(e^z-1)_+$. A chord bound for the exponential between $0$ and $\log 2$ gives

$$
(e^z-1)_+\le \tfrac32 z_+ + 2(e^{z-\log 2}-1)_+.
$$

Thus $F(t)\le \tfrac34 t+2F(t/4)$. The support is finite so $F$ vanishes at sufficiently small scales, giving $F(t)\le 3t/2$. Using the divergence inequality to change measure to $q$ and then averaging gives two bounds.

* On the entire law the regret is at most $4+3b$.
* On any removed part of the joint law of probability $m$, the contribution is at most $3m(-\log t)+4b+7t$.

See [Layers](Rounding/Layers.lean) and [Regret](Rounding/Regret.lean).

### Removing the additive error for small budgets

For a positive upper bound $b_0\ge b$ with $384b_0\le1$, choose $K^3 b_0=4/3$, so $K\ge8$. Discard pairs $(a,x)$ where $q_a(x)>Kp(x)$. Further restrict rows and columns to a rectangle maximizing four times its retained joint mass minus the two original marginal masses. Removing a single row or column shows each surviving one retains at least a quarter of its mass. Comparison with the full rectangle shows the total discarded mass at most doubles.

Since each initially discarded pair costs at least $\log K-1$ per unit mass in the nonnegative integrand of divergence, the final discarded mass satisfies $m\le2b_0$ and $-m\log b_0\le12b_0$. Denote the normalized retained law by $r$ and its components by $q$. Each satisfies $q\le4Kp$ and $q\le16Kr$. The mean of $D(q\Vert p)+\operatorname{TC}(q)$ under the retained weights is at most $8.1b_0$. This uses the conditioning inequality

$$
q(E) D(q(\cdot\mid E)\Vert S)\le \tfrac85\big[D(q\Vert S)+q(E^c)\big]
$$

first against the original mixture and then against each original component's product. See [Condition](Rounding/Condition.lean), [Trim](Rounding/Trim.lean), [Prune](Rounding/Prune.lean) and [BoundTrim](Rounding/BoundTrim.lean).

The estimate below gives $\operatorname{TC}(r)\le1700b_0$. Apply the partition comparison once to the retained submeasure with product $\prod_i r_i$ and $a=1-b_0$. Combine it with the rare observation estimate at $t=b_0$. The regret is at most $1800b_0$. For $384b_0\ge1$ the entire-law estimate suffices. Allowing all positive $b_0\ge b$ includes the zero-budget case.

### Bounding total correlation of the retained law

Choose an original component of at most average cost and use its product $R=\prod_i u_i$ as a reference. Squared Hellinger distance is $h^2(p,R)=\sum_x(\sqrt{p(x)}-\sqrt{R(x)})^2$. The inequality $h^2(p,R)\le D(q\Vert p)+D(q\Vert R)$ applied to the chosen component gives $h^2(p,R)\le b_0$.

On the common region $C=\{p\le4R\}$, conditioning a retained component $q$ gives a law with controlled divergence to $R$ and to $S=\prod_i q_i$. Each component gives $C$ probability at least $2/3$. Project both divergences onto marginals and use the same Hellinger inequality. Averaging gives

$$
\mathbb E_q\sum_i h^2(q_i,u_i)\le48 b_0,\qquad
\mathbb E_q L_0\le192 b_0,\qquad L_0=2\sum_i h^2(q_i,r_i),
$$

where the outer expectations use the retained component weights. See [Core](Rounding/Core.lean) and [Average](Rounding/Average.lean).

For each marginal likelihood ratio above sixteen, let $g_i=\log(q_i/(16r_i))$ and set $g_i=0$ elsewhere. The sum of marginal divergences to $r$ is at most $\tfrac52L_0+\mathbb E_{x\sim q}\sum_i g_i(x_i)$. On $C$, comparison to the common reference gives a correction linear in $q$. The correction averages exactly and is controlled using the restricted mixture.

On $C^c$, let $N$ count exceptional coordinates and $\kappa=\sqrt K$. Each $g_i\le2\log\kappa$. The sum of the $g_i$ is bounded by

$$
\log\left(1+\sum_i(e^{g_i}-1)\right)
+2\log\left(1+\frac{\kappa^N-1}{\kappa\exp(\kappa L_0)}\right)+2\kappa L_0.
$$

The first term covers any one exceptional coordinate. Its exponential has expectation at most $1+L_0/16$ under $r$. The second logarithm covers the others, with exponential moment at most $1+L_0$ under $S$ by independence. The last term integrated on $C^c$ costs at most $2L_0$ because $\kappa q(C^c)\le1$. Changing measure to $q$ and combining the bounds gives the estimate for $\operatorname{TC}(r)$ via the mixture identity in [Product](Rounding/Product.lean). See [Outliers](Rounding/Outliers.lean), [Tail](Rounding/Tail.lean) and [Bounded](Rounding/Bounded.lean).
