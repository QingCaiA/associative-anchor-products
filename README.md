# Associativity of three-dimensional anchor products

[中文证明](proof-zh.md) · [Research note (PDF)](anchor-products.pdf) · [Lean proofs](AnchorProducts/Problems.lean) · [Axiom audit](Audit.lean) · [Finite checks](verify.py)

**Answer to Wildberger’s Problems 80 and 90.** In both geometries the necessary and sufficient condition is

$$
\boxed{\delta=-\gamma^2.}
$$

The [Euclidean](https://arxiv.org/pdf/2612.14416v1#page=31) and [Minkowski](https://arxiv.org/pdf/2612.14430v1#page=34) questions ask whether other parameter pairs work. A single family of test triples rules them all out, even over the field of three elements. The proof below also classifies every bilinear denominator for a larger family of numerators.

## Machine-checked proofs

The proofs use **Lean 4.19.0** and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). They cover finite and infinite fields with $2\ne0$. Each declaration below is in the namespace `AnchorProducts`.

| Statement | Lean declaration |
|---|---|
| Problem 80, Euclidean | [problem80](AnchorProducts/Problems.lean) |
| Problem 90, Minkowski | [problem90](AnchorProducts/Problems.lean) |
| Explicit difference of the two bracketings | [star_difference](AnchorProducts/Scalar.lean) |
| Invertible symmetric numerator matrix, arbitrary bilinear denominator, inverse-pair test | [matrix_classification](AnchorProducts/Classification.lean) |
| Only the three inputs must be in the chart | [input_classification](AnchorProducts/Problems.lean) |
| Every value must be in the chart, including the order-three exception | [chart_classification](AnchorProducts.lean) |

To check the translation, start with [the comparison domain](AnchorProducts/Basic.lean) and [the coordinate formulas](AnchorProducts/Geometry.lean). Lean defines the inverse of zero to be zero, so the predicate `Defined` explicitly guards all four divisions. The two main theorems also cover $\gamma=0$. The strict-chart classification retains the original assumption $\gamma\ne0$.

### Rebuild and audit

From the repository root with Lean and Lake installed, use the pinned toolchain and dependency manifest. The first command fetches precompiled dependencies and can be omitted if they are available locally.

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The library treats warnings as errors. [Audit.lean](Audit.lean) prints the main statements and their axiom dependencies. It also traverses the dependencies of every logical declaration in the project modules, including private lemmas, and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The Python checks below are independent of the Lean proofs.

## 1. The question and its domain

Let $F$ be any field of characteristic different from two. Write $V=F^3$ using column vectors and let $\times_0$ be the ordinary coordinate cross product. With $g(x,y)=x^T G y$ and $x\times y=J(x\times_0 y)$ the two conventions are

| Geometry | $G$ | $J$ |
|---|---|---|
| Euclidean | $I$ | $I$ |
| Minkowski | $\operatorname{diag}(1,-1,-1)$ | $\operatorname{diag}(-1,1,1)$ |

In the Minkowski convention the **first** coordinate of the ordinary cross product changes sign. For $\gamma\ne0$ consider

$$
x\star y=\frac{x+y+\gamma(x\times y)}{1+\delta g(x,y)}.
$$

A product exists exactly when its denominator is nonzero, as in the vector definitions in §9 of the two papers. We require equality whenever **both** bracketings exist, so all four divisions in the two expressions are legal. We do not require identical domains of the two bracketings. For instance, at $\delta=-1,\gamma=1$, the triple $(e_1,e_1,-e_1)$ has only its right bracketing defined.

## 2. A short proof for the stated problems

Set $T=g(x\times y,z)$. The scalar triple product is cyclic, and

$$
x\times(y\times z)=g(x,z)y-g(x,y)z.
$$

Both identities follow from the matrix calculation in §3. After clearing each inner denominator, both outer fractions have denominator

$$
L=1+\delta\big(g(x,y)+g(y,z)+g(x,z)+\gamma T\big).
$$

The linear and single-cross terms cancel on subtraction. The remaining numerator is $\delta(g(x,y)z-g(y,z)x)$ plus $\gamma^2$ times the difference of the two nested cross products. Thus

$$
(x\star y)\star z-x\star(y\star z)
=\frac{(\delta+\gamma^2)\big(g(x,y)z-g(y,z)x\big)}{L}.
$$

This proves sufficiency. For necessity take $x=e_1$, $y=s e_1$ and use $z=e_2$ in the Euclidean case or $z=e_2+e_3$ in the Minkowski case. Choose $s\in\lbrace 1,-1\rbrace$ so that $1+s\delta\ne0$. The inner denominators are $1+s\delta$ and $1$, and $L=1+s\delta$. Hence both sides exist. The difference is $s(\delta+\gamma^2)z/(1+s\delta)$, which can vanish only for the displayed answer. As in the geometric setting of [Theorem 54](https://arxiv.org/pdf/2612.14416v1) and [Theorem 70](https://arxiv.org/pdf/2612.14430v1), these three inputs also satisfy $1+g(u,u)\ne0$ in both geometries.

## 3. A stronger classification

Let $A$ be any invertible symmetric $3\times3$ matrix. Put $C(x,y)=A(x\times_0 y)$ and $B(x,y)=x^T\operatorname{adj}(A)y$, where the adjugate equals $(\det A)A^{-1}$. Allow an arbitrary bilinear form $D$, including nonsymmetric forms.

**Theorem.** The following conditions are equivalent on the denominator domain.

1. The product $(x+y+C(x,y))/(1+D(x,y))$ is associative wherever both bracketings exist.
2. The two bracketings agree on every triple $(x,-x,z)$ where both exist.
3. $D=-B$.

In particular, $A=\gamma J$ gives $\operatorname{adj}(A)=\gamma^2 G$ for each row of the table.

**Identities.** We have $B(C(x,y),z)=\det(A)\det[x,y,z]$. The coordinate identity $(Mu)\times_0(Mv)=\det(M)M^{-T}(u\times_0 v)$ follows by pairing with $Mw$ and using the determinant. Apply it with $M=A^{-1}$ and use symmetry to get

$$
C(x,C(y,z))=\det(A)\big((A^{-1}x)\times_0(y\times_0 z)\big)
=B(x,z)y-B(x,y)z.
$$

For $D=-B$, the two cleared denominators agree by cyclicity. The same subtraction as in §2 gives $(D+B)(x,y)z-(D+B)(y,z)x=0$ for the numerator difference. This proves 3 implies 1, and 1 implies 2 immediately.

**Recovering a row of the denominator.** Assume 2. Fix $x\ne0$ with $d=1-D(x,x)\ne0$, and let

$$
f(z)=D(x,z),\qquad h(z)=D(x,C(x,z)),\qquad E(z)=f(z)+B(x,z).
$$

For $(x,-x,z)$ the left bracketing is $z$. The right bracketing exists precisely when $1-f(z)\ne0$ and $d-h(z)\ne0$. Substituting the inner result $(-x)\star z$ into the outer operation gives

$$
x\star((-x)\star z)=\frac{(1+B(x,x))z-E(z)x}{d-h(z)}.
$$

Consequently $E(z)=0$ for every admissible $z$ independent of $x$. If such an independent direction lies in $\ker f$ or $\ker h$, one of $z,-z$ is admissible. One condition is automatic and the other excludes at most one sign. Each kernel has dimension at least two and is spanned by vectors outside $Fx$. Indeed, if it contains $x$, subtract $w$ from $x+w$ for any $w$ in the kernel outside $Fx$. Hence $E$ vanishes on both kernels.

If $E\ne0$, both $f$ and $h$ must be nonzero multiples of $E$ by kernel inclusion. So $B(x,\cdot)=E-f$ is a nonzero multiple of $f$ by nondegeneracy. But $B(x,C(x,z))=0$, forcing $h=0$, a contradiction. This gives $D(x,\cdot)=-B(x,\cdot)$.

**Why these rows suffice.** Suppose the vectors with $D(x,x)\ne1$ all lie in a plane $H$. Fix $v$ outside it. For any $u\in H$, the vectors $v,v+u,v-u$ all have diagonal value $1$ under $D$. Adding the last two evaluations gives $2D(u,u)=0$. Every $u\in H$ now satisfies the row condition (zero is automatic), so $B(u,u)=0$ on $H$. Polarization gives $H\subseteq H^\perp$, impossible since the dimensions are two and one. The tested vectors therefore span $V$, proving 3 by bilinearity.

## 4. A different domain

The last pages of the [note](anchor-products.pdf) treat the separate variant requiring $1+g(u,u)\ne0$ for **every input, intermediate value and result**. This can change the answer. Over $\mathbb F_3$ the scalar family then admits $\delta=1$ as well as $\delta=-\gamma^2$. The additional case disappears on the original vector domain. The note proves this distinction without relying on enumeration.

## Reproduce the finite checks

Use Python 3.10 or later. The scripts need only the standard library.

~~~sh
python verify.py
python verify.py --all
python check_domain.py
~~~

| Run over $\mathbb F_3$ | Numerator matrices | Denominator forms per matrix | Survivors |
|---|---:|---:|---:|
| Original two geometries, both nonzero scalars | 4 | 19,683 | 4 |
| All invertible symmetric matrices | 468 | 19,683 | 468 |

The second run includes the first. For each $A$, the program groups all $3^9$ matrices of $D$ by the row $x^T D$ to evaluate the cancellation tests. It compares the sole survivor with $-\operatorname{adj}(A)$ **after** filtering. It then checks both bracketings on all $27^3$ triples per survivor. Of 9,211,644 triples visited in this final pass, 3,129,516 have both sides defined and none disagree. The third command checks only the extra domain in §4.

## Sources and status

- N. J. Wildberger, [*Rational Rotations of three dimensional Euclidean space*](https://arxiv.org/abs/2612.14416v1), Definition 46, §13.4, Problem 80.
- N. J. Wildberger, [*Rational rotations of three dimensional Minkowski space: rotations, boosts and spinors*](https://arxiv.org/abs/2612.14430v1), Definition 5, Theorem 6, Definition 59, §13.3, Problem 90.

Both preprints were submitted on 9 December 2026. Their questions already identify the sufficient parameter family. The argument here supplies necessity and a bilinear extension. This AI-assisted research note was prepared with OpenAI Codex on 12 December 2026. It has not been peer reviewed. No claim of priority or endorsement by the original author is made.
