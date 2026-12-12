# 三维锚积何时满足结合律？

[English](README.md) · [英文研究简报](anchor-products.pdf) · [Lean 证明](AnchorProducts/Problems.lean) · [公理检查](Audit.lean)

N. J. Wildberger 在 2026 年 12 月 9 日提交的两篇预印本中，分别提出了[欧氏空间问题 80](https://arxiv.org/pdf/2612.14416v1#page=31) 和[闵可夫斯基空间问题 90](https://arxiv.org/pdf/2612.14430v1#page=34)。两题都已经给出一族满足结合律的参数，并问是否还有其他参数。

**结论是两种几何下都只有 $\delta=-\gamma^2$。** 更一般地，固定下文所述的分子后，即使允许分母使用任意双线性型，结合律也会唯一确定它。

## 一、原题的定义域

设 $F$ 是特征不为 $2$ 的域，向量按列书写。记 $\times_0$ 为通常的坐标叉积，$g(x,y)=x^T G y$，$x\times y=J(x\times_0 y)$。

| 空间 | $G$ | $J$ |
|---|---|---|
| 欧氏空间 | $I$ | $I$ |
| 闵可夫斯基空间 | $\operatorname{diag}(1,-1,-1)$ | $\operatorname{diag}(-1,1,1)$ |

第二行采用原文定义 5 的约定，通常叉积的第一分量变号。给定 $\gamma\ne0$，运算为

$$
x\star y=\frac{x+y+\gamma(x\times y)}{1+\delta g(x,y)}.
$$

依两篇原文第 9 节的向量定义，只要分母非零即可计算一次运算。结合律要求，当 $(x\star y)\star z$ 和 $x\star(y\star z)$ **两边都能算**时，结果相等。两边的定义域可以不同。例如取 $\delta=-1,\gamma=1$，三元组 $(e_1,e_1,-e_1)$ 只有右边有定义。

## 二、一个三元组就能排除其他参数

记 $T=g(x\times y,z)$。标量三重积在循环置换下不变，向量三重积满足

$$
x\times(y\times z)=g(x,z)y-g(x,y)z.
$$

这两式也可由下一节的矩阵恒等式直接得到。分别把内层运算的分母乘进外层分式的分子和分母，得到共同分母

$$
L=1+\delta\big(g(x,y)+g(y,z)+g(x,z)+\gamma T\big).
$$

两个分子相减，一次项与只含一次叉积的项相消。其余项来自内层分母和两种嵌套叉积。用上面的三重积公式化简，得到

$$
(x\star y)\star z-x\star(y\star z)
=\frac{(\delta+\gamma^2)\big(g(x,y)z-g(y,z)x\big)}{L}.
$$

所以 $\delta=-\gamma^2$ 足以保证结合律。反过来，取标准基向量，令

$$
x=e_1,\qquad y=s e_1.
$$

欧氏空间取 $z=e_2$，闵可夫斯基空间取 $z=e_2+e_3$。在 $s=1,-1$ 中选一个使 $1+s\delta\ne0$。这总能做到，因为域的特征不为 $2$。两边的内层分母分别为 $1+s\delta$ 和 $1$，共同分母 $L=1+s\delta$，所有除法都合法。此时两边之差为

$$
\frac{s(\delta+\gamma^2)}{1+s\delta}\,z.
$$

由于 $z\ne0$，结合律迫使 $\delta=-\gamma^2$。这三个输入还都满足 $1+g(u,u)\ne0$。

## 三、允许任意双线性分母

设 $A$ 是任意可逆对称三阶矩阵，令

$$
C(x,y)=A(x\times_0 y),\qquad B(x,y)=x^T\operatorname{adj}(A)y,
\qquad x\star y=\frac{x+y+C(x,y)}{1+D(x,y)}.
$$

这里 $\operatorname{adj}(A)=(\det A)A^{-1}$ 是伴随矩阵。$D$ 是任意双线性型，不预设对称性。以下三个条件等价。

1. 在两边都有定义时，结合律成立。
2. 只考察 $(x,-x,z)$ 这样的三元组，两边都有定义时结果相等。
3. $D=-B$。

取 $A=\gamma J$ 时，两种几何都满足 $\operatorname{adj}(A)=\gamma^2 G$，因此定理包含原题。

**充分性。** 有 $B(C(x,y),z)=\det(A)\det[x,y,z]$。把 $(Mu)\times_0(Mv)$ 与 $Mw$ 作普通点积，由行列式的乘法公式可得

$$
(Mu)\times_0(Mv)=\det(M)M^{-T}(u\times_0 v).
$$

取 $M=A^{-1}$，利用 $A$ 对称和通常的向量三重积公式，得到

$$
C(x,C(y,z))=\det(A)\big((A^{-1}x)\times_0(y\times_0 z)\big)
=B(x,z)y-B(x,y)z.
$$

若 $D=-B$，标量三重积的循环对称性使两边清除内层分母后具有共同分母。分子之差为 $(D+B)(x,y)z-(D+B)(y,z)x=0$，故条件 3 推出条件 1。条件 1 显然推出条件 2。

**必要性第一步，确定一行。** 假设条件 2 成立。固定 $x\ne0$ 且 $d=1-D(x,x)\ne0$，定义三个线性函数

$$
f(z)=D(x,z),\qquad h(z)=D(x,C(x,z)),\qquad E(z)=f(z)+B(x,z).
$$

由于 $x\star(-x)=0$，左边等于 $z$。右边有定义恰好要求 $1-f(z)\ne0$ 且 $d-h(z)\ne0$。将 $(-x)\star z$ 代入，用三重积公式得到

$$
x\star((-x)\star z)=\frac{(1+B(x,x))z-E(z)x}{d-h(z)}.
$$

只要 $z$ 与 $x$ 线性无关且满足这两个条件，比较 $x$ 的系数就得到 $E(z)=0$。

现在令 $z$ 属于 $\ker f$ 或 $\ker h$，仍要求它与 $x$ 线性无关。两个分母条件中有一个自动成立，另一个至多排除 $z,-z$ 中的一项。由线性性，$E(z)=0$。每个核的维数至少为二，均可由其中与 $x$ 线性无关的向量张成。若核含 $x$，可在核中选 $w\notin Fx$，再写成 $x=(x+w)-w$。所以 $E$ 在两个核上都为零。

若 $E\ne0$，核的包含关系说明 $f,h$ 均为 $E$ 的非零倍数。因 $B$ 非退化，$B(x,\cdot)=E-f$ 也是 $f$ 的非零倍数。但 $B(x,C(x,z))=0$，从而 $h=0$，矛盾。故 $D(x,\cdot)=-B(x,\cdot)$。

**必要性第二步，证明这些行足够。** 假设满足 $D(x,x)\ne1$ 的向量都落在二维子空间 $H$ 中。固定 $v\notin H$。对任意 $u\in H$，向量 $v,v+u,v-u$ 的对角值都为 $1$。将后两个值相加，得到 $2D(u,u)=0$。于是 $H$ 中每个向量都适用上一步的结论，零向量也显然满足。因此 $B(u,u)=0$ 在 $H$ 上恒成立。由极化得到 $H\subseteq H^\perp$，但两者的维数分别为二和一，矛盾。故满足条件的向量张成全空间，由双线性性得到 $D=-B$。

## 四、额外限制每一步的结果会怎样？

若要求所有输入、中间值和最终结果都属于 $U=\lbrace u:1+g(u,u)\ne0\rbrace$，问题就变了。这时对于标量参数，只有三元素域会多出 $\delta=1$ 这一种可能。英文简报最后两页给出完整证明。这个例外不适用于原题的向量运算。

记 $Q(u)=g(u,u)$。若 $F$ 无限，取三元组 $(t e_1,-t e_1,t e_2)$。在 $t=0$ 时，每个分母和每个 $1+Q$ 都为 $1$。它们都是 $t$ 的有理函数，只需避开有限个零点和极点，就能选到合法的非零 $t$。第二节公式中的向量因子为 $-t^3 e_2$，故仍须 $\delta=-\gamma^2$。

若 $F$ 有限，先取非零 $x$ 使 $Q(x)=0$。闵可夫斯基情形可取 $e_1+e_2$。欧氏情形下，平方数集合 $S$ 与 $-1-S$ 都含 $(|F|+1)/2$ 个元素，必有交点。因此存在 $a^2+b^2=-1$，可取 $x=(a,b,1)^T$。

固定非零 $t$ 使 $1-\delta t\ne0$，再取 $g(x,y)=t$。把 $y$ 换成 $y+c x$ 能使 $r=Q(y)$ 增加 $2ct$，故可任取 $r$。对 $(x,-x,y)$，左边为 $y$，右边为 $y-(\delta+\gamma^2)t x$。由 $Q(x\times y)=Q(x)Q(y)-g(x,y)^2$，向量 $y$、右侧中间值和右侧最终值的二次型值分别为

$$
r,\qquad \frac{r-2t-\gamma^2t^2}{(1-\delta t)^2},\qquad r-2(\delta+\gamma^2)t^2.
$$

只需避开至多三个 $r$ 使上式各项均不为 $-1$。若域有至少五个元素，仍可找到合法的三元组排除所有其他参数。

**三元素域。** 此时 $\gamma^2=1$。参数 $\delta=-1$ 已由原题证明。$\delta=0$ 时，在上式中取 $t=-1,r=0$，各值均合法而两边不等。剩下 $\delta=1$。

此时 $U$ 中向量的二次型值只能为 $0$ 或 $1$。称值为 $1$ 的向量为单位向量。其正交平面中没有非零的零模向量。事实上，取以该单位向量开头、其余两向量在正交平面中的一组基。因 $\det G=1$，平面上二次型的行列式是非零平方数。将这个二元型对角化，若有非零向量取零值，则 $-1$ 必为平方数，与三元素域矛盾。

对合法的一对输入记 $a=g(x,y)$，则 $a=0$ 或 $1$，且 $(1+a)^2=1$。因此

$$
Q(x\star y)=Q(x)+Q(y)+2a+Q(x)Q(y)-a^2.
$$

若 $a=1$，两输入的二次型值必须相同，否则输出值为 $-1$。此时输出必为单位向量。若两个输入还都是单位向量，则 $x-y$ 与 $x$ 正交且取零值，故 $x=y$。这也说明单位向量与非零的零模向量无法构成合法的一对，它们既不能正交，在 $a=1$ 时也不能配对。

零向量是单位元，只需考虑三个非零输入。令 $b=g(y,z)$。

- 若 $a=b=0$，第二节的差为零。
- 若 $a=b=1$，三个向量的二次型值相同。都是单位向量时三者相等，差为零。都取零值时，单位向量 $x\star y$ 无法与 $z$ 配对。
- 若 $a=1,b=0$ 且 $x,y$ 为单位向量，则 $x=y$，与 $y$ 正交的 $z$ 也必为单位向量。于是 $Q(y\star z)=0$，而 $g(x,y\star z)=1$，右侧无定义。若 $x,y$ 都取零值，$z$ 也必须取零值，因而无法与 $x\star y$ 配对。
- 若 $a=0,b=1$，将三个输入反序并以 $-\gamma$ 代替 $\gamma$，即归入上一种情形。

这证明额外限制下 $\delta=1$ 在三元素域确实成立。

## 五、复核 Lean 形式化证明

项目使用 Lean 4.19.0，Mathlib 的提交版本已锁定在 [lake-manifest.json](lake-manifest.json)。在已安装 Lean 与 Lake 的环境中，从仓库根目录运行以下命令。第一条命令用于获取依赖的预编译缓存，已有缓存时可以跳过。

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

| 结论 | Lean 定理（命名空间 `AnchorProducts`） |
|---|---|
| 欧氏空间问题 80 和闵可夫斯基空间问题 90 | [problem80 与 problem90](AnchorProducts/Problems.lean) |
| 两种括号顺序的差值公式 | [star_difference](AnchorProducts/Scalar.lean) |
| 一般可逆对称分子矩阵、任意双线性分母与逆元配对检验 | [matrix_classification](AnchorProducts/Classification.lean) |
| 仅要求三个输入满足旋转条件 | [input_classification](AnchorProducts/Problems.lean) |
| 所有输入及结果均须满足旋转条件，含三元素域例外 | [chart_classification](AnchorProducts.lean) |

[基本定义](AnchorProducts/Basic.lean)中的 `Defined` 明确要求四个分母都非零。[坐标定义](AnchorProducts/Geometry.lean)中的 `false` 表示欧氏空间，`true` 表示闵可夫斯基空间。原题的两个标量定理还覆盖了 $\gamma=0$ 的情形。额外限制下的分类保留 $\gamma\ne0$ 的前提。

构建时将警告视为错误。[公理检查程序](Audit.lean)会打印主要定理的类型和公理依赖，并遍历整个证明库中的逻辑声明，包括私有引理。若传递依赖超出 `propext`、`Classical.choice`、`Quot.sound`，检查失败。

## 六、独立复核有限域计算

运行环境为 Python 3.10 或以上，无第三方依赖。

~~~sh
python verify.py
python verify.py --all
python check_domain.py
~~~

默认检查两种几何和两个非零 $\gamma$。第二条命令覆盖第一条，在三元素域上遍历全部 468 个可逆对称矩阵 $A$，每个矩阵检查 $3^9=19,683$ 个分母。程序按 $x^T D$ 对分母分组，直接计算 $(x,-x,z)$ 的两种结果，筛完才与预测公式比较。对每个 $A$ 都只剩下一个分母。再对保留的运算逐一检查全部三元组，3,129,516 个两边均有定义的情形中没有差异。第三条命令单独核对第四节的变体。

两篇原文可分别查看 [arXiv:2612.14416v1](https://arxiv.org/abs/2612.14416v1) 与 [arXiv:2612.14430v1](https://arxiv.org/abs/2612.14430v1)。研究简报于 2026 年 12 月 12 日借助 OpenAI Codex 完成，尚未经同行评审，不主张全球首创。
