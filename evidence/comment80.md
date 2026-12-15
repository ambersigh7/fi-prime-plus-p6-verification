## 补充证明 · 可以指定区间并取得多组近等分表示

在 [a12943ee](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/tree/a12943ee69820f720a0f977bab0fc35298652552) 的基础上，我用 Codex 完成了一份独立的 Lean 4 补充证明。感谢上游作者提供完整的分布估计和筛法形式化。

**[七个 Lean 模块、复现脚本及来源说明（固定版本）](https://gist.github.com/ambersigh7/3ac3b21b04d39278e0f99500858df010/2efdde85783ac0415fab4880800afe05a7929f95)**

### 近等分特例

[Balanced80.lean](https://gist.github.com/ambersigh7/3ac3b21b04d39278e0f99500858df010/2efdde85783ac0415fab4880800afe05a7929f95#file-balanced80-lean) 的 `Rough80.balanced` 证明，对任意固定非负整数 $k$，每个充分大的偶数 $X$ 至少有 $X^{1/27}$ 组表示

$$
X=p+r,\quad p=\ell^2+m^2,\quad 0<r-p\le X/(\log X)^k.
$$

$p,\ell$ 均为素数，$m$ 为自然数。$r$ 无平方因子且至多有六个素因子，每个素因子 $q$ 都满足 **$q^{80}\ge X^3$**。每组的 $\ell p r$ 无平方因子，各组的这些乘积两两互素，且各组的 $m$ 互不相同。

### 指定区间

[Intervals80.lean](https://gist.github.com/ambersigh7/3ac3b21b04d39278e0f99500858df010/2efdde85783ac0415fab4880800afe05a7929f95#file-intervals80-lean) 的 `Rough80.in_intervals` 给出更一般的形式。固定 $k\in\mathbb N$、$3/4\le a<1$ 和 $0<b<3/80$。对每个充分大的偶数 $X$，任选满足 $(H-L)(\log X)^k\ge X$ 的整数端点 $0\le L\le H\le X$，再指定至多 $X^b$ 个自然数组成的集合 $B$。仍可选出至少 $X^b$ 组满足上述素因子和互素条件的表示，且

- $L<p\le H$，$p,r>X^a$，$\ell,m>X^{a-1/2}$。
- $p,\ell,m$ 以及 $r$ 的全部素因子都避开 $B$。

阈值可同时用于所有这些区间和集合。取 $X/2$ 左侧的短区间就得到近等分特例。

### 证明和复查

筛下限取 $X^{3/80}$，早晚段分界取 $X^{0.08}$，权重为 $1-t/0.272$，其中 $t=\log q/\log X$。在新筛尺度下，扣除非平方自由项和七因子以上的惩罚，得到

$$
0.905-0.00005-\frac{1.195+1.8055}{3.3234}
=\frac{701083}{332340000}>0.0015.
$$

区间版先在两个端点的原始计数上取差，再对圆环做上界筛。若 $q\mid r$，则 $r/q\le X^{77/80}$，所以排除 $O(X^b)$ 个素因子带来的损失为 $O(X^{b+77/80})$。这也是选择 $b<3/80$ 的原因。

使用 Lean 4.36.0 重新执行了上游 `lake build` 和 `lake env lean Audit.lean`。七个新增模块均以 `-DautoImplicit=false -DwarningAsError=true` 编译通过并逐个通过 `leanchecker`。十条定理的 `#print axioms` 只列出 `propext`、`Classical.choice` 和 `Quot.sound`。从 GitHub 克隆的 12 个文件与本地逐字节一致。复现命令见链接中的 README。

从上述 GitHub 固定版本重新克隆后，运行 `python -B verify80.py proof --out github80checked --fresh`。七个模块重新编译通过，顶层 `lake env leanchecker --fresh --verbose Balanced80` 完整重放导入闭包耗时 3466.9 秒，返回码 0。

这些结果没有给出具体数值阈值。余项仍允许为合数，未证明 $P_5$ 或二元哥德巴赫猜想。这里仅与固定提交中的定理比较，不主张全球首证或参数最优。
