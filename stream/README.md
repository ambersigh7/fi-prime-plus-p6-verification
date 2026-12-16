# 跨偶数的无限互素表示族

固定一个偶数时，可以在同一窗口内挑出许多互不冲突的表示。现在允许目标偶数随下标改变，要求不同目标之间也没有冲突。[Stream239.lean](Stream239.lean) 同时证明了可行条件和密度限制。两者的指数尚未吻合。

## 可行条件

固定非负整数 $k$、$3/4\le a<1$ 和 $0\le b<9/239$。取一列充分大的偶数 $X_i$，下标从 0 开始。任意给定窗口 $(L_i,H_i]\subseteq(0,X_i]$、禁用集 $B_i$ 和整数需求量 $m_i\ge0$，只需满足

$$
(H_i-L_i)(\log X_i)^k\ge X_i,\qquad
m_i\le X_i^b,\qquad
|B_i|+9\sum_{j<i}m_j\le X_i^b.
$$

[across_targets](Stream239.lean) 给出一列有限集合 $T_i$，每个集合恰好有 $m_i$ 个表示。各项均满足[局部定理](../strong/Intervals239.lean)的算术条件，$p\in(L_i,H_i]$，并避开 $B_i$。各项目标可以重复，无需单调。这里 $m_i$ 是表示数，下面用 $v$ 记平方和的第二坐标。

$$
X_i=p+r,\quad p=\ell^2+v^2,\quad
M=\{\ell,v,p\}\cup\{q\text{ 素数}:q\mid r\}.
$$

同一批内不同表示的 $M$ 两两不交，任意两批之间的 $M$ 也不交。因此任取两行，它们的 $\ell p r$ 互素。跨批互素性由 `cross_coprime` 给出。没有要求 $v$ 的素因子互不相同。所有条件都只约束相应的表示，不要求各目标 $X_i$ 互素。

证明按顺序保存此前已用标记的并集，每加一行至多增添 9 个数。第 $i$ 步只需处理有限集合，上一行的预算确保能应用单窗口定理。递归定义整个序列时使用经典选择。没有从任意长的有限解直接推断存在相容的无限解。

## 一个具体的无限族

`two_per_target` 证明，对每个充分大的偶数 $Y$，可以同时给

$$
X_i=Y+2(18i+2)^{27},\qquad i=0,1,2,\ldots
$$

各选两组表示。所有批次的所有选项彼此相容。这里取 $k=0,a=0.999,b=1/27$，每批需求为 2，禁用集为空，且 $18i+2\le X_i^{1/27}$。

## 过密时的必要限制

每行都要占用一个新的素数 $\ell$。若 $n$ 个目标不超过 $D$，则 $\ell^2\le p<X_i\le D$，故 $n\le\pi(\lfloor\sqrt D\rfloor)$。`capacity` 给出 $n^2\le D$，`dense_obstruction` 证明无法在每个连续偶数 $Y+2i$ 上都取一行并要求全局互斥。

更精细地，`growth` 利用 [Mathlib 的 Chebyshev 素数计数上界](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Chebyshev.lean) 证明，任取固定 $\varepsilon>0$，充分大的 $n$ 上必有

$$
\max_{i<n} X_i > \left(\frac{n\log n}{\log 4+\varepsilon}\right)^2 .
$$

因此目标按固定常数乘 $i^2$ 增长也不足以支持这种全局互斥。这个障碍来自素数坐标，不能用于否定单独某个偶数存在表示。

## 复现

先按[基础证明说明](../strong/README.md)准备固定的 `proof` 与 `checked239`，从仓库根目录运行

```sh
python -B stream/verify_stream.py proof checked239 --out checked-stream --fresh
```

[运行记录](verification.txt) 包含源文件散列、严格编译、六个定理的公理检查和完整依赖重放。源代码采用 [Apache-2.0](../LICENSE)，由 Codex 辅助完成。
