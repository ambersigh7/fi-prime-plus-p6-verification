# FI 素数加粗糙 P₆ 的近等分表示

这是对 [fi-prime-plus-p6 的固定版本](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/tree/a12943ee69820f720a0f977bab0fc35298652552) 的独立 Lean 4 补充。原始复现记录见 [Discussion #6](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/discussions/6)。上游证明及本文改动的对应关系见 SOURCES.md。不主张优先权或参数最优。

## 可以直接核对的结论

**近等分表示**　见 Balanced80.lean 的 `Rough80.balanced`。任意固定非负整数 $k$，对每个充分大的偶数 $X$，都有至少 $X^{1/27}$ 组表示

$$
X=p+r,\qquad p=\ell^2+m^2,\qquad 0<r-p\le X/(\log X)^k.
$$

- $p,\ell$ 是素数，$m$ 为自然数。$r$ 无平方因子，至多有六个素因子，且每个素因子 $q$ 都满足 $q^{80}\ge X^3$。
- 每组的 $\ell p r$ 无平方因子。不同组的这些乘积两两互素，且各组的 $m$ 两两不同。
- Lean 用三元组 $(p,\ell,m)$ 存储一组表示。$X\le |T|^{27}$ 用自然数幂表达组数下界。$r$ 由 $X=p+r$ 唯一确定。

**指定区间与避让**　见 Intervals80.lean 的 `Rough80.in_intervals`。任意固定 $k\in\mathbb N$、$3/4\le a<1$、$b<3/80$，存在仅依赖这三个参数的阈值。对所有超过阈值的偶数 $X$，可以任意指定整数端点 $0\le L\le H\le X$ 和自然数集合 $B$，只要

$$
(H-L)(\log X)^k\ge X,\qquad |B|\le X^b.
$$

仍有至少 $X^b$ 组上述形状的互素表示，满足 $L<p\le H$、$p,r>X^a$ 和 $\ell,m>X^{a-1/2}$。$p,\ell,m$ 以及 $r$ 的全部素因子都避开 $B$。这里只对 $p$ 指定区间。近等分结论选取以 $X/2$ 为右端点的区间。

这两个结论均为渐近结果，没有给出数值阈值。$r$ 允许为合数。没有证明 $P_5$ 或二元哥德巴赫猜想。

## 证明导读

1. **Rough80.lean** 沿用上游的 FI 素数分布、线性筛、Gaussian 整数和 Selberg 筛。筛下限取 $X^{3/80}$，早晚段在 $X^{0.08}$ 处分界，Richert 权重取 $1-t/0.272$，其中 $t=\log q/\log X$。晚段使用分母 $0.4249-t$。两段积分都化为对数的线性组合，用有理数有限和证明所需方向的界。新归一化单位是 `vssScale X X`。扣除重因子和七因子以上的上界后，余量满足

$$
0.905-0.00005-\frac{1.195+1.8055}{3.3234}
=\frac{701083}{332340000}>0.0015.
$$

2. **Families80.lean** 先排除短坐标、重复素因子及禁用集合造成的碰撞。若 $q\mid r$，则 $r/q\le X^{77/80}$。一个禁用集合造成的这类损失至多为 $O(X^{b+77/80})$，指数严格小于 1。若 $\ell\mid r$，则 $\ell\mid X-m^2$，可用除数个数估计。每加入一行，最多新增九个需要避开的整数。
3. **WindowMass.lean** 估计圆环的加权体积，补上去掉 $u<2$ 的损失。**WindowSwitch.lean** 先在高斯素数球的两个端点相减，再对圆环应用上界筛。**WindowSieve.lean** 以两个端点的 FI 分布误差之和控制区间误差，应用上游任意对数节省，得到窗口内的计数下界。
4. **Intervals80.lean** 用反例选择把依赖端点序列的结论变成对所有区间统一的结论。左端至多去掉 $\lceil\sqrt X\rceil$ 个位置，内部估计使用 $k+1$。**Balanced80.lean** 选取中点左侧短区间，利用 $p$ 与 $r$ 互素排除相等情形。

## 复现

需要 Git、Python 3.10+ 和 Lean 4.36.0。将本 Gist 的全部文件放在同一个目录，从该目录运行以下命令。使用已有的干净上游构建时，可直接把其路径传给脚本。

```sh
git clone https://github.com/OurGoldbachProofs/fi-prime-plus-p6.git proof
cd proof
git checkout --detach a12943ee69820f720a0f977bab0fc35298652552
lake exe cache get
lake build
lake env lean Audit.lean
cd ..
python -B verify80.py proof --out checked80
```

用以下命令从头重放全部传递依赖。每次检查使用独立的新输出目录。

```sh
python -B verify80.py proof --out fresh80 --fresh
```

脚本核对上游和依赖的提交号，按依赖顺序编译七个模块，关闭自动隐式参数，将警告视为错误，并核对十条定理的 `#print axioms` 输出。期望只有 `propext`、`Classical.choice` 和 `Quot.sound`。普通模式逐一重放新增模块，完整模式从顶层模块 Balanced80 重放包括上游和 Mathlib 的整个导入闭包。完整模式可能耗时数小时。SHA256SUMS 以 UTF-8、LF 为准。
