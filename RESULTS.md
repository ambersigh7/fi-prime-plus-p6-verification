# FI 素数加 P₆ 的加强与六组素数表示的有限复算

本页汇总 `research/roughness` 分支的新结果。基础仓库为 [OurGoldbachProofs/fi-prime-plus-p6 的固定提交](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/tree/a12943ee69820f720a0f977bab0fc35298652552)。仓库根目录的 [README](README.md) 与根清单保留 [v1.0.0 快照](https://github.com/ambersigh7/fi-prime-plus-p6-verification/tree/v1.0.0) 的内容。

## 新增的因子乘积约束和两种分解

每个固定非负整数 $k$、每个充分大的偶数 $X$，都有至少 $X^{1/41}$ 组近等分表示，满足下文的互素条件和 $0<r-p\le X/(\log X)^k$。余项 $r$ 无平方因子，至多有六个素因子，每个素因子至少为 $X^{1/40}$。若恰有六个，任意一个、两个、三个因子的乘积分别小于 $X^{0.40},X^{0.61},X^{0.82}$。还可以把同一个 $r$ 分解成两项互素的乘积。

| 允许的因子分配 | 两项都小于 |
|---|---:|
| 三个和三个 | $X^{0.64}$ |
| 两个和四个，或三个和三个 | $X^{0.585}$ |

见 [Lean 主定理](split/SplitSix.lean)、[筛权与任意子集乘积](profile/README.md)和[分组推导](split/README.md)。新证明用较小的初筛下界换取对因子分布的限制。下面的 $9/239$ 定理单独成立。两个版本没有合并到同一组表示中。

## 新增的有限计算

逐个扫描至 **1,000,000,000,000**，覆盖 499,999,999,999 个偶数。每行 $X=p+r$、$p=\ell^2+m^2$、$\sqrt{X/2}<p<X/2<r$，其中 $p,\ell,r$ 均为素数，$m$ 为正整数。各行全部素数互异，$m$ 互异。下表给出到该上界为止的连续起点。

| 组数 | 起点 | 最小统一上界 $r-p$ | 改用 $(r-p)^2\le X$ 的起点 |
|---:|---:|---:|---:|
| 3 | 4,600 | 627,060 | 234,740,750,860 |
| 4 | 8,200 | 691,416 | 301,780,829,854 |
| 5 | 9,940 | 756,756 | 392,523,023,170 |
| 6 | 14,470 | 840,330 | 519,569,882,434 |

三组、四组各有两套程序的分块交叉核对。五组、六组使用一套全量扫描，并另行试除全部分块的极值见证。见 [双程序扩展](trillion/README.md)、[六组复算和极值穷举](six/README.md)。大区间来自计算，Lean 单独证明了四个小输入障碍。

本轮新增的三个入口共 15 个目标，均已通过严格编译和完整依赖重放。详见 [10 个筛法目标](profile/verification.txt)、[3 个分解目标](split/verification.txt)、[2 个小输入目标](six/verification.txt)。仍然没有证明 P₅ 或二元哥德巴赫猜想。

## 上一轮的形式化证明

**对任意固定的非负整数 $k$，充分大的每个偶数 $X$ 都有至少 $X^{5/133}$ 组近等分表示**，同时满足

$$
X=p+r,\quad p=\ell^2+m^2,\quad 0<r-p\le X/(\log X)^k .
$$

$p,\ell$ 为素数，$m$ 为自然数。$r$ 无平方因子、至多有六个素因子，且每个素因子 $q$ 满足 $q^{239}\ge X^9$。各组的 $\ell p r$ 无平方因子且两两互素，$m$ 也互不相同。定理没有给出具体起点。

| 主题 | 本轮结果 | 证明与复核 |
|---|---|---|
| 余项的最小素因子 | 指数从 $3/80$ 增至 $9/239$，近等分组数的具体指数从 $1/27$ 增至 $5/133$ | [整数形式](strong/Balanced239.lean) · [筛法报告](strong/README.md) |
| 多窗口抽取 | 在规定预算内，$n\le X^b$ 且 $2b+\eta<9/239$、$b\ge0,\eta>0$ 时，联合均匀测度与独立选择的总变差至多 $X^{-\eta}$ | [精确条件和证明](strong/Independence239.lean) |
| 跨目标互素 | 对满足累计预算的一列偶数同时指定各自的表示数与位置。若每个目标至少给出一行，前 $n$ 个目标中的最大值必须至少具有 $n^2\log^2 n$ 量级 | [可行条件和密度限制](stream/README.md) |
| 小输入障碍 | 在下述左侧素数约束中，4598 无法取三行，8198 无法取四行 | [内核枚举与计数证明](four/Boundary239.lean) |

使用 Lean 4.36.0 严格编译，共核查 28 个不同的目标定理。三个入口均完成 `leanchecker --fresh` 的全部传递依赖重放，公理检查只见 `propext`、`Classical.choice` 和 `Quot.sound`。记录见[主体 20 项](strong/verification.txt)、[跨目标 6 项](stream/verification.txt)和[小输入 2 项](four/verification.txt)。

## 上一轮的有限计算（截至 6620 亿）

进一步要求 $r$ 也为素数。每行取 $\sqrt{X/2}<p<X/2<r$，各行的 $p,\ell,r$ 这些素数全部不同，$m$ 互异。两套程序从 4 到 **662,000,000,000** 检查了 330,999,999,999 个偶数，全部 78,955 个分块的前三行统计、极值与滚动校验值一致。下表给出到该上界为止连续成功的起点，每个起点前一个偶数都已单独核查为失败。

| 行数 | 统一差距界 | 该界下的连续起点 | 改用 $(r-p)^2\le X$ 后的连续起点 |
|---|---:|---:|---:|
| 三行 | 596,280 | 4,600 | 234,740,750,860 |
| 四行 | 638,664 | 8,200 | 301,780,829,854 |

极值点上的全候选枚举表明，两条统一差距界在已经扫描的区间内均不能降低。见[三行记录](extension/README.md)、[四行记录与重跑方法](four/README.md)及[极值候选](four/summary.log)。大范围的存在性来自计算，Lean 证明的两个小输入障碍不能代替这项扫描。有限计算不延伸到尚未检查的输入。

## 方法边界

[任意非负单因子权重的限制](dual/README.md) 给出了进一步的 Lean 证明。固定早段水平 $1/8$、初筛指数 $0<z\le1/16$、权重支撑上界 $0.30$，采用文中的两段代价核。如果权重需要覆盖所有严格递增、和为一的六元指数，那么总代价至少为 **1.013**，超过归一化为 1 的主项预算。该结果只限制此类估计。见[连续积分定理](dual/Obstruction.lean)和[逐模块重放记录](dual/verification.txt)。

[参数限制报告](barrier/README.md) 与有理数核验表显示，在明确写出的两段估计模型内，单靠调整参数无法留下 P₅ 所需的正余量。该归约未用 Lean 形式化。现有成果仍允许一般大偶数的余项为合数，未证明 P₅ 或二元哥德巴赫猜想。

## 复核入口

首先按[主体说明](strong/README.md)准备固定版本的上游 `proof` 构建。以下命令从本仓库根目录执行，三个编译输出目录需尚不存在。

```sh
python -B strong/constants.py
python -B barrier/check.py
python -B strong/verify239.py proof --out checked239 --fresh
python -B stream/verify_stream.py proof checked239 --out checked-stream --fresh
python -B four/verify_boundary.py proof --out checked-boundary --fresh
python -B extension/summary.py
python -B four/summary.py
```

更慢的完整计算复核见各目录的说明。各目录单独保留 SHA-256 清单，文件使用 UTF-8 与 LF。沿用 [Apache-2.0](LICENSE)，[来源说明](proofs/SOURCES.md)记录了上游和既有改动。本轮工作由 Codex 辅助完成，未判断文献优先权。
