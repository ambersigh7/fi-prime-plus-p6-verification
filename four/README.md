# FI 素数加素数的四组表示与独立复算

**逐个检查的结论**　在 $8,200\le X\le 662,000,000,000$ 内，每个偶数都找到了四组表示

$$
X=p+r,\quad p=\ell^2+m^2,\quad \sqrt{X/2}<p<X/2<r,\quad r-p\le 638,664 .
$$

$p,\ell,r$ 为素数，$m$ 为正整数。四组的 12 个素数彼此不同，四个 $m$ 也彼此不同。$X=482,357,355,098$ 是首次达到最大差距的位置，对它穷举全部更近的候选，证实任何合法四组都无法将这个统一界再降低。

同样的条件下，三组表示可从 4,600 开始。[原扫描](../computation/README.md) 和[延长扫描](../extension/README.md) 的前三组均经本目录程序从头重算。所述上界均是有限计算的结果，不声称未计算区间也成立。

## 进一步收紧到平方根窗口

要求每组额外满足 $(r-p)^2\le X$。对 $X>10^{11}$ 的贪心超界点，另行枚举窗口内全部合格 $(p,\ell,m,r)$ 并检查所有组合。以下起点均取最后一次失败的下一个偶数。已核查的共同终点为 662,000,000,000。

| 所需组数 | 最后失败的 X | 连续成功起点 |
|---:|---:|---:|
| 1 | 143,648,771,762 | 143,648,771,764 |
| 2 | 196,581,389,882 | 196,581,389,884 |
| 3 | 234,740,750,858 | 234,740,750,860 |
| 4 | 301,780,829,852 | 301,780,829,854 |

在此新增范围，四组贪心搜索有 5,442 个超界点，穷举后均无法通过改选消除。其中特别有 46 个点至少有四个候选，但相互冲突。每个点的全部候选见 [exceptions.txt](exceptions.txt)，字段为 $X$、能同时选出的行数（四行封顶）、候选数、各候选的差距及 $p,\ell,m,r$。[summary.log](summary.log) 列出按候选数分组的统计和两个极值点的详细见证。

## 形式化部分与计算部分

[Boundary239.lean](Boundary239.lean) 只导入 Mathlib，用 `decide +kernel` 核验小区间的算术分类。在这两个输入上，即使放宽 $\sqrt{X/2}<p$、差距上界及 $p$ 互异的要求，仍有以下限制。

- $X=4598$ 时，每行 $m$ 只能是 6 或 30，无法取三行。
- $X=8198$ 时，每行要么 $\ell=3$，要么 $\ell=29$，要么 $m=30$。要求 $\ell$ 和 $m$ 分别互异时，无法取四行。

[核验记录](verification.txt) 包含两个定理的公理检查及完整内核重放。大区间存在性由程序扫描支持，未将每个偶数的存在性都形式化。对 4 到 8,200 的小区间，[small.py](small.py) 还用回溯检查了所有可能的组合，得到 [207 个无法选三组和 364 个无法选四组的偶数](small.log)。这也说明早期的贪心失败数会高估实际失败数。

## 怎样交叉检查

[独立程序](independent.c) 采用线性筛生成小素数，用位图记录分段内的奇合数，按平方和的第二坐标 $m$ 递增扫描，并维护可用的素数坐标下标区间。原程序按 $\ell$ 扫描。为便于逐块比对，两者都保留同一 $p$ 的较大素数坐标并按 $p$ 递减选择。两种实现共享选择规则。

- 已从 4 到 662,000,000,000 扫描 330,999,999,999 个偶数。全部 78,955 个块的前三组统计、极值和 64 位滚动校验值逐项一致。滚动校验值可能碰撞，不是逐个见证的密码学承诺。
- [check.py](check.py) 还用整数试除重新核对每个块的四行极值见证，共 315,820 行。每个输入的全部见证未保存，复查整个范围需要重跑扫描。
- [resolve_four.py](resolve_four.py) 在每个含多个超界点的块里重跑逐渐缩短的前缀，恢复所有超界位置，再独立枚举坐标。[summary.py](summary.py) 逐块核对位置、计数、散列和最后一个超界点。

[blocks](blocks/) 文件按 $n=X/2$ 的左闭右开区间命名。每行前两列为分块的左右端点，第 3 到 9 列和第 10 到 16 列分别对应三组和四组。每段七列均为满足平方根界的个数、未选满个数、最后未选满的 $X$、最后选满但超界的 $X$、最大差距、首次达此最大值的 $X$、滚动校验值。最后十二列依次给出四组达到块内最大差距的 $p,\ell,m$。[checked.log](checked.log) 为逐段验证结果，[runs.log](runs.log) 记录编译产物、源码和逐段数据的散列及运行时间。

## 复核

从 GitHub 重新克隆 [7213ae7](https://github.com/ambersigh7/fi-prime-plus-p6-verification/tree/7213ae75e010a5624d3380089b713410703b73d3) 并编译两份 C 源码后，用 [resample.py](resample.py) 重跑每段首尾、八个关键点所在块和由散列选出的块。两套程序各复算 201 个块、681,782,783 个偶数，输出均与各自的归档一致。结果见 [resample.log](resample.log)。在本目录执行 `python -B resample.py PATH_TO_NEAR PATH_TO_INDEPENDENT` 可复查。

从本目录执行，保留相邻的 `extension` 与 `computation`。第一条根据归档做比对和极值枚举，第二条还重算全部超界点的候选。第三条重新试除各块保留的见证并比对前三组字段，耗时较长。

```sh
python -B summary.py
python -B summary.py --full
python -B check.py
python -B small.py
```

完整复算要先编译 C 程序。原 Windows 运行用 Lean 4.36.0 附带的 Clang 和 `-std=c99 -O3 -Wall -Wextra -Werror`，使用函数声明分支。其他系统可用标准头文件编译。在空目录运行 `run.py`，对 `checked.log` 每行取前两列作为 `A B`，最后一个参数是并行进程数。

```sh
cc -std=c99 -O3 -DPORTABLE_HEADERS independent.c -o independent.exe
python -B run.py ./independent.exe 2 4194304 1
python -B run.py ./independent.exe A B 4
python -B resolve_four.py ./independent.exe NEW_EXCEPTION_FILE
```

最后一条读取本目录的分块记录，生成目标文件，文件名须未被使用。重放两个 Lean 定理时先按[基础说明](../strong/README.md)准备上游构建，然后从仓库根目录执行

```sh
python -B four/verify_boundary.py proof --out checked-boundary --fresh
```

本目录采用 [Apache-2.0](../LICENSE)，由 Codex 辅助完成。
