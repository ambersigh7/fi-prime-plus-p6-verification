# 五组和六组表示的有限复算

在 $4\le X\le10^{12}$ 的 499,999,999,999 个偶数中，逐一向左寻找

$$
X=p+r,\quad p=\ell^2+m^2,\quad \sqrt{X/2}<p<X/2<r
$$

其中 $p,\ell,r$ 为素数，$m$ 为正整数。各行的所有素数都不同，$m$ 也互异。对同一个 $X$，不同 $p$ 自动给出不同 $r$，且 $\ell<\sqrt{X/2}$。六行共用到 18 个不同素数。

| 组数 | 连续成功起点 | 统一差距上界 $r-p$ | 达到上界的一个输入 | 改用 $(r-p)^2\le X$ 的连续起点 |
|---:|---:|---:|---:|---:|
| 3 | 4,600 | 627,060 | 881,229,933,422 | 234,740,750,860 |
| 4 | 8,200 | 691,416 | 791,526,951,482 | 301,780,829,854 |
| 5 | 9,940 | 756,756 | 700,497,511,622 | 392,523,023,170 |
| 6 | 14,470 | 840,330 | 941,240,144,708 | 519,569,882,434 |

连续成功均以 1 万亿为终点。[极值穷举](extrema.log) 列出各最大差距内的每个候选，并穷举组合，确认差距再小就不够。还对平方根窗口每个起点的前一个偶数做了同样的检查。普通窗口中 4598、8198 的障碍见[上轮证明](../four/Boundary239.lean)，9938、14468 的障碍已用 [Lean 内核枚举](BoundarySix.lean) 验证。9938 的每行必须满足 $\ell=3$ 或 $m\in\{6,24,30\}$，14468 的每行满足 $\ell=41$ 或 $m\in\{6,30,36,60\}$。由单射性分别只有四个、五个位置可用。见[内核重放记录](verification.txt)。

## 可复核范围

- [six.c](six.c) 从 near.c 改写，按 $p$ 递减贪心选取。每个块的第四组统计和 64 位滚动校验值均与 [independent.c](../four/independent.c) 相同。三组的交叉核对见 [trillion](../trillion/README.md)。第五、六组来自一套全量枚举。
- [试除程序](trial.c) 对全部 119,261 个块的五组和六组极值见证逐一检查，共 1,311,871 行。独立检查包含素性、等式、区间、互异和最大差距。[记录](trial.log) 保留每段的端点、块数和 SHA-256。没有保存每个输入的每行见证，完整复算需要重跑搜索。
- [跨程序抽查](sample.py) 重跑四个小输入障碍、四个平方根窗口末次失败、四个最大差距见证和最终上界所在的 10 个分块。三个程序各自处理 38,963,199 个偶数，输出与各自归档逐字段相同，见[抽查记录](sample.log)。按 [trillion](../trillion/README.md) 编译另外两套程序后，在本目录运行 `python -B sample.py PATH_TO_NEAR PATH_TO_INDEPENDENT PATH_TO_SIX`。
- 贪心失败可能通过改选消除。[小区间穷举](small.log) 从 4 到 14,470 确认五组实际失败 628 次、六组 980 次。所有大范围成功结论属于有限计算。没有把整个扫描转换为 Lean 证明。
- 每行归档前两列是 $n=X/2$ 的左闭右开端点，随后按四、五、六组各有七列，依次为平方根窗口成功数、未选满数、最后未选满点、最后选满但超窗点、最大差距、首次达到该差距的 $X$ 和按各行 $p$ 累积的滚动校验值。最后 33 列依次存五行和六行的极值见证，每行三个整数 $p,\ell,m$。[运行记录](runs.log) 保留原始小块组的端点、块数、运行秒数和 SHA-256，归档仅按旧分段重新拼接。

## 复核

在本目录执行以下命令。Windows 原始运行使用 Lean 4.36.0 附带的 Clang，参数为 -std=c99 -O3 -Wall -Wextra -Werror。以下是带标准头文件的构建方式。

~~~sh
python -B summary.py
python -B small_six.py
python -B extrema.py
cc -std=c99 -O3 -DPORTABLE_HEADERS trial.c -o trial
python -B trial.py ./trial
cc -std=c99 -O3 -DPORTABLE_HEADERS six.c -lm -o six
python -B run_six.py ./six fresh --jobs 4
~~~

最后一条需要空输出目录。用 runs.log 每行最后一列比对 fresh 内对应文件的 SHA-256。可以调整进程数。Lean 部分按[基础说明](../strong/README.md)准备固定的 proof，再从仓库根目录执行

~~~sh
python -B six/verify_boundary.py proof --out checked-six --fresh
~~~

沿用 [Apache-2.0](../LICENSE)，由 Codex 辅助完成。
