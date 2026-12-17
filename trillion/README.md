# 从 6620 亿到 1 万亿的双程序复算

用同一组分段端点运行 [near.c](../computation/near.c) 和 [independent.c](../four/independent.c)。前者枚举素数坐标，后者枚举第二坐标，采用不同的筛和内存布局。共享选行规则。所有端点按 $n=X/2$ 给出，左闭右开。

新增 169,000,000,000 个偶数，40,306 个块。两套程序对前三行的统计、极值和滚动校验值均一致。三组和四组在新增范围内都满足 $(r-p)^2\le X$。同上轮一起，从 4 到 1 万亿共有 119,261 个分块。滚动校验值只用于排查计算差异，无法排除散列碰撞。

[三组运行日志](scan.log) 与 [四组运行日志](four.log) 首行记录程序类型、二进制 SHA-256、并行度。各段随后记录端点、块数、秒数、归档 SHA-256。[核查记录](verified.log) 每行首列为三组或四组，其后为端点、块数、偶数数、平方根窗口成功数、未选满数、最后未选满点、最后超窗点、最大差距、首次达到该值的偶数和文件散列。块内字段见 [三组](../extension/README.md) 和 [四组](../four/README.md)。检查程序逐行比对，并用试除核验每个分块保留的极值见证。

在本目录运行。快速模式读取归档，默认模式还要重新试除。重算程序在新目录集中存放两套输出。

~~~sh
python -B verify.py --quick
python -B verify.py
cc -std=c99 -O3 -DPORTABLE_HEADERS ../computation/near.c -lm -o near
cc -std=c99 -O3 -DPORTABLE_HEADERS ../four/independent.c -o independent
python -B run.py scan ./near fresh
python -B run.py four ./independent fresh
python -B verify.py --dir fresh
~~~

见[五组六组和四组的交叉检查](../six/README.md)。沿用 [Apache-2.0](../LICENSE)，由 Codex 辅助完成。
