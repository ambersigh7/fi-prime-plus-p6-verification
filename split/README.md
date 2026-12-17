# 六因子情形的两种乘积分解

[alternative](SplitSix.lean) 保留[近等分定理](../profile/README.md)的组数和互素要求。每行的余项至多有五个素因子，或恰有六个素因子且同时存在以下两种分解。

| 分解 | 因子数 | 两边共同上界 |
|---|---|---|
| $r=uv$ | 每边 2 到 4 个 | $u^{200},v^{200}<X^{117}$ |
| $r=u'v'$ | 每边恰好 3 个 | $(u')^{25},(v')^{25}<X^{16}$ |

每种分解内部两项互素。两种分解选取的因子子集可以不同。对近等分表示有 $r>X/2$，这还给出相应下界 $X^{0.415}/2$ 和 $X^{0.36}/2$。

把六个素因子的对数从小到大写作 $a,b,c,d,e,f$，令 $L=\log X$。由前述定理，$40a\ge L$，$5f<2L$，$100(d+e+f)<82L$，总和小于 $L$。对第一种分解，按顺序考察选中项与补集的和，候选选中项为 $a+b+f,a+f,a+c+f,c+f,d+e,a+d+f$。第二种只需其中的三项和。Lean 中的 partition_logs 通过线性不等式分情况证明存在所需的分组。split_six 用素因子列表的乘积和唯一性还原整数分解。

这一结果仍然允许出现六个因子。没有证明 P₅。按 [profile](../profile/README.md) 完成编译后在仓库根目录执行

~~~sh
python -B split/verify_split.py proof checked-profile --out checked-split --fresh
~~~

[验证记录](verification.txt) 包含 3 个目标的公理检查和完整依赖重放。沿用 [Apache-2.0](../LICENSE)，由 Codex 辅助完成。
