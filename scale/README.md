# FI 素数与粗糙 P₆ 的多窗口联合计数

**可以先指定一列目标位置，再在每个位置附近各取一个表示。** 即使目标重复，所选表示的关键素因子也能两两分离。对于固定对数尺度，长度为 $n$ 的合法有序列数 $Z$ 满足 $\log Z=(1+o(1))n\log X$，误差对预算允许的 $n\ge1$ 和全部窗口一致。

本目录在 [v1.0.0 的单窗口定理](../proofs/Intervals80.lean) 上增加三个 Lean 4 模块。上游工作及改编来源见[来源说明](../proofs/SOURCES.md)。由 Codex 辅助完成，沿用 [Apache-2.0](../LICENSE)。以下对数均为自然对数。

## 1. 观察尺度

固定 $3/4\le a<1$、$b<3/80$ 和非负整数 $k$。取充分大的偶数 $X$，观察 $p/X\in[0,1]$。给每个有序位置 $i$ 指定一个整数端点窗口

$$
0\le L_i\le H_i\le X,\qquad p_i\in(L_i,H_i],\qquad D_i=H_i-L_i\ge X/(\log X)^k .
$$

$k=0$ 是全区间。$k>0$ 时最小相对宽度趋于零。没有额外平滑。只在证明中将左端点临时提高到至少 $\lceil\sqrt X\rceil$，对充分大 $X$ 仍保留至少一半长度。最终允许 $L_i=0$ 和 $H_i=X$。窗口可以不同、重叠或完全相同。阈值允许依赖 $a,b,k$，不能直接把 $k$ 换成随 $X$ 增长的函数。

## 2. 约束与对称

每一项满足 [Data](../proofs/Families80.lean) 的全部要求。写成

$$
X=p_i+r_i,\qquad p_i=\ell_i^2+m_i^2 .
$$

$p_i,\ell_i$ 为素数，$m_i$ 为自然数。$p_i,r_i>X^a$，$\ell_i,m_i>X^{a-1/2}$。$r_i$ 无平方因子且至多有六个素因子，每个素因子 $q$ 都满足 $q^{80}\ge X^3$。另有 $\gcd(p_i,r_i)=\gcd(\ell_i,X)=\gcd(\ell_i,r_i)=1$。

令 $M_i$ 为 $p_i,\ell_i,m_i$ 三个数与 $r_i$ 的所有素因子组成的集合。要求 $M_i$ 两两不交且避开任意预先指定的自然数有限集 $B$，条件为

$$
|B|+9n\le10X^b.
$$

取 $0<b<3/80$ 时，可同时允许 $n\le X^b$ 和 $|B|\le X^b$。常数 9 来自 $|M_i|\le 3+6$。[Compatible.separate](JointWindows.lean) 给出各列中 $p_i$ 互异、$\ell_i$ 互异、$m_i$ 互异，各个 $\ell_i p_i r_i$ 无平方因子且两两互素。$m_i$ 在集合里只按其数值登记，未要求它的全部素因子也互异。

**弱对称。** 交换 $p$ 与 $r$ 不保留 FI 形状条件，平移也不保素性。保持窗口不变的下标置换保留状态集。例如一批完全相同的窗口允许任意重排。

## 3. 测度与归一化

[states](JointWindows.lean) 是所有存在相容见证的有序素数列 $(p_i)$ 的有限集。一个素数列有多套见证时仍只算一次。以计数测度为参考，理由是每个不同的素数列代表一次选择。置换对称性通常无法唯一确定测度。

整数格点在归一化坐标中的间距为 $1/X$。未施加算术约束时，整数列数是 $\prod_i D_i$。施加约束后，配分函数 $Z$ 是状态集的基数，均匀概率给每列质量 $1/Z$。对下文按目标生成的窗口，[normalized_response](Response.lean) 直接证明总质量等于 1。下标上的权重 $w_i$ 与整列的概率是两种不同的权重。

## 4. 单步扩展与联合体积

[local_mass](LocalMass.lean) 给出 $c>0$，对每个固定 $k$，在充分大的偶数上同时适用于所有允许的窗口和所有 $|A|\le10X^b$ 的禁用集。窗口内避开 $A$ 的候选素数至少有 $cD_i/(\log X)^3$ 个。常数 $c$ 可在选取 $k$ 之前固定。

固定一个合法尾列，为它选一套见证，令 $A$ 为 $B$ 和尾列各 $M_i$ 的并集。按预算，这仍是允许的禁用集。每个首位候选都给出一个不同的全列。不同的尾列产生的全列互不重叠。对尾列求和并归纳得到 [joint_volume](JointWindows.lean)

$$
\prod_i\frac{cD_i}{(\log X)^3}\ \le\ Z\ \le\ \prod_i D_i .
$$

此处逐步扩展只用于计数。证明没有假设各窗口独立，也没有把逐步均匀抽取当作整列均匀抽取。

## 5. 对预设分布的响应

指定任意 $t_i\in[0,1]$，允许重复和端点。取

$$
h=\left\lceil X/(\log X)^k\right\rceil,\qquad
L_i=\min(\lfloor t_iX\rfloor,X-h),\qquad H_i=L_i+h.
$$

[prescribe](Response.lean) 也允许任意符合宽度条件的整数 $h\le X$。可以先选好一列，使每个 $|p_i/X-t_i|\le h/X$，然后再选任意非负权重 $\sum_i w_i=1$ 和任意 1-Lipschitz 函数 $f$，都有

$$
\left|\sum_i w_i f(p_i/X)-\sum_i w_i f(t_i)\right|\le h/X .
$$

对上述向上取整的 $h$，[normalized_response](Response.lean) 还给出整列均匀平均的估计

$$
\left|\frac1Z\sum_{p\in S}\sum_i w_i f(p_i/X)-\sum_i w_i f(t_i)\right|
\le (\log X)^{-k}+1/X ,
$$

其中 $S$ 是这些目标窗口中的全部合法有序列。例如可以将一半目标设在 $1/4$，另一半设在 $3/4$，也可以全部设在一个点。结果描述指定窗口中的选择能力。它没有给出全体 FI 表示在 $[0,1]$ 上的自然分布律。

## 6. 熵与标度指数

整列均匀概率的熵是 $\log Z$。[entropy](Response.lean) 证明

$$
n\bigl(\log X+\log c-(k+3)\log\log X\bigr)
\le\log Z\le n\log X .
$$

[exponent](Response.lean) 给出上述首项的量化形式。对任意 $\varepsilon>0$，充分大时 $(1-\varepsilon)n\log X\le\log Z\le n\log X$。因此对 $n\ge1$，归一化熵 $\log Z/(n\log X)$ 一致趋于 1。$k+3$ 是损失上界，未证明次项精确或最优。结论没有显式的起始阈值，仍允许 $r$ 为合数，未降至 P₅，也未解决二元哥德巴赫猜想。

## 复现

使用 Git、Python 3.10+ 和 Lean 4.36.0。从本仓库根目录执行，输出目录需尚不存在。

```sh
git clone https://github.com/OurGoldbachProofs/fi-prime-plus-p6.git proof
cd proof
git checkout --detach a12943ee69820f720a0f977bab0fc35298652552
lake exe cache get
lake build
cd ..
python -B proofs/verify80.py proof --out checked80
python -B scale/verify_scale.py proof checked80 --out checked-scale
```

第二个脚本信任第一个脚本构建的基础模块。[本次记录](verification.txt) 使用此前已[完整重放的基础构建](../evidence/github80-run.log)，在新输出目录编译三个扩展模块，逐个用 `leanchecker` 重放。检查的七个定理只允许 `propext`、`Classical.choice` 和 `Quot.sound`。如需连同所有传递依赖一起重放，可另用新目录运行

```sh
python -B scale/verify_scale.py proof checked80 --out checked-scale-fresh --fresh
```

本目录的文件散列单列在 [SHA256SUMS](SHA256SUMS)。仓库根目录的清单仍对应 v1.0.0。
