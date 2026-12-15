# FI 素数与粗糙 P₆ 的 Lean 4 复现和加强

[固定上游版本](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/tree/a12943ee69820f720a0f977bab0fc35298652552) · [公开复现报告](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/discussions/6) · [加强报告](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/discussions/6#discussioncomment-20426337) · [初次发布的七模块版本](https://gist.github.com/ambersigh7/3ac3b21b04d39278e0f99500858df010/2efdde85783ac0415fab4880800afe05a7929f95)

**2026-12-16 快照，v1.0.0**　这里集中保存原始核验、两版中间证明、最终七模块证明、核验日志和有限搜索记录。证明基于上游作者的工作并由 Codex 辅助完成。[来源及许可](proofs/SOURCES.md) 中列出了改动范围。

## 核心结论

[近等分定理](proofs/Balanced80.lean) 证明，对任意固定非负整数 $k$，每个充分大的偶数 $X$ 至少有 $X^{1/27}$ 组表示

$$
X=p+r,\qquad p=\ell^2+m^2,\qquad 0<r-p\le X/(\log X)^k.
$$

$p,\ell$ 为素数，$m$ 为自然数。$r$ 无平方因子，至多有六个素因子，且每个素因子 $q$ 满足 $q^{80}\ge X^3$。每组的 $\ell p r$ 无平方因子，各组的这些乘积两两互素。[区间定理](proofs/Intervals80.lean) 还允许预先指定区间和要避开的集合。

该结论没有给出具体阈值，仍允许 $r$ 为合数。有限搜索另行要求 $r$ 为素数。两者均未证明二元哥德巴赫猜想。这里仅比较固定仓库的定理，未作优先权判断。

## 归档索引

| 目录 | 内容 |
| --- | --- |
| [proofs](proofs/README.md) | 最终七模块和复现脚本，与上述 Gist 固定提交的 12 个文件逐字节一致 |
| [evidence](evidence/) | [严格编译与逐模块重放](evidence/strict80-run.log)、[从 GitHub 克隆后完整重放](evidence/github80-run.log)、[补充报告](evidence/comment80.md) |
| [upstream](upstream/report.md) | 上游复现报告、计数推论、依赖遍历、源码散列、构建和内核核验日志、早期有限检查 |
| [milestones](milestones/) | [1/45](milestones/Rough45.md) 与 [1/27](milestones/Rough27.lean) 两版独立证明及其编译和重放记录 |
| [computation](computation/README.md) | 截至 1000 亿的有限搜索源码、分块输出、样例及独立复查脚本 |

## 核验和复跑

使用 Lean 4.36.0，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。上游 1,185 个项目模块已构建。新增七个模块开启 `-DautoImplicit=false -DwarningAsError=true` 后通过编译，十项公理查询只列出 `propext`、`Classical.choice`、`Quot.sound`。顶层 Balanced80 从空环境完整重放成功，用时 3,466.9 秒。[上游依赖路径](upstream/dependency.log) 记录了对迁移的 `New.grh` 等声明的引用。

按 [proofs/README.md](proofs/README.md) 中的命令构建上游。从本仓库根目录执行以下命令，假定干净的上游构建位于 `proofs/proof`，输出目录需尚不存在。

```sh
python -B proofs/verify80.py proofs/proof --out checked --fresh
python -B computation/check_records.py
```

第二条命令检验有限搜索的全部分块记录和保存的样例。全部 49,999,999,999 个偶数中，贪心程序有 255 次没选满三行，最后一次发生在 4598。另加平方根距离限制后的统计和全量复跑步骤见[有限搜索说明](computation/README.md)。

如需复查上游核验和中间版，从上述上游构建目录运行以下命令。两个中间模块相互独立，最终版无需导入它们。

```sh
lake env lean ../../upstream/Verify.lean
lake env lean --run ../../upstream/DependencyCheck.lean
lake env lean ../../milestones/Rough45.lean
lake env lean ../../milestones/Rough27.lean
```

[SHA256SUMS](SHA256SUMS) 覆盖本快照中除该清单外的所有文件，采用 UTF-8 和 LF。可在仓库根目录执行 `sha256sum -c SHA256SUMS`。历史日志已统一文本编码、去除终端控制码，并替换本机绝对路径。上游第一次三线程构建遇到内存不足，后续双线程续建成功，两份记录均保留。编译器、依赖缓存、二进制文件和账号信息未打包。
