在 Windows x64 上从源码复现了 [`a12943ee69820f720a0f977bab0fc35298652552`](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/tree/a12943ee69820f720a0f977bab0fc35298652552)。**1,185 个项目模块全部编译通过，主定理与 README 的数学陈述一致。** 我另写了 Lean 文件核查筛法最后一步，得到两个可复用的推论。

* **可要求余项严格大于 1。** 对每个充分大的偶数，至少有两个不同的候选素数 $p$，其中至多一个会使 $X-p=1$。余项仍可能是合数，因此这里没有推出二元哥德巴赫猜想。
* **同一归一化下，偶数筛计数下界中的系数可以从 5.27 取到 5.275。** 这一点只需重组已有估计。下文给出核算细节和可运行代码，不主张最优性。

## 陈述与证明核查

[主定理](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/blob/a12943ee69820f720a0f977bab0fc35298652552/Conjectures/Goldbach/Anon12RoughEven.lean) 断言存在统一阈值 $N$，对每个 $X\ge N$ 的偶数 $X$，存在 $X=p+r$，其中 $p=\ell^2+m^2$，$p,\ell$ 是素数，$m$ 为自然数。$r$ 是正的无平方因子整数，至多有六个素因子，且每个素因子 $q$ 均满足 $X\le q^{56}$。没有给出可计算的具体 $N$。

1. 我用 Lean 把余项的陈述改写为一个至多含六个元素的素数集合的乘积。正性和 $p\le X$ 排除了自然数截断减法产生的伪解。原定理允许空积。又因 $p>2$ 且为两平方之和，所以 $p\equiv1\pmod4$，这已能排除 $4\mid X$ 时的空积。
2. 对所有充分大的偶数，我从 [SeFinish](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/blob/a12943ee69820f720a0f977bab0fc35298652552/Conjectures/Goldbach/Ogp12SieveEven/SeFinish.lean) 中的计数和权重引理出发，代入早段、晚段及非平方自由项的估计。以 `ssScale X X` 为单位，剩余比例至少为

$$
0.9994-0.00005-\frac{1.6462+1.2955}{3.5397}
=\frac{5179993}{30780000}>0.16829.
$$

3. [`seSeries`](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/blob/a12943ee69820f720a0f977bab0fc35298652552/Conjectures/Goldbach/Ogp12SieveEven/SeASeries.lean) 给出 $31.35$ 的换算因子，而 $31.35\times0.16829=5.2758915$。下附 `check_margin` 直接证明

$$
|\mathrm{seTarget}(X)|\ge 5.275\,\mathrm{ssS}(X)\,\mathrm{ssBase}(X)/\log X.
$$

这里 `ssBase X = psi 1 * primeIntegral X`。这一步没有调用 `seFinal` 或 `se_finish`。

4. 为排除余项 1，保留换算前的下界，结合 [`sePowSmall`](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/blob/a12943ee69820f720a0f977bab0fc35298652552/Conjectures/Goldbach/Ogp12SieveEven/SeBudget.lean) 即得对每个固定实数 $b<1$ 和 $C>0$，所有充分大的偶数都有至少 $C X^b$ 个不同的合格 $p$。阈值可以依赖 $b,C$。取 $b=0,C=2$ 即得 `nonunit_remainder`，无需给随 $X$ 变化的奇异级数假设统一正下界。

## 构建与依赖

* Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`），Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。逐一比对了锁文件中 9 个依赖的 Git 提交。使用官方缓存解压了 9,117 个依赖文件。项目自身从新克隆的源码构建，未修改仓库文件。
* 首次以 `LEAN_NUM_THREADS=3` 构建时，在 `New.Congruences.FirstOrder.DenominatorBound` 遇到 `std::bad_alloc`。保留已有 722 个项目模块，改用 2 线程续建，该模块通过，最终 `Build completed successfully (20620 jobs).`。逐名比对项目源码与生成的 `.olean`，382 个 Conjectures、495 个 Lib、306 个 New、Main 和 Statements，缺失 0，多出 0。构建有 linter 和模块导入警告。
* `Audit.lean` 的 3 项、下附 `Verify.lean` 的 7 项公理查询均只返回 `[propext, Classical.choice, Quot.sound]`。覆盖主定理、两个筛定理、`New.grh`、`ss_ray`、`seFinal` 及 4 个新增推论。
* 我从主定理出发，遍历编译后声明的类型和证明体中引用的项目常量。可见路径包括 `ssBV → prime_weighted → … → typeIGrh → LFunction_eq_zero_re → New.grh` 和 `ss_ray → ss_zeroFree → ss_hecke`。因此主定理没有外加 GRH 参数，但确实使用仓库内迁移的相关证明。主证明直接使用 `seFinal` 等辅助结果，不能仅从两个命名筛定理的导入关系判断依赖。
* 用 Lean 读取主模块的导入列表，含主模块共 12,310 个模块。逐名比对确认导入了全部 1,185 个项目模块。 **`leanchecker --fresh` 从空环境重放该导入闭包成功**，退出码 0，墙钟用时 3803.4 秒。此检查使用 Lean 自带内核，涵盖导入的 Mathlib 声明，按工具实现跳过 unsafe 和 partial 声明。没有从源码重编 Mathlib，也没有运行第三方内核。

## 有限检查

独立用最小素因子筛，枚举 $2\le X\le10^6$ 的 500,000 个偶数，只有 2 和 4 没有找到满足原陈述的分解。此范围内 $q^{56}\ge X$ 对所有素数自动成立。为单独检查这个条件，另取 $X=3^{56}+1=523347633027360537213511522$，对下面两组候选中的所有素数均试除至整数平方根。

| $p$ | $X-p$ 的六个互异素因子 | 判定 |
|---|---|---|
| $4457=19^2+64^2$ | 5、283、1033、39023、67448677、136031477 | 全部满足 |
| $7213=83^2+18^2$ | 3、7、15551、185099、226945241、38149381 | 仅因 $3^{56}=X-1$ 排除 |

这些有限检查只用于核对陈述和边界。以上复现由 Codex 辅助完成，未逐行人工审读全部解析数论证明，也未核验历史优先权。

## 复现方法

使用项目指定工具链，按锁文件准备依赖后，在仓库根目录运行。Windows PowerShell 下可先设置 `$env:LEAN_NUM_THREADS='2'`。将下列附录文件放在仓库的上一级目录。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean ../Verify.lean
lake env lean --run ../DependencyCheck.lean
lake env leanchecker --fresh --verbose Conjectures.Goldbach.Anon12RoughEven
```

<details>
<summary>Verify.lean</summary>

```lean
import Conjectures.Goldbach.Anon12RoughEven

private theorem residue (a : ℕ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases a % 4 <;> decide

theorem independent_form :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
      ∃ (p l m : ℕ) (S : Finset ℕ),
        p.Prime ∧ l.Prime ∧ p = l^2 + m^2 ∧ p % 4 = 1 ∧
        X = p + ∏ q ∈ S, q ∧ S.card ≤ 6 ∧
        (∀ q ∈ S, Nat.Prime q ∧ X ≤ q^56) ∧
        (X % 4 = 0 → S.Nonempty) := by
  obtain ⟨N,hN⟩ := Conjectures.Goldbach.Anon12RoughEven
  refine ⟨N, ?_⟩
  intro X hX he
  obtain ⟨p,hp,⟨hp',l,m,hl,heq⟩,hr,hs,hc,hq⟩ := hN X hX he
  have hn : p ≠ 2 := by
    have ht := hl.two_le
    nlinarith
  have hmod : p % 4 = 1 := by
    obtain ⟨k,hk⟩ := hp'.odd_of_ne_two hn
    have := residue l
    have hm := residue m
    omega
  have hsum : X = p + ∏ q ∈ (X-p).primeFactors, q := by
    rw [Nat.prod_primeFactors_of_squarefree hs]
    omega
  refine ⟨p,l,m,_,hp',hl,heq,hmod,hsum,?_,?_,?_⟩
  · exact (List.toFinset_card_le _).trans hc
  · exact fun q h => ⟨(Nat.mem_primeFactors.mp h).1,hq q h⟩
  · intro hd
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.prod_empty] at hsum
    omega

#print axioms independent_form
#print axioms New.grh
#print axioms Conjectures.Goldbach.Ogp12SieveShift_aux.ss_ray
#print axioms Conjectures.Goldbach.Ogp12SieveEven_aux.seFinal

open Filter Finset Conjectures.Goldbach.Ogp12SieveEven_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped Classical

-- Recombine the intermediate estimates, without using seFinal or se_finish.
theorem check_margin :
    ∀ᶠ X : ℕ in atTop, Even X →
      5.275 * ssS (X:ℤ) * ssBase X / Real.log X ≤ ((seTarget X).card:ℝ) := by
  filter_upwards [seEarly ssVolume ssBV, seLate ssVolume ss_ray, se_nonsq ssVolume,
    seSeries, ssBase_pos ssVolume, seScale_pos ssVolume, eventually_gt_atTop (1:ℕ),
    ssLog.eventually (eventually_ge_atTop (100000 * Real.log 2))]
    with X hearly hlate hsquare hseries hbase hscale hx hlog
  intro he
  have hl : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hb := se_richert_total hx hlog
  rw [seWeight_split] at hb
  have hgood : 0.16829 * ssScale X X ≤ ((seTarget X).card:ℝ) := by
    refine le_trans ?_ (Nat.cast_le.mpr (card_le_card (seSubset X)))
    linarith only [hscale, (hearly he).1, (hearly he).2, hlate he, hsquare,
      hb, se_richert_count X]
  apply le_trans _ hgood
  rw [div_le_iff₀ hl, ssScale]
  have hpos := (ssRatio_lim (show (X:ℤ) ≠ 0 by omega)).1
  linarith only [mul_le_mul_of_nonneg_right hseries hbase.le, mul_pos hpos hbase]

#print axioms check_margin

-- Keep the unnormalised lower bound to control the exceptional remainder 1.
theorem many_choices {b : ℝ} (hb : b < 1) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, Even X →
      C * (X:ℝ)^b ≤ ((seTarget X).card:ℝ) := by
  filter_upwards [seEarly ssVolume ssBV, seLate ssVolume ss_ray, se_nonsq ssVolume,
    sePowSmall ssVolume hb C (by norm_num : (0:ℝ) < 0.16829),
    seScale_pos ssVolume, eventually_gt_atTop (1:ℕ),
    ssLog.eventually (eventually_ge_atTop (100000 * Real.log 2))]
    with X hearly hlate hsquare hsmall hscale hx hlog
  intro he
  have hp := se_richert_total hx hlog
  rw [seWeight_split] at hp
  refine hsmall.trans (le_trans ?_ (Nat.cast_le.mpr (card_le_card (seSubset X))))
  linarith only [hscale, (hearly he).1, (hearly he).2, hlate he, hsquare,
      hp, se_richert_count X]

theorem nonunit_remainder :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
      ∃ p l m r : ℕ, p.Prime ∧ l.Prime ∧ p = l^2 + m^2 ∧ X = p + r ∧
        1 < r ∧ Squarefree r ∧ r.primeFactorsList.length ≤ 6 ∧
        ∀ q : ℕ, q.Prime → q ∣ r → X ≤ q^56 := by
  apply Filter.eventually_atTop.1
  filter_upwards [many_choices (by norm_num : (0:ℝ) < 1) 2] with X h
  intro he
  have hcard : 1 < (seTarget X).card := by
    have ht := h he
    rw [Real.rpow_zero, mul_one] at ht
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) ht)
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
  have hex : ∃ p ∈ seTarget X, p ≠ X-1 := by
    by_cases h : a = X-1
    · exact ⟨b,hb,fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨p,hp,hne⟩ := hex
  unfold seTarget at hp
  obtain ⟨_,hpp,⟨l,m,hl,heq⟩,hr,hs,hc,hq⟩ := Finset.mem_filter.mp hp
  unfold seN at hr hs hc hq
  refine ⟨p,l,m,X-p,hpp,hl,heq,by omega,by omega,hs,hc,?_⟩
  exact fun q hprime hd => hq q (Nat.mem_primeFactors.mpr ⟨hprime,hd,hr.ne'⟩)

#print axioms many_choices
#print axioms nonunit_remainder
```

</details>

<details>
<summary>DependencyCheck.lean</summary>

```lean
import Lean

open Lean

def project (n : Name) : Bool :=
  [`Conjectures, `Lib, `New, `Main, `Statements].any (·.isPrefixOf n)

def localDecl (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx => project env.header.moduleNames[idx.toNat]!

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Conjectures.Goldbach.Anon12RoughEven
  Lean.withImportModules #[{module := root}] {} fun env => do
    let modules := env.header.moduleNames.filter project
    IO.println s!"Imports (including root): {env.header.moduleNames.size}. Project: {modules.size}."
    IO.FS.writeFile "../imported.txt" (String.intercalate "\n" (modules.toList.map toString))
    let mut parent : Std.HashMap Name Name := {}
    parent := parent.insert root root
    let mut queue := #[root]
    let mut i := 0
    while i < queue.size do
      let n := queue[i]!
      i := i + 1
      let some info := env.find? n | throw <| IO.userError s!"missing {n}"
      for c in info.getUsedConstantsAsSet do
        if localDecl env c && !parent.contains c then
          parent := parent.insert c n
          queue := queue.push c
    IO.println s!"Reachable project declarations: {queue.size}"
    for t in [`New.grh, `Conjectures.Goldbach.Ogp12SieveShift_aux.ss_ray,
              `Conjectures.Goldbach.Ogp12SieveShift_aux.ss_hecke,
              `Conjectures.Goldbach.Ogp12SieveEven_aux.seFinal,
              `Conjectures.Goldbach.Ogp12SieveEven,
              `Conjectures.Goldbach.Ogp12SieveShift] do
      unless parent.contains t do
        IO.println s!"Not reached: {t}"
        continue
      let mut x := t
      let mut chain := [t]
      while x != root do
        x := parent[x]!
        chain := x :: chain
      IO.println <| String.intercalate " -> " (chain.map toString)
```

</details>

<details>
<summary>finite.py</summary>

```python
"""Independent bounded check of the README predicate, using integer arithmetic."""
from math import isqrt, prod
from collections import Counter
from hashlib import sha256
from struct import pack

M = 1_000_000
spf = list(range(M+1))
for k in range(2, isqrt(M)+1):
    if spf[k] == k:
        for j in range(k*k,M+1,k):
            if spf[j] == j:
                spf[j] = k

fi = {}
for ell in range(2,isqrt(M)+1):
    if spf[ell]!=ell:
        continue
    for m in range(isqrt(M-ell**2)+1):
        p = ell**2 + m**2
        if spf[p]==p:
            fi.setdefault(p,(ell,m))
primes=sorted(fi)
missing=[]
counts=Counter()
digest=sha256()
for x in range(2,M+1,2):
    for p in primes:
        if p>=x:
            break
        r=x-p
        factors=[]
        a=r
        while a>1:
            q=spf[a]
            if q**56<x or q in factors or len(factors)==6:
                break
            factors.append(q)
            a//=q
        if a!=1:
            continue
        ell,m=fi[p]
        assert p%4==1 and p==ell**2+m**2 and p+prod(factors)==x
        assert len(set(factors))==len(factors)<=6 and all(spf[q]==q and q**56>=x for q in factors)
        counts[len(factors)]+=1
        digest.update(pack('<5I',x,p,ell,m,r))
        break
    else:
        missing.append(x)
        continue
    if p>=x:
        missing.append(x)
print('FI primes',len(fi),'missing',missing,'counts',sorted(counts.items()),'SHA256',digest.hexdigest())
assert sum(counts.values())+len(missing)==M//2
```

</details>

<details>
<summary>boundary.py</summary>

```python
"""Check two candidate representations at the first even integer above 3**56."""
from math import isqrt, prod

X = 3**56 + 1

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def check(l, m, S):
    p = l*l + m*m
    assert X % 2 == 0 and prime(l) and prime(p)
    assert p + prod(S) == X
    assert len(S) == len(set(S)) == 6 and all(map(prime,S))
    rejected = [q for q in S if q**56 < X]
    print(X, p, l, m, S, 'excluded primes:', rejected)
    return rejected

assert check(19,64,[5,283,1033,39023,67448677,136031477]) == []
assert check(83,18,[3,7,15551,185099,226945241,38149381]) == [3]
```

</details>