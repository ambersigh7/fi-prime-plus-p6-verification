import Conjectures.Goldbach.Anon12RoughEven

/- SPDX-License-Identifier: Apache-2.0
   This file modifies and extends code from OurGoldbachProofs/fi-prime-plus-p6
   a12943ee69820f720a0f977bab0fc35298652552, Conjectures/Goldbach/{Ogp12SieveEven,
   Ogp12SieveShift}. Original source modules are marked below.
   The linear-sieve and switched-penalty arguments follow the upstream adaptation
   of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin (1.16), commit c2efbcab55bc9a58e7d257318d7dfa0e8a12113e.
   Changes: cutoff 9/239, transition 0.0786, weight endpoint 0.272,
   explicit integral certificates and switched denominator 0.42467-t.
   See Families239.lean for disjoint representations. -/
namespace Rough239
open Conjectures.Goldbach Conjectures.Goldbach.Ogp12SieveEven_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset Filter Topology Ogp12ErdosTotal_aux SComp ChenMertens
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000


-- Adapted from SsRough.lean
def vssWeight (X q : ℕ) := 1 - ssT X q / 0.272

-- Adapted from SsRough.lean
lemma vssWeight_mem {X q : ℕ} {a b : ℝ} (hx : 1 < X) (hq : q ∈ ssBlock X a b)
    (ha : 0 ≤ a) (hb : b ≤ 0.272) : vssWeight X q ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := ssT_range hx hq
  unfold vssWeight
  exact ⟨sub_nonneg.mpr ((div_le_one (by norm_num : (0:ℝ)<0.272)).mpr (h2.le.trans hb)),
    sub_le_self _ (div_nonneg (ha.trans h1) (by norm_num))⟩

-- Adapted from SsBasis.lean
def vssY (X : ℕ) := (X:ℝ)^(0.272:ℝ)

-- Adapted from SeRough.lean
def vsePenalty (X : ℕ) (I : Finset ℕ) (a b : ℝ) :=
  ∑ q ∈ ssBlock X a b, vssWeight X q * (seFiber X I q).card

-- Adapted from SeRough.lean
lemma vseSwap (X : ℕ) (I : Finset ℕ) (a b : ℝ) :
    vsePenalty X I a b =
      ∑ p ∈ I, ∑ q ∈ ssBlock X a b with q ∣ seN X p, vssWeight X q := by
  unfold vsePenalty seFiber
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/- Two elementary integrals. The signs of the second logarithm are
   opposite in the two branches. All log bounds below use rational sums. -/
def kernel (k g t : ℝ) := (1-t/0.272) * (k/(g-t))

lemma kernel_cont {a b k g : ℝ} (h : b < g) :
    ContinuousOn (kernel k g) (Set.Icc a b) := by
  unfold kernel
  exact (show ContinuousOn (fun t : ℝ => 1-t/0.272) (Set.Icc a b) by fun_prop).mul
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun _ ht => (sub_pos.mpr (ht.2.trans_lt h)).ne'))

lemma kernel_int {a b k g : ℝ} (ha : 0 < a) (hb : a < b) (hg : b < g) :
    (∫ t in a..b, kernel k g t / t) =
      k/g * Real.log (b/a) + (k/g-k/0.272) * Real.log ((g-a)/(g-b)) := by
  have hg0 := ha.trans (hb.trans hg)
  have h1 := ss_cont_int ha hb (continuousOn_const (c:=k/g))
  have h2 : IntervalIntegrable (fun t => (k/g-k/0.272)/(g-t)) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hb.le
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun _ ht => (sub_pos.mpr (ht.2.trans_lt hg)).ne'))
  calc
    _ = ∫ t in a..b, (k/g)/t + (k/g-k/0.272)/(g-t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hb.le] at ht
      have ht0 := ha.trans_le ht.1
      have hgt := sub_pos.mpr (ht.2.trans_lt hg)
      unfold kernel
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add h1 h2]
      have eq : (∫ t in a..b, (k/g-k/0.272)/(g-t)) =
          ∫ t in (g-b)..(g-a), (k/g-k/0.272)/t :=
        intervalIntegral.integral_comp_sub_left (fun t => (k/g-k/0.272)/t) g
      rw [eq,ss_int_const ha hb,ss_int_const (sub_pos.mpr hg) (by linarith : g-b < g-a),
        Real.log_div (ha.trans hb).ne' ha.ne',
        Real.log_div (sub_pos.mpr (hb.trans hg)).ne' (sub_pos.mpr hg).ne']

lemma logLower {x l : ℝ} {n : ℕ} (hx : 0 ≤ x) (hx' : x < 1)
    (h : l/2 ≤ ∑ i ∈ range n, x ^ (2*i+1) / (2*(i:ℝ)+1)) :
    l ≤ Real.log ((1+x)/(1-x)) := by
  linarith only [h, Real.sum_range_le_log_div hx hx' n]

lemma f_bottom : 0.90282 ≤ sievef (239/72) := by
  have hlog : (0.841327:ℝ) ≤ Real.log (239/72-1) := by
    rw [show (239/72-1:ℝ) = (1+95/239)/(1-95/239) by norm_num]
    apply logLower (n:=9) (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  rw [sievef_Icc_two_four (by norm_num) (by norm_num), sieveConst,
    div_mul_eq_mul_div, div_right_comm, le_div_iff₀ (by linarith [ss_buchstab.1])]
  linarith only [hlog,ss_buchstab.2]

lemma early_int :
    (∫ t in (9/239:ℝ)..0.0786, kernel 0.134149 (1/8) t / t) < 1.156590 := by
  rw [kernel_int (by norm_num) (by norm_num) (by norm_num)]
  have h1 : Real.log (0.0786/(9/239)) < 0.735856 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.735856) 11)
    norm_num [sum_range_succ,Nat.factorial]
  have h2 : Real.log ((1/8-9/239)/(1/8-0.0786)) < 0.632545 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.632545) 11)
    norm_num [sum_range_succ,Nat.factorial]
  norm_num at h1 h2 ⊢
  linarith only [h1,h2]

lemma late_int :
    (∫ t in (0.0786:ℝ)..0.272, kernel 1.00030 0.42467 t / t) < 1.84221 := by
  rw [kernel_int (by norm_num) (by norm_num) (by norm_num)]
  have h1 : Real.log (0.272/0.0786) < 1.241431 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.241431) 13)
    norm_num [sum_range_succ,Nat.factorial]
  have h2 : 0.818362 ≤ Real.log ((0.42467-0.0786)/(0.42467-0.272)) := by
    rw [show ((0.42467-0.0786)/(0.42467-0.272):ℝ) = (1+9670/24937)/(1-9670/24937) by norm_num]
    apply logLower (n:=9) (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  norm_num at h1 h2 ⊢
  linarith only [h1,h2]

lemma prime_kernel {a b g k B : ℝ} (ha : 0 < a) (hab : a < b) (hg : b < g)
    (hy : b ≤ 0.272) (hk : 0 < k)
    (hi : (∫ t in a..b, kernel k g t / t) < B) :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X a b, ssG X q * kernel k g (ssT X q)) ≤ 1.00001 * B := by
  have hp := ss_prime_sum ha hab (kernel k g) (kernel_cont hg) (by norm_num : (1:ℤ) ≠ 0)
  filter_upwards [hp.eventually (gt_mem_nhds hi),eventually_gt_atTop 1,
    (ssPower ha).eventually (eventually_ge_atTop 100000000)] with X h hx he
  refine le_trans (se_compare_sum (a:=a) (b:=b) he _ ?_) (mul_le_mul_of_nonneg_left h.le (by norm_num))
  intro q hq
  have ht := (ssT_range hx hq).2
  exact mul_nonneg (vssWeight_mem hx hq ha.le hy).1
    (div_nonneg hk.le (sub_pos.mpr (ht.trans hg)).le)


lemma F_bound {t : ℝ} (h : 9/239 ≤ t) (h' : t < 0.0786) :
    sieveF ((1/8-t)*(239/9)) + 0.00002 ≤ 0.134149/(1/8-t) := by
  rw [sieveF_Icc_one_three (by linarith) (by linarith)]
  have h0 : 0 < 1/8-t := by linarith
  have hc : sieveConst ≤ 3.5623 := by
    rw [sieveConst,div_le_iff₀ (by linarith [ss_buchstab.1])]
    linarith only [ss_buchstab.1]
  have hu : 1/8-t ≤ 0.1 := by linarith
  generalize 1/8-t = u at h0 hu ⊢
  field_simp
  linarith

lemma early_sum :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X (9/239) 0.0786,
      ssG X q * (vssWeight X q * (sieveF ((1/8 - ssT X q)*(239/9)) + 0.00002))) ≤ 1.156603 := by
  filter_upwards [prime_kernel (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) early_int,eventually_gt_atTop 1] with X h hx
  refine le_trans (sum_le_sum ?_) (h.trans (by norm_num))
  intro q hq
  have ht := ssT_range hx hq
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F_bound ht.1 ht.2)
    (vssWeight_mem hx hq (by norm_num) (by norm_num)).1) (ssG_mem X (ssBlock_mem.mp hq).1).1

lemma late_sum :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X 0.0786 0.272,
      ssG X q * (vssWeight X q * (1.00030/(0.42467-ssT X q)))) ≤ 1.84223 := by
  filter_upwards [prime_kernel (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) late_int] with X h
  exact h.trans (by norm_num)

open Ogp12FiPrimes_aux (primeIntegral)

-- Adapted from SsBasis.lean
def vssZ (X : ℕ) := (X:ℝ)^(9/239:ℝ)
def vssW (X : ℕ) := (X:ℝ)^(0.0786:ℝ)
def vssScale (c : ℤ) (X : ℕ) := ssBase X * ssV c (vssZ X)

-- Adapted from SsBasis.lean
lemma vssZ_top : Tendsto vssZ atTop atTop := ssPower (by norm_num : (0:ℝ) < 9/239)

-- Adapted from SeRough.lean
lemma vseScale_pos (h : SsVolume) : ∀ᶠ X : ℕ in atTop, 0 < vssScale X X :=
  (ssBase_pos h).mono fun X hx => mul_pos hx (ssV_pos X _)

def vseRough (X : ℕ) :=
  (seA X).filter fun p => ∀ q ∈ ssPr (vssZ X), ¬q ∣ seN X p

lemma vseRough_mem {X p : ℕ} : p ∈ vseRough X ↔ p ∈ seA X ∧
    ∀ q ∈ (seN X p).primeFactors, vssZ X ≤ (q:ℝ) := by
  rw [vseRough,mem_filter]
  refine and_congr_right fun hp => ?_
  constructor
  · intro h q hq
    exact le_of_not_gt fun hl => h q (mem_ssPr.mpr ⟨Nat.prime_of_mem_primeFactors hq,hl⟩)
      (Nat.dvd_of_mem_primeFactors hq)
  · intro h q hq hd
    obtain ⟨h1,h2⟩ := mem_ssPr.mp hq
    exact h2.not_ge (h q (Nat.mem_primeFactors.mpr ⟨h1,hd,(seN_pos hp).ne'⟩))

-- Adapted from SeRough.lean
lemma vseWeight_split (X : ℕ) (I : Finset ℕ) :
    vsePenalty X I (9/239) 0.272 =
      vsePenalty X I (9/239) 0.0786 + vsePenalty X I 0.0786 0.272 := by
  have h : ssBlock X (9/239) 0.272 =
      ssBlock X (9/239) 0.0786 ∪ ssBlock X 0.0786 0.272 := by
    by_cases hx : X = 0
    · ext q
      simp [ssBlock_mem, hx, Real.zero_rpow (by norm_num : (0.272:ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (0.0786:ℝ) ≠ 0)]
    have h1 : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
    have h2 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (9/239:ℝ) ≤ 0.0786)
    have h3 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.0786:ℝ) ≤ 0.272)
    ext q
    rw [mem_union,ssBlock_mem,ssBlock_mem,ssBlock_mem]
    constructor
    · rintro ⟨hp,hl,hu⟩
      rcases lt_or_ge (q:ℝ) ((X:ℝ)^(0.0786:ℝ)) with hh | hh
      · exact Or.inl ⟨hp,hl,hh⟩
      · exact Or.inr ⟨hp,hh,hu⟩
    · rintro (⟨hp,hl,hu⟩|⟨hp,hl,hu⟩)
      · exact ⟨hp,hl,hu.trans_le h3⟩
      · exact ⟨hp,h2.trans hl,hu⟩
  have h' : Disjoint (ssBlock X (9/239) 0.0786) (ssBlock X 0.0786 0.272) :=
    disjoint_left.mpr fun q hq hq' => (ssBlock_mem.mp hq').2.1.not_gt (ssBlock_mem.mp hq).2.2
  unfold vsePenalty
  rw [h, sum_union h']

-- Adapted from SeRough.lean
lemma vseBlock_rough {X p : ℕ} (hp : p ∈ vseRough X) :
    (ssBlock X (9/239) 0.272).filter (fun q => q ∣ seN X p) =
      (seN X p).primeFactors.filter (fun q : ℕ => (q:ℝ) < vssY X) := by
  ext q
  rw [mem_filter,mem_filter,ssBlock_mem]
  constructor
  · rintro ⟨⟨hq,_,hu⟩,hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,(seN_pos (vseRough_mem.mp hp).1).ne'⟩,hu⟩
  · rintro ⟨hh,hu⟩
    exact ⟨⟨Nat.prime_of_mem_primeFactors hh,(vseRough_mem.mp hp).2 q hh,hu⟩,
      Nat.dvd_of_mem_primeFactors hh⟩

-- Adapted from SeBudget.lean
lemma vseV_lower : ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
    d < Real.log X * ssV X (vssZ X) := by
  let B := (1 + seMert / Real.log 2) / Real.log 2
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hm : 0 < seMert := zero_lt_one.trans_le seMert_ge
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1 / B / 2, by positivity, ?_⟩
  filter_upwards [vssZ_top.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1]
    with X hz hx
  have hz' : vssZ X ≤ X := by
    unfold vssZ
    exact Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hx.le) (by norm_num)
  have hsub (p) (hp : p ∈ ssPr (vssZ X)) := mem_ssPr.mp hp
  have h := seMert_bound X (fun p hp => (hsub p hp).1) 2 X le_rfl (hz.trans hz')
  rw [filter_true_of_mem (fun p hp =>
    ⟨by exact_mod_cast (hsub p hp).1.two_le, (hsub p hp).2.le.trans hz'⟩),
    prod_inv_distrib] at h
  have hv := ssV_pos (X:ℤ) (vssZ X)
  have hi : (ssV X (vssZ X))⁻¹ ≤ Real.log X * B := h.trans_eq (by unfold B; ring)
  have hd : 1 / B ≤ Real.log X * ssV X (vssZ X) := by
    rw [div_le_iff₀ hB]
    have ht := mul_le_mul_of_nonneg_right hi hv.le
    rw [inv_mul_cancel₀ hv.ne'] at ht
    exact ht.trans_eq (by ring)
  exact (half_lt_self (by positivity : 0 < 1 / B)).trans_le hd

lemma vseBudget_le (h : SsVolume) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * ssBudget X ≤ ε * vssScale X X := by
  obtain ⟨d,hd,hd'⟩ := vseV_lower
  let b := psi 1 * (Real.pi / 2)
  have hb : 0 < b := by have := psi_one.1; unfold b; positivity
  filter_upwards [ssRawBound h,ssBase_pos h,hd',
    ssLog.eventually (eventually_ge_atTop (C * 1.00001 / (ε*d*b))), ssLog.eventually
      (eventually_gt_atTop 0)] with X hX hbX hv hl hl0
  change d < Real.log X * ssV X (vssZ X) at hv
  change b * X ≤ _ at hX
  rw [div_le_iff₀ (by positivity)] at hl
  have hh := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg X : (0:ℝ) ≤ X)
  have hi := mul_le_mul_of_nonneg_left hX (show 0 ≤ Real.log X * ε * d by positivity)
  have hj := mul_le_mul_of_nonneg_right hv.le
    (show 0 ≤ Real.log X * ε * 1.00001 * ssBase X * Real.log X ^ 2 by positivity)
  rw [ssBudget, ← mul_div_assoc, div_le_iff₀ (by positivity), vssScale]
  linarith only [hh,hi,hj]

lemma vsePowSmall (h : SsVolume)
    {b : ℝ} (hb : b < 1) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^b ≤ ε * vssScale X X := by
  filter_upwards [ssSave hb C,vseBudget_le h 1 he] with X h1 h2
  rw [one_mul] at h2
  exact h1.trans h2

lemma vseTail_small (h : SsVolume) (hb : SsBV)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/8) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Even X → seTail X ((X:ℝ)^θ) ≤ ε * vssScale X X := by
  obtain ⟨K,_,hk⟩ := hb θ hθ hθ'
  filter_upwards [hk,vseBudget_le h K he,eventually_gt_atTop 2] with X h1 h2 hx
  intro hev
  refine le_trans ?_ h2
  rw [ssBudget,← mul_div_assoc]
  refine le_trans ?_ (h1 (ssRes X))
  exact sum_le_sum fun d hd => le_of_eq (by rw [seE_eq hx hev (mem_Icc.mp hd).1])

-- Adapted from SeLinear.lean
lemma vseR_le (X : ℕ) (he : Even (X:ℤ)) (D : ℝ) :
    ssR (seA X) (fun _ => 1) (seN X) (ssG X) (ssPr (vssZ X)) (ssBase X) D ≤ seTail X D := by
  unfold ssR seTail
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun d : ℕ => Squarefree d ∧ d.primeFactors ⊆ ssPr (vssZ X)) (Icc 1 ⌊D⌋₊)) (fun d _ _ =>
    mul_nonneg (ssTau_nn d) (abs_nonneg _)))
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hm,hs,_⟩ := mem_filter.mp hd
  rw [ssG_prod he hs, sum_const, nsmul_eq_mul, mul_one]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_tau (mem_Icc.mp hm).1)

-- Adapted from SeLinear.lean
set_option maxHeartbeats 600000 in
lemma vseR_q (X : ℕ) (he : Even (X:ℤ)) (D : ℝ) {q : ℕ} (hq : q.Prime)
    (hz : vssZ X ≤ (q:ℝ)) :
    ssR (seFiber X (seA X) q) (fun _ => 1) (seN X) (ssG X) (ssPr (vssZ X))
      (ssBase X * ssG X q) (D / q) ≤ seErrQ X q D := by
  let S := (Icc 1 ⌊D/q⌋₊).filter (fun d : ℕ => Squarefree d ∧ d.primeFactors ⊆ ssPr (vssZ X))
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hsub : S.image (fun d => q*d) ⊆ (Icc 1 ⌊D⌋₊).filter (fun m => q ∣ m) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hle : (d:ℝ) ≤ D/q := (Nat.le_floor_iff' (by omega : d ≠ 0)).mp hd2
    rw [le_div_iff₀ hq0, mul_comm] at hle
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq.pos hd1,
      Nat.le_floor (by push_cast; exact hle)⟩,dvd_mul_right _ _⟩
  unfold seErrQ
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]
  refine sum_le_sum fun d hd => le_of_eq ?_
  obtain ⟨hm,hs,hss⟩ := mem_filter.mp hd
  have hcop : q.Coprime d := hq.coprime_iff_not_dvd.mpr fun h =>
    hz.not_gt (mem_ssPr.mp (hss (Nat.mem_primeFactors.mpr ⟨hq,h,hs.ne_zero⟩))).2
  have heq : ((seFiber X (seA X) q).filter (fun p => d ∣ seN X p)) =
      ((seA X).filter (fun p => q*d ∣ seN X p)) := by
    ext p
    simp only [seFiber,mem_filter]
    exact ⟨fun ⟨⟨h1,h2⟩,h3⟩ => ⟨h1,hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩,fun ⟨h1,h2⟩ =>
      ⟨⟨h1,(dvd_mul_right _ _).trans h2⟩,(dvd_mul_left _ _).trans h2⟩⟩
  have hs' := (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree,hs⟩
  have hprod : (∏ p ∈ (q*d).primeFactors, ssG X p) = ssG X q * ∏ p ∈ d.primeFactors, ssG X p := by
    rw [Nat.primeFactors_mul hq.ne_zero hs.ne_zero,hq.primeFactors, singleton_union, prod_insert]
    intro h
    exact (hq.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
  rw [heq, sum_const, nsmul_eq_mul, mul_one, seE, ← ssG_prod he hs', hprod, mul_assoc]

lemma vseLinear :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ℕ) (D : ℝ), Even X → 2 ≤ vssZ X → 0 < ssBase X →
      vssZ X ≤ D →
      vssScale X X * (sievef (Real.log D / Real.log (vssZ X)) -
        ssAErr D C * sieveHMinus (Real.log D / Real.log (vssZ X))) -
        seTail X D ≤ (vseRough X).card ∧
      ∀ q : ℕ, q.Prime → vssZ X ≤ (q:ℝ) → vssZ X ≤ D/q →
      ((seFiber X (vseRough X) q).card:ℝ) ≤
        vssScale X X * ssG X q * (sieveF (Real.log (D/q) / Real.log (vssZ X)) +
          ssAErr (D/q) C * sieveHPlus (Real.log (D/q) / Real.log (vssZ X))) +
        seErrQ X q D := by
  obtain ⟨C,hC,h⟩ := ss_linear_sieve seMert seMert_ge
  refine ⟨C,hC,?_⟩
  intro X D hev hz hb hd
  have he : Even (X:ℤ) := by exact_mod_cast hev
  have hp (p) (hp : p ∈ ssPr (vssZ X)) : Nat.Prime p ∧ (p:ℝ) ≤ vssZ X :=
    ⟨(mem_ssPr.mp hp).1,(mem_ssPr.mp hp).2.le⟩
  have hg (p) (hh : p ∈ ssPr (vssZ X)) := ssG_mem X (hp p hh).1
  have hm := seMert_bound X (P := ssPr (vssZ X)) (fun p hh => (hp p hh).1)
  constructor
  · have h1 := (h (seA X) (fun _ => 1) (seN X) (ssG X) (ssPr (vssZ X))
        (ssBase X) D (vssZ X) (by intros; norm_num) hb.le hz hd hp hg hm).2
    rw [sum_const, nsmul_eq_mul, mul_one] at h1
    exact (sub_le_sub le_rfl (vseR_le X he D)).trans h1
  intro q hq hqz hqd
  have h2 := (h (seFiber X (seA X) q) (fun _ => 1) (seN X) (ssG X) (ssPr (vssZ X))
      (ssBase X * ssG X q) (D/q) (vssZ X) (by intros; norm_num)
      (mul_nonneg hb.le (ssG_mem X hq).1) hz hqd hp hg hm).1
  have hh : ((seFiber X (seA X) q).filter (fun p => ∀ r ∈ ssPr (vssZ X), ¬r ∣ seN X p)) =
      seFiber X (vseRough X) q := by
    ext p
    simp only [seFiber, vseRough, mem_filter]
    tauto
  rw [hh, sum_const, nsmul_eq_mul, mul_one, mul_right_comm (ssBase X) (ssG X q)] at h2
  exact h2.trans (add_le_add le_rfl (vseR_q X he D hq hqz))

-- Adapted from SsLevel.lean
lemma vssChoose : ∃ θ : ℝ, 0.124 ≤ θ ∧ θ < 1/8 ∧
    0.90280 ≤ sievef (θ*(239/9)) ∧ ∀ t ∈ Set.Icc (9/239:ℝ) 0.0786,
      sieveF ((θ-t)*(239/9)) ≤ sieveF ((1/8-t)*(239/9)) + 0.00001 := by
  have hf := sievef_continuousOn.mono (show Set.Icc (1:ℝ) (239/72) ⊆ Set.Ici 1 from fun _ hx => hx.1)
  have hF := sieveF_continuousOn.mono (show Set.Icc (1:ℝ) (239/72) ⊆ Set.Ici 1 from fun _ hx => hx.1)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) 0.00001 (by norm_num)
  obtain ⟨γ,hγ,hg⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) 0.00001 (by norm_num)
  simp_rw [Real.dist_eq] at hd hg
  let w := min 0.01 (min δ γ)
  let θ := ((239/72)-w)/(239/9)
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 0.01 := min_le_left _ _
  have hd' : w ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hg' : w ≤ γ := (min_le_right _ _).trans (min_le_right _ _)
  have hθ : 0.124 ≤ θ := by unfold θ; linarith
  have hθ' : θ < 1/8 := by unfold θ; linarith
  have hdiff : θ * (239/9) = (239/72)-w := by unfold θ; ring
  refine ⟨θ,hθ,hθ',?_,?_⟩
  · have h := hd (239/72) ⟨by norm_num,le_rfl⟩ (θ*(239/9)) ⟨by linarith,by linarith⟩
      (abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [f_bottom,(abs_le.mp h).2]
  · intro t ht
    obtain ⟨ht1,ht2⟩ := ht
    have h := hg ((θ-t)*(239/9)) ⟨by linarith,by linarith⟩ ((1/8-t)*(239/9)) ⟨by linarith,by linarith⟩
      (abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [(abs_le.mp h).2]

lemma vssLogRatio {X : ℕ} (hx : 1 < X) {θ : ℝ} :
    Real.log ((X:ℝ)^θ) / Real.log (vssZ X) = θ * (239/9) := by
  have h0 : 0 < (X:ℝ) := by positivity
  have hl : 0 < Real.log X := Real.log_pos (Nat.one_lt_cast.mpr hx)
  rw [vssZ, Real.log_rpow h0, Real.log_rpow h0]
  field_simp

lemma vssLogRatioQ {X q : ℕ} (hx : 1 < X) (hq : q.Prime) {θ : ℝ} :
    Real.log ((X:ℝ)^θ / q) / Real.log (vssZ X) = (θ - ssT X q) * (239/9) := by
  have h0 : 0 < (X:ℝ) := by positivity
  have h1 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.pos
  have hl : 0 < Real.log X := Real.log_pos (Nat.one_lt_cast.mpr hx)
  rw [vssZ,Real.log_div (by positivity) h1.ne', Real.log_rpow h0, Real.log_rpow h0, ssT]
  field_simp

lemma vssLevelQ {X q : ℕ} (hx : 1 < X) {θ : ℝ} (ht : 0.124 ≤ θ)
    (hq : q ∈ ssBlock X (9/239) 0.0786) :
    vssZ X ≤ (X:ℝ)^θ / q := by
  obtain ⟨hp,_,hu⟩ := ssBlock_mem.mp hq
  have hx0 : 0 < (X:ℝ) := by positivity
  have hx1 : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr hx.le
  rw [le_div_iff₀ (Nat.cast_pos.mpr hp.pos : 0 < (q:ℝ))]
  refine (mul_le_mul_of_nonneg_left hu.le (by unfold vssZ; positivity)).trans ?_
  rw [vssZ, ← Real.rpow_add hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

lemma vssLevelTiny (C : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℝ, vssZ X ≤ D →
    C * (Real.log D)^(-(1/10:ℝ)) * sieveHPlus (Real.log D / Real.log (vssZ X)) ≤ 0.00001 ∧
    C * (Real.log D)^(-(1/10:ℝ)) * sieveHMinus (Real.log D / Real.log (vssZ X)) ≤ 0.00001 := by
  have hC : 0 < C := by linarith
  have hg (v : ℝ) : ∀ᶠ X : ℕ in atTop,
      C * (Real.log (vssZ X))^(-(1/10:ℝ)) * v < 0.00001 := by
    have ht := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/10)).comp
      (Real.tendsto_log_atTop.comp vssZ_top)).const_mul C).mul_const v
    rw [mul_zero,zero_mul] at ht
    exact (tendsto_order.mp ht).2 _ (by norm_num)
  filter_upwards [hg (sieveHPlus 1),hg (sieveHMinus 1),vssZ_top.eventually (eventually_gt_atTop 1)]
    with X hp hm hz
  intro D hd
  have h1 := Real.log_pos hz
  have h2 := Real.log_le_log (by linarith) hd
  have h3 := h1.trans_le h2
  have hs : 1 ≤ Real.log D / Real.log (vssZ X) := (one_le_div h1).mpr h2
  have h4 : (Real.log D)^(-(1/10:ℝ)) ≤ (Real.log (vssZ X))^(-(1/10:ℝ)) := by
    rw [Real.rpow_neg h3.le, Real.rpow_neg h1.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow h1.le h2 (by norm_num))
  constructor
  · refine le_trans ?_ hp.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left h4 hC.le)
      (sieveHPlus_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs)
        (sieveHPlus_pos hs).le (by positivity)
  · refine le_trans ?_ hm.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left h4 hC.le)
      (sieveHMinus_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs)
        (sieveHMinus_pos _).le (by positivity)

-- Adapted from SeEarly.lean
set_option maxHeartbeats 700000 in
lemma vseEarlyQ {X q : ℕ} {θ C : ℝ} (hx : 1 < X) (ht : 0.124 ≤ θ)
    (hs : 0 < vssScale X X)
    (hf : ∀ t ∈ Set.Icc (9/239:ℝ) 0.0786,
      sieveF ((θ-t)*(239/9)) ≤ sieveF ((1/8-t)*(239/9)) + 0.00001)
    (he : ∀ D : ℝ, vssZ X ≤ D →
      ssAErr D C * sieveHPlus (Real.log D / Real.log (vssZ X)) ≤ 0.00001)
    (hq : q ∈ ssBlock X (9/239) 0.0786)
    (hl : ((seFiber X (vseRough X) q).card:ℝ) ≤
      vssScale X X * ssG X q * (sieveF (Real.log ((X:ℝ)^θ/q) / Real.log (vssZ X)) +
      ssAErr ((X:ℝ)^θ/q) C * sieveHPlus (Real.log ((X:ℝ)^θ/q) / Real.log (vssZ X))) +
      seErrQ X q ((X:ℝ)^θ)) :
    vssWeight X q * (seFiber X (vseRough X) q).card ≤
      vssScale X X * (ssG X q * (vssWeight X q *
      (sieveF ((1/8 - ssT X q)*(239/9)) + 0.00002))) + seErrQ X q ((X:ℝ)^θ) := by
  obtain ⟨h1,h2⟩ := vssWeight_mem hx hq (by norm_num) (by norm_num)
  have hh := ssT_range hx hq
  have hp := (ssBlock_mem.mp hq).1
  have he' := he _ (vssLevelQ hx ht hq)
  rw [vssLogRatioQ hx hp] at hl he'
  have hb := hf (ssT X q) ⟨hh.1,hh.2.le⟩
  have hm := mul_le_mul_of_nonneg_left hl h1
  rw [mul_add] at hm
  refine hm.trans (add_le_add ?_ (mul_le_of_le_one_left (seErrQ_nn _ _ _) h2))
  rw [← mul_assoc (vssScale X X), ← mul_assoc (vssScale X X * ssG X q)]
  rw [← mul_assoc, mul_comm (vssWeight X q)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hb,he'])
    (mul_nonneg (mul_nonneg hs.le (ssG_mem X hp).1) h1)

set_option maxHeartbeats 1000000 in
lemma vseEarly (h : SsVolume) (hb : SsBV) :
    ∀ᶠ X : ℕ in atTop, Even X →
      0.90276 * vssScale X X ≤ ((vseRough X).card:ℝ) ∧
      vsePenalty X (vseRough X) (9/239) 0.0786 ≤ 1.15663 * vssScale X X := by
  obtain ⟨θ,ht,hu,hf,hF⟩ := vssChoose
  obtain ⟨C,hC,hlin⟩ := vseLinear
  have hθ : 0 ≤ θ := by linarith
  filter_upwards [eventually_gt_atTop 1,vssZ_top.eventually (eventually_ge_atTop 2),
    ssBase_pos h,vseScale_pos h,vssLevelTiny C hC,
    vseTail_small h hb hθ hu (by norm_num : (0:ℝ) < 0.00002),early_sum]
    with X hx hz hbase hs htiny herr hsum
  intro he
  specialize herr he
  have hd : vssZ X ≤ (X:ℝ)^θ := Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hx.le) (by linarith : (9/239:ℝ) ≤ θ)
  obtain ⟨hl,hr⟩ := hlin X _ he hz hbase hd
  constructor
  · have hL := (htiny _ hd).2
    rw [vssLogRatio hx] at hl hL
    unfold ssAErr at hl
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub hf hL) hs.le
    linarith only [hl,hh,herr,hs]
  · have hq (q) (hq : q ∈ ssBlock X (9/239) 0.0786) := vseEarlyQ hx ht hs hF
      (fun D hD => (htiny D hD).1) hq
      (hr q (ssBlock_mem.mp hq).1 (ssBlock_mem.mp hq).2.1 (vssLevelQ hx ht hq))
    unfold vsePenalty
    refine le_trans (sum_le_sum hq) ?_
    rw [sum_add_distrib, ← mul_sum]
    have hE := (seErrQ_sum X ((X:ℝ)^θ) (ssBlock X (9/239) 0.0786)).trans herr
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum hs.le) hE) ?_
    linarith

-- Adapted from SsPBound.lean
def vgap (t : ℝ) := 0.42467-t

lemma vt_range {X q : ℕ} (hx : (1:ℝ) < X) (hq : q.Prime)
    (hl : vssW X ≤ q) (hu : (q:ℝ) < vssY X) :
    Real.log q / Real.log X ∈ Set.Icc (0.0786:ℝ) 0.272 := by
  have hx' : (0:ℝ) < X := by linarith
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hl' := Real.log_le_log (Real.rpow_pos_of_pos hx' _) hl
  have hu' := Real.log_le_log hq' hu.le
  unfold vssY at hu'
  rw [Real.log_rpow hx'] at hl' hu'
  exact ⟨(le_div_iff₀ (Real.log_pos hx)).mpr hl',(div_le_iff₀ (Real.log_pos hx)).mpr hu'⟩

lemma vwidth_bounds {t : ℝ} (ht : t ∈ Set.Icc (0.0786:ℝ) 0.272) :
    0.1 ≤ width t ∧ width t ≤ 0.30 ∧ 0.13 ≤ vgap t := by
  obtain ⟨hl,hu⟩ := ht
  unfold width vgap
  constructor
  · linarith
  constructor <;> linarith

-- Adapted from SePFixed.lean
lemma vseCutWidth :
    ∀ᶠ X : ℕ in atTop, ∀ c : ℤ, ∀ t ∈ Set.Icc (0.0786:ℝ) 0.272, ∀ U : ℕ,
      (X:ℝ)^(width t) < (U:ℝ)+1 →
      vssZ X ≤ (U:ℝ)+1 ∧ 0 < cut c (vssZ X) U ∧
        vgap t * Real.log X ≤ 2*1.00007*cut c (vssZ X) U := by
  obtain ⟨C,_,hb⟩ := seG_log_bound
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually
    (eventually_ge_atTop (2000000*(C+ssDenomError)))] with X hx hl
  intro c t ht U hu
  obtain ⟨ht',_,hg⟩ := vwidth_bounds ht
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx' : (0:ℝ) < X := by linarith
  have hxL := Real.log_pos hx1
  have hzu : vssZ X ≤ (U:ℝ)+1 :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (show 9/239 ≤ width t by linarith)).trans hu.le
  have hs := hb c (vssZ X) (Real.one_le_rpow hx1.le (by norm_num : (0:ℝ) ≤ 9/239))
    (ssPr (vssZ X)) (fun p hp => ⟨(mem_ssPr.mp hp).1,(mem_ssPr.mp hp).2.le⟩)
  unfold vssZ at hs
  rw [Real.log_rpow hx'] at hs
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx' _) hu.le
  rw [Real.log_rpow hx'] at hlog
  have hg' := mul_le_mul_of_nonneg_right hg hxL.le
  refine ⟨hzu,?_⟩
  unfold cut
  rw [gate_sum c hzu]
  unfold vssZ
  unfold width at hlog
  unfold vgap at hg' ⊢
  constructor <;> linarith only [hl,hs,hlog,hg',hxL]

theorem vseFixed (h : SsVolume) (hray : SsRay) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ q : ℕ, q.Prime → ¬ q ∣ X → vssW X ≤ (q:ℝ) → (q:ℝ) < vssY X →
      ∀ I : Finset ℕ, (∀ p ∈ I, p.Prime ∧
        (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
        (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X ∧ (q:ℤ) ∣ (p:ℤ)-X ∧
        ∀ r:ℕ, r.Prime → (r:ℝ)<vssZ X → ¬ (r:ℤ) ∣ (p:ℤ)-X) →
      (I.card:ℝ) ≤ vssScale X X * (ssG X q * (1.00030 / (0.42467-Real.log q/Real.log X))) +
      (X:ℝ)^(0.999995:ℝ)/q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hprod_up
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually (eventually_ge_atTop 1),
    ssRawBound h,ssBase_pos h,theta_up,vseCutWidth,sift_q hray 0.000001 (by norm_num),
    (ssPower (show (0:ℝ)<0.1 by norm_num)).eventually (eventually_ge_atTop ((N:ℝ)+1))]
    with X hx hl hraw hbase htheta hwidth hsel hn
  intro heven q hq hnq hqL hqR I hi
  let c : ℤ := X
  have hc' : Even c := (Int.even_natCast _).mpr heven
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx' : (0:ℝ) < X := by linarith
  have hlog := Real.log_pos hx1
  have hqc : ¬ (q:ℤ) ∣ c := fun hd => hnq (Int.natCast_dvd_natCast.mp hd)
  have hqX : (q:ℝ) ≤ (X:ℝ)^(0.30:ℝ) :=
    hqR.le.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (0.272:ℝ) ≤ 0.30))
  have hqz : vssZ X ≤ q :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (9/239:ℝ) ≤ 0.0786)).trans hqL
  let t := Real.log q/Real.log X
  have ht : t ∈ Set.Icc (0.0786:ℝ) 0.272 := vt_range hx1 hq hqL hqR
  obtain ⟨htL,htR,hgap⟩ := vwidth_bounds ht
  let U := ⌊(X:ℝ)^(width t)⌋₊
  have hu : (U:ℝ) ≤ (X:ℝ)^(width t) := Nat.floor_le (by positivity)
  have hu' : (X:ℝ)^(width t) < (U:ℝ)+1 := Nat.lt_floor_add_one _
  have hux := hu.trans (Real.rpow_le_rpow_of_exponent_le hx1.le htR)
  have hnu : (N:ℝ) + 1 ≤ (U:ℝ) := by
    have e : (N:ℝ)+1 ≤ (X:ℝ)^(width t) :=
      hn.trans (Real.rpow_le_rpow_of_exponent_le hx1.le htL)
    exact_mod_cast (Nat.le_floor (show ((N+1:ℕ):ℝ) ≤ (X:ℝ)^(width t) by simpa using e))
  have hnu' : N+1 ≤ U := by exact_mod_cast hnu
  have hu1 : 1 ≤ U := by omega
  have hp := hN U (by omega)
  have he := size_width hx1 hq (t:=t) rfl hu
  have hqU : q*U^2 ≤ X := by
    have h₁ : (q:ℝ)*U^2 ≤ (X:ℝ) := he.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (0.49999:ℝ) ≤ 1))
    exact_mod_cast h₁
  obtain ⟨hzu,hcut,hcut'⟩ := hwidth c t ht U hu'
  have hA : ∀ r ∈ U.primesLE.erase q, r.Prime ∧ (r:ℝ) ≤ (X:ℝ)^(0.30:ℝ) := by
    intro r hr
    have hr' := (mem_erase.mp hr).2
    exact ⟨Nat.prime_of_mem_primesLE hr',
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hr')).trans hux⟩
  have hmain := main_compare (X:=X) hq hqz hzu hcut
  have hscale := scale_compare hlog (ssV_pos c (vssZ X)).le (ssG_mem c hq).1
    (show 0 < psi 1 * (Real.pi / 4) by have := psi_one.1; positivity)
    hbase.le (gTheta_nonneg X) (show 0 < vgap t by linarith) hcut htheta
    (by linarith only [hraw]) hcut' (ssHprod U) hp
  apply le_of_mul_le_mul_left _ (show 0 < 4*0.9999*Real.log X by positivity)
  rw [mul_add]
  refine le_trans (ss_lift hx hq hqX hA hi) ?_
  apply le_trans (hsel q hq U hu1 hux hqU c hc' hqc (vssZ X) hcut)
  exact add_le_add (hmain.trans hscale) (error_width hx1 hq hl he)

-- Adapted from SeOmit.lean
def vseClean (X : ℕ) := vseRough X \ ssLow X

lemma vseClean_mem {X p : ℕ} (hp : p ∈ vseClean X) :
    p.Prime ∧ (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
    (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X := by
  obtain ⟨hr,hl⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hb,hpr,⟨u,v,hu,he⟩,_⟩ := seA_mem.mp (vseRough_mem.mp hr).1
  refine ⟨hpr,⟨u,v,hu,?_,he⟩,?_,hb⟩
  · by_contra! hle
    have hv : (v:ℝ) ≤ Real.sqrt X :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast
        (show v^2 ≤ X by omega))
    exact hl (mem_union.mpr (Or.inr (mem_image.mpr
      ⟨(u,v),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv))⟩,he.symm⟩)))
  · by_contra! hle
    exact hl (mem_union.mpr (Or.inl (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)))))

lemma vseSplit (X : ℕ) :
    vsePenalty X (vseRough X) 0.0786 0.272 =
    vsePenalty X (vseClean X) 0.0786 0.272 +
      vsePenalty X (vseRough X ∩ ssLow X) 0.0786 0.272 := by
  simp only [vseSwap, vseClean]
  rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]

set_option maxHeartbeats 600000 in
lemma vseLow_small (h : SsVolume) :
    ∀ᶠ X : ℕ in atTop, vsePenalty X (vseRough X ∩ ssLow X) 0.0786 0.272 ≤
      0.00004 * vssScale X X := by
  obtain ⟨C,hC,hh⟩ := divisor_count_le_rpow (show (0 : ℝ) < 0.00005 by norm_num)
  filter_upwards [eventually_gt_atTop 1,
    vsePowSmall h (b:=0.99995) (by norm_num) (6*C*2^(0.00005:ℝ))
      (by norm_num : (0:ℝ) < 0.00004)] with X hx hs
  have hx0 : (0:ℝ) < X := by positivity
  rw [vseSwap]
  let B := vseRough X ∩ ssLow X
  calc
    _ ≤ ∑ _p ∈ B, C * (2*(X:ℝ))^(0.00005:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have ha := (vseRough_mem.mp (mem_inter.mp hp).1).1
      have hn := seN_pos ha
      have ht : (seN X p:ℝ) ≤ 2*(X:ℝ) := by
        exact_mod_cast (show seN X p ≤ 2*X by have := seN_le ha; omega)
      have hsub : ((ssBlock X 0.0786 0.272).filter (fun q => q ∣ seN X p)) ⊆ (seN X p).divisors :=
        fun q hq => Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,hn.ne'⟩
      have h1 := hh (seN X p) hn
      calc
        _ ≤ ∑ _q ∈ (ssBlock X 0.0786 0.272).filter (fun q => q ∣ seN X p), (1:ℝ) :=
          sum_le_sum fun q hq => (vssWeight_mem hx (mem_filter.mp hq).1 (by norm_num) le_rfl).2
        _ ≤ ((seN X p).divisors.card : ℝ) := by
          rw [sum_const,nsmul_eq_mul,mul_one]
          exact Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ _ := h1.trans (by gcongr)
    _ ≤ (6*(X:ℝ)^(0.9999:ℝ)) * (C * (2*(X:ℝ))^(0.00005:ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans
        (ssLow_card hx.le)) (by positivity)
    _ ≤ _ := by
      rw [show (0.99995:ℝ) = 0.9999+0.00005 by norm_num,Real.rpow_add hx0] at hs
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0.le]
      exact le_trans (le_of_eq (by ring)) hs

-- Adapted from SsSSums.lean
theorem vss_large_recip :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X 0.0786 0.272, 1/(q:ℝ)) ≤ 4 := by
  have htop : Tendsto (fun X : ℕ => (X:ℝ)^(0.0786:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0786)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun X : ℕ => (2*mertensC+1)/Real.log ((X:ℝ)^(0.0786:ℝ))) atTop
      (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp htop)
  filter_upwards [htop.eventually (eventually_ge_atTop 2),he.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1)),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop 1)] with X hA he hx
  have hxa : 0 < (X:ℝ) := by linarith only [hx]
  have hm := ssRecip_diff (S := ssBlock X 0.0786 0.272)
    (fun _ h => (ssBlock_mem.mp h).1) hA
    (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.0786:ℝ) ≤ 0.272))
    (fun _ h => (ssBlock_mem.mp h).2.1) (fun _ h => (ssBlock_mem.mp h).2.2.le)
  have hw (y : ℝ) (hy : 0 < y) :
      Real.log (Real.log ((X:ℝ)^y)) = Real.log y + Real.log (Real.log X) := by
    rw [Real.log_rpow hxa, Real.log_mul hy.ne' (Real.log_pos hx).ne']
  rw [hw 0.272 (by norm_num),hw 0.0786 (by norm_num)] at hm
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 0.272/0.0786 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at hl
  linarith only [hm,hl,he]

-- Adapted from SeALate.lean
lemma vseClean_cond {X q : ℕ} :
    ∀ p ∈ seFiber X (vseClean X) q, p.Prime ∧
      (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
      (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X ∧ (q:ℤ) ∣ (p:ℤ)-X ∧
      ∀ r:ℕ, r.Prime → (r:ℝ)<vssZ X → ¬ (r:ℤ) ∣ (p:ℤ)-X := by
  intro p hp
  obtain ⟨h1,hd⟩ := mem_filter.mp hp
  obtain ⟨h2,h3,h4,h5⟩ := vseClean_mem h1
  have hr := (Finset.mem_sdiff.mp h1).1
  have he : (p:ℤ)-X = -(seN X p:ℤ) := by
    rw [seN_cast (vseRough_mem.mp hr).1, neg_sub]
  rw [he, Int.dvd_neg, Int.natCast_dvd_natCast]
  refine ⟨h2,h3,h4,h5,hd,?_⟩
  intro r hr' hl
  rw [Int.dvd_neg,Int.natCast_dvd_natCast]
  exact (mem_filter.mp hr).2 r (mem_ssPr.mpr ⟨hr',hl⟩)

lemma vseClean_empty {X q : ℕ} (hx : 1 < X) (hq : q.Prime)
    (hy : (q:ℝ) < (X:ℝ)^(0.272:ℝ)) (hd : q ∣ X) :
    seFiber X (vseClean X) q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpr,_,hl,_,hdp,_⟩ := vseClean_cond p hp
  have hdiv : q ∣ p := by
    have hdX : (q:ℤ) ∣ (X:ℤ) := by exact_mod_cast hd
    have he := dvd_add hdp hdX
    rw [sub_add_cancel] at he
    exact_mod_cast he
  have heq : p = q := (hpr.dvd_iff_eq hq.ne_one).mp hdiv
  have hlt := hy.trans_le (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hx.le) (by norm_num : (0.272:ℝ) ≤ 0.9999))
  exact (hlt.trans hl).ne (by rw [heq])

lemma vseLate_single {X q : ℕ} (hx : 1 < X) (hm : q ∈ ssBlock X 0.0786 0.272)
    (hbound : ¬ q ∣ X → (↑(seFiber X (vseClean X) q).card : ℝ) ≤
      vssScale X X * (ssG X q * (1.00030 / (0.42467-Real.log q/Real.log X))) +
      (X:ℝ)^(0.999995:ℝ)/q) :
    vssWeight X q * (seFiber X (vseClean X) q).card ≤
      vssScale X X * (ssG X q * (vssWeight X q * (1.00030/(0.42467-ssT X q)))) +
      (X:ℝ)^(0.999995:ℝ) * (1/(q:ℝ)) := by
  by_cases hd : q ∣ X
  · obtain ⟨hp,_,hy⟩ := ssBlock_mem.mp hm
    have h0 : ssG X q = 0 :=
      seG_zero fun hc => (ssRes_coprime hp _).mp hc (by exact_mod_cast hd)
    rw [vseClean_empty hx hp hy hd,h0,card_empty,Nat.cast_zero,mul_zero,zero_mul,mul_zero,zero_add]
    positivity
  obtain ⟨h1,h2⟩ := vssWeight_mem hx hm (by norm_num) le_rfl
  refine (mul_le_mul_of_nonneg_left (hbound hd) h1).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold ssT
    ring
  · rw [← mul_div_assoc _ (1:ℝ),mul_one]
    exact mul_le_of_le_one_left (by positivity) h2

lemma vseLate (h : SsVolume) (hray : SsRay) :
    ∀ᶠ X : ℕ in atTop, Even X →
      vsePenalty X (vseRough X) 0.0786 0.272 ≤ 1.84229 * vssScale X X := by
  filter_upwards [vseFixed h hray,late_sum,vss_large_recip,
    vseLow_small h,vseScale_pos h,eventually_gt_atTop 1,
    vsePowSmall h (b := 0.999995) (by norm_num) 4 (by norm_num : (0:ℝ) < 0.00001)]
    with X hq hsum hrec hlow hs hx hsmall
  intro he
  have hb (q : ℕ) (hm : q ∈ ssBlock X 0.0786 0.272) :
      vssWeight X q * (seFiber X (vseClean X) q).card ≤
        vssScale X X * (ssG X q * (vssWeight X q * (1.00030/(0.42467-ssT X q)))) +
        (X:ℝ)^(0.999995:ℝ) * (1/(q:ℝ)) := by
    obtain ⟨hp,hw,hy⟩ := ssBlock_mem.mp hm
    exact vseLate_single hx hm fun hd =>
      hq he q hp hd hw hy (seFiber X (vseClean X) q) vseClean_cond
  rw [vseSplit]
  refine le_trans (add_le_add (sum_le_sum hb) hlow) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have ht := mul_le_mul_of_nonneg_left hsum hs.le
  have hu := mul_le_mul_of_nonneg_left hrec (show 0 ≤ (X:ℝ)^(0.999995:ℝ) by positivity)
  linarith only [hsmall,ht,hu,hs]

-- Adapted from SsASquare.lean
lemma vss_square_point {X q : ℕ} (hx : 0 < X) (hq : 0 < q) (hz : vssZ X ≤ q) :
    ((2*X / q^2 : ℕ) : ℝ) ≤
      2 * (q:ℝ)^(-(3/2:ℝ)) * (X:ℝ)^(1-9/478:ℝ) := by
  have hp : (0:ℝ) < X := by exact_mod_cast hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hs : (X:ℝ)^(9/478:ℝ) ≤ (q:ℝ)^(1/2:ℝ) := by
    have h := Real.rpow_le_rpow (by unfold vssZ; positivity) hz (by norm_num : (0:ℝ) ≤ 1/2)
    rwa [vssZ, ← Real.rpow_mul hp.le, show (9/239:ℝ)*(1/2) = 9/478 by norm_num] at h
  rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos hq')]
  calc
    _ ≤ 2 * (X:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*X) (q^2)
    _ = 2 * (X:ℝ)^(9/478:ℝ) * (X:ℝ)^(1-9/478:ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hp, show (9/478:ℝ)+(1-9/478) = 1 by norm_num, Real.rpow_one]
    _ ≤ 2 * (q:ℝ)^(1/2:ℝ) * (X:ℝ)^(1-9/478:ℝ) := by gcongr
    _ = _ := by
      have h : (q:ℝ)^(-(3/2:ℝ)) * (q:ℝ)^2 = (q:ℝ)^(1/2:ℝ) := by
        rw [← Real.rpow_natCast (q:ℝ) 2, ← Real.rpow_add hq']
        norm_num
      rw [← h]
      ring

-- Adapted from SeSquare.lean
theorem vse_nonsq (h : SsVolume) :
    ∀ᶠ X : ℕ in atTop, (((vseRough X).filter (fun p => ¬ Squarefree (seN X p))).card:ℝ)
      ≤ 0.00005 * vssScale X X := by
  let cost := fun q : ℕ => 2 * (q:ℝ)^(-(3/2:ℝ))
  have hs : Summable cost :=
    (Real.summable_nat_rpow.mpr (show -(3/2:ℝ) < -1 by norm_num)).mul_left 2
  filter_upwards [eventually_ge_atTop 1,
    vsePowSmall h (b:=1-9/478) (by norm_num) (∑' q, cost q)
      (by norm_num : (0:ℝ) < 0.00005)] with X hx hbudget
  let B := (vseRough X).filter (fun p => ¬ Squarefree (seN X p))
  let Q : Finset ℕ := (Icc 1 (2*X)).filter (fun q : ℕ => vssZ X ≤ (q:ℝ))
  let T := fun q : ℕ => (range (2*X).succ).filter (fun k => k ≠ 0 ∧ q^2 ∣ k)
  have ht : B.image (seN X) ⊆ Q.biUnion T := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hrough⟩ := vseRough_mem.mp hp
    have hpos := seN_pos ha
    have hle : seN X p ≤ 2*X := by have := seN_le ha; omega
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨q,hq,hd⟩ := hn
    have hd' : q ∣ seN X p := (dvd_mul_right q q).trans hd
    have hq' : q ∈ (seN X p).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd',hpos.ne'⟩
    refine mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hq.pos,(Nat.le_of_dvd hpos hd').trans hle⟩, hrough q hq'⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hpos.ne', by rwa [sq]⟩
  have hi : Set.InjOn (seN X) ↑B := by
    intro p hp q hq he
    exact seN_inj X (vseRough_mem.mp (mem_filter.mp hp).1).1
      (vseRough_mem.mp (mem_filter.mp hq).1).1 he
  have ht' : B.card ≤ ∑ q ∈ Q, (T q).card := by
    rw [← card_image_of_injOn hi]
    exact (card_le_card ht).trans card_biUnion_le
  calc
    _ ≤ ((∑ q ∈ Q, (T q).card : ℕ):ℝ) := by exact_mod_cast ht'
    _ ≤ ∑ q ∈ Q, cost q * (X:ℝ)^(1-9/478:ℝ) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun q hq => ?_
      have hm := mem_filter.mp hq
      rw [show (T q).card = 2*X / q^2 from Nat.card_multiples' (2*X) (q^2)]
      exact vss_square_point hx (mem_Icc.mp hm.1).1 hm.2
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hs.sum_le_tsum Q
        (fun q _ => by dsimp [cost]; positivity)) (by positivity)).trans hbudget

-- Adapted from SeFinish.lean
lemma vse_richert_one {X p : ℕ} (hx : 1 < X)
    (hl : 100000 * Real.log 2 ≤ Real.log X)
    (hp : p ∈ vseRough X) (hs : Squarefree (seN X p))
    (h7 : 6 < (seN X p).primeFactorsList.length) :
    (3.3234:ℝ) ≤ ∑ q ∈ ssBlock X (9/239) 0.272 with q ∣ seN X p, vssWeight X q := by
  let n := seN X p
  have hX : (1:ℝ) < X := Nat.one_lt_cast.mpr hx
  have hX0 : (0:ℝ) < X := by linarith only [hX]
  have ha := (vseRough_mem.mp hp).1
  have hn : n ≤ 2 * X := by
    have h1 := seN_le ha
    have h2 := seA_mem.mp ha
    unfold n
    omega
  have hlog : Real.log n / Real.log X / 0.272 ≤ 3.6766 := by
    have h1 := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast seN_pos ha)
      (show (n:ℝ) ≤ 2 * X by exact_mod_cast hn)
    rw [Real.log_mul (by norm_num) hX0.ne'] at h1
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.272), div_le_iff₀ (Real.log_pos hX)]
    linarith only [h1,hl,Real.log_pos hX]
  have hcard : n.primeFactorsList.length = n.primeFactors.card := by
    rw [← ArithmeticFunction.cardFactors_apply]
    exact ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
      hs.ne_zero).mpr hs).symm.trans ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors
  have hnum : 7 ≤ (n.primeFactors.card:ℝ) := by
    rw [← hcard]
    exact_mod_cast Nat.succ_le_of_lt h7
  have hsum : (∑ q ∈ n.primeFactors, Real.log (q:ℝ)) = Real.log n := by
    rw [← Real.log_prod (s := n.primeFactors) (f := fun q => (q : ℝ))
      (fun q hq => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  rw [vseBlock_rough hp, sum_filter]
  calc
    (3.3234:ℝ) ≤ (n.primeFactors.card:ℝ) - Real.log n / Real.log X / 0.272 := by
      linarith only [hnum,hlog]
    _ = ∑ q ∈ n.primeFactors, vssWeight X q := by
      unfold vssWeight ssT
      rw [sum_sub_distrib, ← sum_div, ← sum_div, hsum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun q _ => ?_
      split_ifs with hq
      · exact le_rfl
      · have hge : (X:ℝ)^(0.272:ℝ) ≤ q := le_of_not_gt hq
        have hh := Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hge
        rw [Real.log_rpow hX0] at hh
        exact sub_nonpos.mpr ((one_le_div (by norm_num : (0:ℝ)<0.272)).mpr
          ((le_div_iff₀ (Real.log_pos hX)).mpr hh))

def vseRichBad (X : ℕ) :=
  (vseRough X).filter fun p => Squarefree (seN X p) ∧ 6 < (seN X p).primeFactorsList.length

lemma vse_richert_total {X : ℕ} (hx : 1 < X)
    (hl : 100000 * Real.log 2 ≤ Real.log X) :
    3.3234 * ((vseRichBad X).card:ℝ) ≤ vsePenalty X (vseRough X) (9/239) 0.272 := by
  rw [vseSwap]
  calc
    _ = ∑ _ ∈ vseRichBad X, (3.3234:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ vseRichBad X, ∑ q ∈ ssBlock X (9/239) 0.272 with q ∣ seN X p, vssWeight X q := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
      exact vse_richert_one hx hl h1 h2 h3
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => ?_
      exact sum_nonneg fun q hq => (vssWeight_mem hx (mem_filter.mp hq).1 (by norm_num) le_rfl).1

lemma vse_richert_count (X : ℕ) :
    ((vseRough X).card : ℝ) ≤
      (((vseRough X).filter fun p => Squarefree (seN X p) ∧
        (seN X p).primeFactorsList.length ≤ 6).card:ℝ) +
      ((((vseRough X).filter fun p => ¬ Squarefree (seN X p)).card:ℝ) + (vseRichBad X).card) := by
  let good := (vseRough X).filter fun p => Squarefree (seN X p) ∧
    (seN X p).primeFactorsList.length ≤ 6
  let ns := (vseRough X).filter fun p => ¬ Squarefree (seN X p)
  have hu : vseRough X ⊆ good ∪ (ns ∪ vseRichBad X) := by
    intro p hp
    rw [mem_union,mem_union]
    by_cases hs : Squarefree (seN X p)
    · rcases le_or_gt (seN X p).primeFactorsList.length 6 with h|h
      · exact .inl (mem_filter.mpr ⟨hp,hs,h⟩)
      · exact .inr (.inr (mem_filter.mpr ⟨hp,hs,h⟩))
    · exact .inr (.inl (mem_filter.mpr ⟨hp,hs⟩))
  have he := (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl good.card) (card_union_le ns (vseRichBad X))))
  exact_mod_cast he

def keep (X p : ℕ) : Prop :=
  Squarefree (seN X p) ∧ (seN X p).primeFactorsList.length ≤ 6 ∧
    ∀ q ∈ (seN X p).primeFactors, X^9 ≤ q^239

def winners (X : ℕ) := (vseRough X).filter (keep X)


theorem count239 :
    ∀ᶠ X : ℕ in atTop, Even X → 0.00030 * vssScale X X ≤ ((winners X).card:ℝ) := by
  filter_upwards [vseEarly ssVolume ssBV,vseLate ssVolume ss_ray,vse_nonsq ssVolume,
    vseScale_pos ssVolume,eventually_gt_atTop 1,
    ssLog.eventually (eventually_ge_atTop (100000 * Real.log 2))]
    with X h1 h2 h3 hm hx hl
  intro he
  have hb := vse_richert_total hx hl
  rw [vseWeight_split] at hb
  let good := (vseRough X).filter fun p => Squarefree (seN X p) ∧
    (seN X p).primeFactorsList.length ≤ 6
  have hsub : good ⊆ winners X := by
    intro p hp
    obtain ⟨hr,hs,hc⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hr,hs,hc,?_⟩
    intro q h
    have ht := pow_le_pow_left₀ (by unfold vssZ; positivity : 0 ≤ vssZ X)
      ((vseRough_mem.mp hr).2 q h) 239
    rw [vssZ,← Real.rpow_mul_natCast (by positivity),show (9/239:ℝ) * (239:ℕ) = ((9:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] at ht
    exact_mod_cast ht
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
  unfold good
  linarith only [hm,(h1 he).1,(h1 he).2,h2 he,h3,hb,vse_richert_count X]


theorem plentiful {b : ℝ} (hb : b < 1) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, Even X → C * (X:ℝ)^b ≤ ((winners X).card:ℝ) := by
  filter_upwards [count239,vsePowSmall ssVolume hb C (by norm_num : (0:ℝ) < 0.00030)]
    with X h h'
  exact fun he => h'.trans (h he)

/-- The roughness condition in natural-number arithmetic. -/
theorem rough239 :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
      ∃ p l m r : ℕ, p.Prime ∧ l.Prime ∧ p = l^2 + m^2 ∧ X = p + r ∧
        1 < r ∧ Squarefree r ∧ r.primeFactorsList.length ≤ 6 ∧
        ∀ q : ℕ, q.Prime → q ∣ r → X^9 ≤ q^239 := by
  apply Filter.eventually_atTop.1
  filter_upwards [plentiful (by norm_num : (0:ℝ) < 1) 2] with X h
  intro he
  have hcard : 1 < (winners X).card := by
    have ht := h he
    rw [Real.rpow_zero, mul_one] at ht
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) ht)
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
  have hex : ∃ p ∈ winners X, p ≠ X-1 := by
    by_cases h : a = X-1
    · exact ⟨b,hb,fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨p,hp,hne⟩ := hex
  obtain ⟨hp',hs,hc,hq⟩ := mem_filter.mp hp
  obtain ⟨_,hpp,⟨l,m,hl,heq⟩,hlt⟩ := seA_mem.mp (vseRough_mem.mp hp').1
  refine ⟨p,l,m,X-p,hpp,hl,heq,by omega,by omega,hs,hc,?_⟩
  exact fun q hprime hd => hq q (Nat.mem_primeFactors.mpr
    ⟨hprime,hd,(Nat.sub_pos_of_lt hlt).ne'⟩)

#print axioms count239
#print axioms plentiful
#print axioms rough239


open Conjectures.Goldbach.Ogp12ErdosTotal_aux

/-- A fixed positive constant works for all large even X. -/
theorem log_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, Even X →
      c * X / (Real.log X)^3 ≤ ((winners X).card:ℝ) := by
  obtain ⟨d,hd,hv⟩ := vseV_lower
  let B := psi 1 * (Real.pi / 2)
  have hB : 0 < B := by have := psi_one.1; unfold B; positivity
  refine ⟨0.00030 * d * B / 1.00001, by positivity, ?_⟩
  filter_upwards [count239, hv, ssRawBound ssVolume,ssBase_pos ssVolume,
    ssLog.eventually (eventually_gt_atTop 0)] with X hc hV hr hp hl
  intro he
  change B * X ≤ _ at hr
  change d < Real.log X * ssV X (vssZ X) at hV
  change 0 < Real.log (X:ℝ) at hl
  have h₁ := mul_le_mul_of_nonneg_left hr hd.le
  have h₂ := mul_le_mul_of_nonneg_right hV.le
    (show 0 ≤ 1.00001 * ssBase X * Real.log X ^ 2 by positivity)
  refine le_trans ?_ (hc he)
  rw [div_le_iff₀ (by positivity),vssScale, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  linarith only [h₁,h₂]

#print axioms log_bound


end
end Rough239
