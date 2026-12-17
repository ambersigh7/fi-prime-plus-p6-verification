import SieveChord

/- SPDX-License-Identifier: Apache-2.0
   This file modifies and extends code from OurGoldbachProofs/fi-prime-plus-p6
   a12943ee69820f720a0f977bab0fc35298652552, Conjectures/Goldbach/{Ogp12SieveEven,
   Ogp12SieveShift}. Original source modules are marked below.
   The linear-sieve and switched-penalty arguments follow the upstream adaptation
   of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin (1.16), commit c2efbcab55bc9a58e7d257318d7dfa0e8a12113e.
   Changes: cutoff 1/40, transition 0.0932, weight endpoint 0.21,
   explicit integral certificates and switched denominator 0.44998-t.
   Uses the affine estimate in SieveChord.lean up to t = 1/20. -/
namespace Profile40
open Conjectures.Goldbach Conjectures.Goldbach.Ogp12SieveEven_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset Filter Topology Ogp12ErdosTotal_aux SComp ChenMertens
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000


-- Adapted from SsRough.lean
def vssWeight (X q : ℕ) := 1 - ssT X q / 0.21

-- Adapted from SsRough.lean
lemma vssWeight_mem {X q : ℕ} {a b : ℝ} (hx : 1 < X) (hq : q ∈ ssBlock X a b)
    (ha : 0 ≤ a) (hb : b ≤ 0.21) : vssWeight X q ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := ssT_range hx hq
  unfold vssWeight
  exact ⟨sub_nonneg.mpr ((div_le_one (by norm_num : (0:ℝ)<0.21)).mpr (h2.le.trans hb)),
    sub_le_self _ (div_nonneg (ha.trans h1) (by norm_num))⟩

-- Adapted from SsBasis.lean
def vssY (X : ℕ) := (X:ℝ)^(0.21:ℝ)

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
def kernel (k g t : ℝ) := (1-t/0.21) * (k/(g-t))

lemma kernel_cont {a b k g : ℝ} (h : b < g) :
    ContinuousOn (kernel k g) (Set.Icc a b) := by
  unfold kernel
  exact (show ContinuousOn (fun t : ℝ => 1-t/0.21) (Set.Icc a b) by fun_prop).mul
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun _ ht => (sub_pos.mpr (ht.2.trans_lt h)).ne'))

lemma kernel_int {a b k g : ℝ} (ha : 0 < a) (hb : a < b) (hg : b < g) :
    (∫ t in a..b, kernel k g t / t) =
      k/g * Real.log (b/a) + (k/g-k/0.21) * Real.log ((g-a)/(g-b)) := by
  have hg0 := ha.trans (hb.trans hg)
  have h1 := ss_cont_int ha hb (continuousOn_const (c:=k/g))
  have h2 : IntervalIntegrable (fun t => (k/g-k/0.21)/(g-t)) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hb.le
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun _ ht => (sub_pos.mpr (ht.2.trans_lt hg)).ne'))
  calc
    _ = ∫ t in a..b, (k/g)/t + (k/g-k/0.21)/(g-t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hb.le] at ht
      have ht0 := ha.trans_le ht.1
      have hgt := sub_pos.mpr (ht.2.trans_lt hg)
      unfold kernel
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add h1 h2]
      have eq : (∫ t in a..b, (k/g-k/0.21)/(g-t)) =
          ∫ t in (g-b)..(g-a), (k/g-k/0.21)/t :=
        intervalIntegral.integral_comp_sub_left (fun t => (k/g-k/0.21)/t) g
      rw [eq,ss_int_const ha hb,ss_int_const (sub_pos.mpr hg) (by linarith : g-b < g-a),
        Real.log_div (ha.trans hb).ne' ha.ne',
        Real.log_div (sub_pos.mpr (hb.trans hg)).ne' (sub_pos.mpr hg).ne']

lemma logLower {x l : ℝ} {n : ℕ} (hx : 0 ≤ x) (hx' : x < 1)
    (h : l/2 ≤ ∑ i ∈ range n, x ^ (2*i+1) / (2*(i:ℝ)+1)) :
    l ≤ Real.log ((1+x)/(1-x)) := by
  linarith only [h, Real.sum_range_le_log_div hx hx' n]

lemma early_int :
    (∫ t in (0.05:ℝ)..0.0932, kernel 0.08906 (1/8) t / t) < 0.69117 := by
  rw [kernel_int (by norm_num) (by norm_num) (by norm_num)]
  have h1 : Real.log (0.0932/(0.05)) < 0.62273 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.62273) 11)
    norm_num [sum_range_succ,Nat.factorial]
  have h2 : Real.log ((1/8-0.05)/(1/8-0.0932)) < 0.85803 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.85803) 11)
    norm_num [sum_range_succ,Nat.factorial]
  norm_num at h1 h2 ⊢
  linarith only [h1,h2]

lemma late_int :
    (∫ t in (0.0932:ℝ)..0.21, kernel 1.00030 0.44998 t / t) < 0.79851 := by
  rw [kernel_int (by norm_num) (by norm_num) (by norm_num)]
  have h1 : Real.log (0.21/0.0932) < 0.81237 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.81237) 13)
    norm_num [sum_range_succ,Nat.factorial]
  have h2 : 0.39656 ≤ Real.log ((0.44998-0.0932)/(0.44998-0.21)) := by
    rw [show ((0.44998-0.0932)/(0.44998-0.21):ℝ) = (1+2920/14919)/(1-2920/14919) by norm_num]
    apply logLower (n:=9) (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  norm_num at h1 h2 ⊢
  linarith only [h1,h2]

lemma prime_kernel {a b g k B : ℝ} (ha : 0 < a) (hab : a < b) (hg : b < g)
    (hy : b ≤ 0.21) (hk : 0 < k)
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


lemma F_bound {t : ℝ} (h : 0.05 ≤ t) (h' : t < 0.0932) :
    sieveF ((1/8-t)*(40)) + 0.00002 ≤ 0.08906/(1/8-t) := by
  rw [sieveF_Icc_one_three (by linarith) (by linarith)]
  have h0 : 0 < 1/8-t := by linarith
  have hc : sieveConst ≤ 3.5623 := by
    rw [sieveConst,div_le_iff₀ (by linarith [ss_buchstab.1])]
    linarith only [ss_buchstab.1]
  have hu : 1/8-t ≤ 0.1 := by linarith
  generalize 1/8-t = u at h0 hu ⊢
  field_simp
  linarith

lemma middle_sum :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X (0.05) 0.0932,
      ssG X q * (vssWeight X q * (sieveF ((1/8 - ssT X q)*(40)) + 0.00002))) ≤ 0.69118 := by
  filter_upwards [prime_kernel (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) early_int,eventually_gt_atTop 1] with X h hx
  refine le_trans (sum_le_sum ?_) (h.trans (by norm_num))
  intro q hq
  have ht := ssT_range hx hq
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F_bound ht.1 ht.2)
    (vssWeight_mem hx hq (by norm_num) (by norm_num)).1) (ssG_mem X (ssBlock_mem.mp hq).1).1

lemma late_sum :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X 0.0932 0.21,
      ssG X q * (vssWeight X q * (1.00030/(0.44998-ssT X q)))) ≤ 0.79852 := by
  filter_upwards [prime_kernel (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) late_int] with X h
  exact h.trans (by norm_num)

open Ogp12FiPrimes_aux (primeIntegral)

-- Adapted from SsBasis.lean
def vssZ (X : ℕ) := (X:ℝ)^(1/40:ℝ)
def vssW (X : ℕ) := (X:ℝ)^(0.0932:ℝ)
-- Adapted from SsBasis.lean
lemma vssZ_top : Tendsto vssZ atTop atTop := ssPower (by norm_num : (0:ℝ) < 1/40)

-- Adapted from SeRough.lean
-- Adapted from SeRough.lean
lemma vseWeight_split (X : ℕ) (I : Finset ℕ) :
    vsePenalty X I (1/40) 0.21 =
      vsePenalty X I (1/40) 0.0932 + vsePenalty X I 0.0932 0.21 := by
  have h : ssBlock X (1/40) 0.21 =
      ssBlock X (1/40) 0.0932 ∪ ssBlock X 0.0932 0.21 := by
    by_cases hx : X = 0
    · ext q
      simp [ssBlock_mem, hx, Real.zero_rpow (by norm_num : (0.21:ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (0.0932:ℝ) ≠ 0)]
    have h1 : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
    have h2 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/40:ℝ) ≤ 0.0932)
    have h3 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.0932:ℝ) ≤ 0.21)
    ext q
    rw [mem_union,ssBlock_mem,ssBlock_mem,ssBlock_mem]
    constructor
    · rintro ⟨hp,hl,hu⟩
      rcases lt_or_ge (q:ℝ) ((X:ℝ)^(0.0932:ℝ)) with hh | hh
      · exact Or.inl ⟨hp,hl,hh⟩
      · exact Or.inr ⟨hp,hh,hu⟩
    · rintro (⟨hp,hl,hu⟩|⟨hp,hl,hu⟩)
      · exact ⟨hp,hl,hu.trans_le h3⟩
      · exact ⟨hp,h2.trans hl,hu⟩
  have h' : Disjoint (ssBlock X (1/40) 0.0932) (ssBlock X 0.0932 0.21) :=
    disjoint_left.mpr fun q hq hq' => (ssBlock_mem.mp hq').2.1.not_gt (ssBlock_mem.mp hq).2.2
  unfold vsePenalty
  rw [h, sum_union h']
/-- Majorant for the portion where the argument of F is between 3 and 4. -/
def affine (t : ℝ) := (1-t/0.21)*(0.868+6.4*t)

lemma affine_int : (∫ t in (1/40:ℝ)..0.05, affine t / t) < 0.6298 := by
  let a : ℝ := 1/40
  let b : ℝ := 0.05
  have ha : 0 < a := by norm_num [a]
  have hab : a < b := by norm_num [a,b]
  have h1 := ss_cont_int ha hab (continuousOn_const (c:=(0.868:ℝ)))
  have h2 : IntervalIntegrable (fun t : ℝ => (6.4-0.868/0.21) - (6.4/0.21)*t)
      MeasureTheory.volume a b := Continuous.intervalIntegrable (by fun_prop) _ _
  have hlog : Real.log (b/a) < 0.69315 := by
    rw [Real.log_lt_iff_lt_exp (by unfold b a; positivity)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.69315) 11)
    norm_num [sum_range_succ,Nat.factorial,a,b]
  calc
    _ = ∫ t in a..b, 0.868/t + ((6.4-0.868/0.21) - (6.4/0.21)*t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      change t ∈ Set.uIcc a b at ht
      rw [Set.uIcc_of_le hab.le] at ht
      have h0 := ha.trans_le ht.1
      unfold affine
      field_simp
      ring
    _ < _ := by
      rw [intervalIntegral.integral_add h1 h2, ss_int_const ha hab,
        ← Real.log_div (ha.trans hab).ne' ha.ne',
        intervalIntegral.integral_sub intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, smul_eq_mul,intervalIntegral.integral_const_mul,
        integral_id]
      unfold a b at *
      linarith only [hlog]

lemma affine_sum :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X (1/40) 0.05,
      ssG X q * (vssWeight X q * (sieveF ((1/8 - ssT X q)*40) + 0.00002))) ≤ 0.62981 := by
  have hp := ss_prime_sum (by norm_num : (0:ℝ)<1/40) (by norm_num : (1:ℝ)/40<0.05)
    affine (by unfold affine; fun_prop) (by norm_num : (1:ℤ) ≠ 0)
  filter_upwards [hp.eventually (gt_mem_nhds affine_int),eventually_gt_atTop 1,
    (ssPower (by norm_num : (0:ℝ)<1/40)).eventually (eventually_ge_atTop 100000000)] with X h hx he
  have ha (q : ℕ) (hq : q ∈ ssBlock X (1/40) 0.05) : 0 ≤ affine (ssT X q) := by
    have ht := (ssT_range hx hq).1
    exact mul_nonneg (vssWeight_mem hx hq (by norm_num) (by norm_num)).1 (by linarith)
  refine le_trans (sum_le_sum ?_) ((se_compare_sum (a:=1/40) (b:=0.05) he (fun q => affine (ssT X q)) ha).trans
    ((mul_le_mul_of_nonneg_left h.le (by norm_num : (0:ℝ) ≤ 1.00001)).trans (by norm_num)))
  intro q hq
  obtain ⟨ht,hu⟩ := ssT_range hx hq
  have hc := chord (s:=(1/8-ssT X q)*40) (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith only [hc] : sieveF ((1/8-ssT X q)*40) + 0.00002 ≤ 0.868+6.4*ssT X q)
    (vssWeight_mem hx hq (by norm_num) (by norm_num)).1) (ssG_mem X (ssBlock_mem.mp hq).1).1

lemma early_sum :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X (1/40) 0.0932,
      ssG X q * (vssWeight X q * (sieveF ((1/8 - ssT X q)*40) + 0.00002))) ≤ 1.32101 := by
  filter_upwards [affine_sum,middle_sum,eventually_ge_atTop 1] with X ha hm hx
  have h : ssBlock X (1/40) 0.0932 =
      ssBlock X (1/40) 0.05 ∪ ssBlock X 0.05 0.0932 := by
    have h1 : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
    have h2 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/40:ℝ) ≤ 0.05)
    have h3 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.05:ℝ) ≤ 0.0932)
    ext q
    rw [mem_union,ssBlock_mem,ssBlock_mem,ssBlock_mem]
    constructor
    · rintro ⟨hp,hl,hu⟩
      rcases lt_or_ge (q:ℝ) ((X:ℝ)^(0.05:ℝ)) with hh | hh
      · exact Or.inl ⟨hp,hl,hh⟩
      · exact Or.inr ⟨hp,hh,hu⟩
    · rintro (⟨hp,hl,hu⟩|⟨hp,hl,hu⟩)
      · exact ⟨hp,hl,hu.trans_le h3⟩
      · exact ⟨hp,h2.trans hl,hu⟩
  have h' : Disjoint (ssBlock X (1/40) 0.05) (ssBlock X 0.05 0.0932) :=
    disjoint_left.mpr fun q hq hq' => (ssBlock_mem.mp hq').2.1.not_gt (ssBlock_mem.mp hq).2.2
  rw [h,sum_union h']
  linarith only [ha,hm]

end
end Profile40
