import ProfileLevel

/- SPDX-License-Identifier: Apache-2.0
   Interval version of the volume estimate. The disk calculation is adapted
   from Ogp12FiPrimes/Integral.lean, primeIntegral_sub_le, in
   OurGoldbachProofs/fi-prime-plus-p6 at a12943ee69820f720a0f977bab0fc35298652552.
   We now need a lower bound, with an explicit loss from deleting u < 2. -/

namespace Profile40
open Conjectures.Goldbach
open Ogp12SieveEven_aux Ogp12SieveShift_aux Ogp12ErdosTotal_aux
open GaussianChen Filter Topology
open Ogp12FiPrimes_aux
open Ogp12FiWeighted_aux hiding psi psi_one
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

section Volume
open MeasureTheory Set
local notation "μ" => Measure.prod (Measure.restrict volume (Set.Ici (2 : ℝ))) (volume : Measure ℝ)

lemma disk_est {y : ℝ} (hy : 0 ≤ y) :
    area y - 4 * Real.sqrt y ≤ (∫ p, diskInd y p ∂μ) ∧
      (∫ p, diskInd y p ∂μ) ≤ area y := by
  let f (u : ℝ) := if u ≤ Real.sqrt y then 2 * arcHeight y u else 0
  have h : (∫ p, diskInd y p ∂μ) = ∫ u in Ici (2:ℝ), f u := by
    rw [MeasureTheory.integral_prod _ (integrable_diskInd y)]
    exact setIntegral_congr_fun measurableSet_Ici fun u hu =>
      diskInd_inner hy (by linarith [mem_Ici.mp hu])
  have hi : IntegrableOn f (Ici 0) := disk_slice_integrable hy
  have hl : IntegrableOn f (Ico 0 2) := hi.mono_set Ico_subset_Ici_self
  have hr : IntegrableOn f (Ici 2) := hi.mono_set (Ici_subset_Ici.mpr (by norm_num))
  have he : area y = (∫ u in Ico (0:ℝ) 2, f u) + ∫ u in Ici (2:ℝ), f u := by
    rw [← setIntegral_union (show Disjoint (Ico (0:ℝ) 2) (Ici 2) from
      disjoint_left.mpr fun _ hu hv => hu.2.not_ge hv)
      measurableSet_Ici hl hr, Ico_union_Ici_eq_Ici (by norm_num)]
    exact (disk_slice_integral hy).symm
  have hn : 0 ≤ ∫ u in Ico (0:ℝ) 2, f u := by
    apply integral_nonneg
    intro u
    unfold f
    split
    · exact mul_nonneg (by norm_num) (arcHeight_bounds y u).1
    · exact le_rfl
  have hu : (∫ u in Ico (0:ℝ) 2, f u) ≤ ∫ _u in Ico (0:ℝ) 2, 2 * Real.sqrt y := by
    apply setIntegral_mono_on hl (integrableOn_const (by simp)) measurableSet_Ico
    intro u _
    unfold f
    split
    · exact mul_le_mul_of_nonneg_left (arcHeight_bounds y u).2 (by norm_num)
    · positivity
  rw [setIntegral_const,Real.volume_real_Ico_of_le (by norm_num),smul_eq_mul] at hu
  rw [h,he]
  constructor <;> linarith

lemma interval_volume {s t X : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ X) :
    Real.pi / 2 * (t-s) - 4 * Real.sqrt X ≤
      (primeIntegral t - primeIntegral s) * Real.log X ^ 2 := by
  have hit := integrable_primeIntegrand t
  have his := integrable_primeIntegrand s
  have hdt := integrable_diskInd t
  have hds := integrable_diskInd s
  have h : (∫ p, 2 * (diskInd t p - diskInd s p) ∂μ) ≤
      ∫ p, (primeIntegrand t p - primeIntegrand s p) * Real.log X ^ 2 ∂μ := by
    apply integral_mono_ae ((hdt.sub hds).const_mul 2) ((hit.sub his).mul_const _)
    filter_upwards [ae_fst_ge_two] with p hp
    change 2 * (diskInd t p - diskInd s p) ≤ (primeIntegrand t p - primeIntegrand s p) * Real.log X ^ 2
    have h3 : 3 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
    by_cases hps : p.1 ^ 2 + p.2 ^ 2 ≤ s
    · simp [primeIntegrand,diskInd,h3,hps,hps.trans hst]
    by_cases hpt : p.1 ^ 2 + p.2 ^ 2 ≤ t
    · simp only [primeIntegrand,diskInd,h3,hpt,hps,and_true,and_false,ite_true,ite_false,
        sub_zero,mul_one]
      have hl := Real.log_pos (show 1 < p.1 by linarith)
      have hw := Real.log_pos (show 1 < p.1^2+p.2^2 by linarith)
      have hu := Real.log_le_log (by linarith : 0 < p.1 ^ 2 + p.2 ^ 2) (hpt.trans ht)
      have hv := Real.log_le_log (by positivity : 0 < p.1 ^ 2)
        (by linarith [sq_nonneg p.2] : p.1 ^ 2 ≤ X)
      rw [Real.log_pow,Nat.cast_ofNat] at hv
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul hv hu hw.le (hw.trans_le hu).le]
    · simp [primeIntegrand,diskInd,hps,hpt]
  rw [integral_const_mul,integral_sub hdt hds,integral_mul_const,integral_sub hit his] at h
  rw [primeIntegral_eq_prod_iterated,primeIntegral_eq_prod_iterated,
      ← MeasureTheory.integral_prod _ hit,← MeasureTheory.integral_prod _ his]
  have h1 := (disk_est (hs.trans hst)).1
  have h2 := (disk_est hs).2
  simp only [area,Nat.cast_one,Real.sqrt_one,mul_one] at h1 h2
  linarith only [h1,h2,h,Real.sqrt_le_sqrt ht]
end Volume

/-- Intervals (lo X, hi X] of length at least X / log^k X. -/
structure Window (k : ℕ) where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  ordered : ∀ X, lo X ≤ hi X
  bounded : ∀ X, hi X ≤ X
  wide : ∀ᶠ X : ℕ in atTop, Real.sqrt X ≤ lo X ∧
    (X:ℝ) ≤ ((hi X : ℝ) - lo X) * Real.log X ^ k

namespace Window
variable {k : ℕ} (W : Window k)
def span (X : ℕ) : ℝ := (W.hi X : ℝ) - W.lo X
def base (X : ℕ) := psi 1 * (primeIntegral (W.hi X) - primeIntegral (W.lo X))
def scale (X : ℕ) := W.base X * ssV X (vssZ X)
def theta (X : ℕ) := gTheta (W.hi X) - gTheta (W.lo X)
def budget (k X : ℕ) := (X:ℝ) / Real.log X ^ (k+4)

lemma save {b : ℝ} (hb : b < 1) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^b ≤ budget k X := by
  simpa only [pow_zero,mul_one,budget] using
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (power_saving hb C 0 (k+4))

lemma raw : ∀ᶠ X : ℕ in atTop,
    psi 1 * (Real.pi/2) * W.span X ≤ 1.00001 * W.base X * Real.log X ^ 2 := by
  filter_upwards [W.wide,save (k:=k) (by norm_num : (1/2:ℝ) < 1) 500000,
    ssLog.eventually (eventually_ge_atTop 1)] with X hw hs hl
  change 1 ≤ Real.log X at hl
  have hp : 0 < Real.log X := by linarith
  rw [← Real.sqrt_eq_rpow,budget,le_div_iff₀ (by positivity),pow_add,← mul_assoc] at hs
  have hh : 500000 * Real.sqrt X ≤ W.span X := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log X ^ k by positivity)
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans (hs.trans hw.2)
  have hv := interval_volume (Nat.cast_nonneg _) (Nat.cast_le.mpr (W.ordered X))
    (Nat.cast_le.mpr (W.bounded X))
  have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sub_nonneg.mpr
    (Nat.cast_le.mpr (W.ordered X) : (W.lo X:ℝ) ≤ W.hi X))
  unfold span at hh ⊢
  unfold base
  have h' : Real.pi / 2 * ((W.hi X : ℝ)-W.lo X) ≤
      1.00001 * (primeIntegral (W.hi X) - primeIntegral (W.lo X)) * Real.log X ^ 2 := by
    linarith only [hv,hpi,hh,Real.sqrt_nonneg (X:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left h' psi_one.1.le]

lemma raw_full : ∀ᶠ X : ℕ in atTop,
    psi 1 * (Real.pi/2) * X ≤ 1.00001 * W.base X * Real.log X ^ (k+2) := by
  filter_upwards [W.wide,W.raw,ssLog.eventually (eventually_gt_atTop 0)] with X hw hr hl
  have h := mul_le_mul_of_nonneg_left hw.2
    (show 0 ≤ psi 1 * (Real.pi/2) by have := psi_one.1; positivity)
  unfold span at hr
  rw [pow_add]
  linarith only [h,mul_le_mul_of_nonneg_right hr (pow_nonneg hl.le k)]

lemma base_pos : ∀ᶠ X : ℕ in atTop, 0 < W.base X := by
  filter_upwards [W.raw_full,ssLog.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1]
    with X hr hl hx
  have hp : 0 < psi 1 * (Real.pi/2) * X := by have := psi_one.1; positivity
  by_contra! hn
  exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn) (pow_nonneg hl.le _))) (hp.trans_le hr)

lemma scale_pos : ∀ᶠ X : ℕ in atTop, 0 < W.scale X :=
  W.base_pos.mono fun X hx => mul_pos hx (ssV_pos X _)

lemma budget_le (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * budget k X ≤ ε * W.scale X := by
  obtain ⟨d,hd,hd'⟩ := vseV_lower
  let b := psi 1 * (Real.pi / 2)
  have hb : 0 < b := by have := psi_one.1; unfold b; positivity
  filter_upwards [W.raw_full,W.base_pos,hd',
    ssLog.eventually (eventually_ge_atTop (C * 1.00001 / (ε*d*b))), ssLog.eventually
      (eventually_gt_atTop 0)] with X hX hbX hv hl hl0
  change d < Real.log X * ssV X (vssZ X) at hv
  change b * X ≤ _ at hX
  change 0 < Real.log X at hl0
  rw [div_le_iff₀ (by positivity)] at hl
  have hh := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg X : (0:ℝ) ≤ X)
  have hi := mul_le_mul_of_nonneg_left hX (show 0 ≤ Real.log X * ε * d by positivity)
  have hj := mul_le_mul_of_nonneg_right hv.le
    (show 0 ≤ Real.log X * ε * 1.00001 * W.base X * Real.log X ^ (k+2) by positivity)
  rw [budget, ← mul_div_assoc, div_le_iff₀ (by positivity), scale,
    show k+4 = k+2+2 by omega,pow_add _ (k+2)]
  linarith only [hh,hi,hj]

lemma small {b : ℝ} (hb : b < 1) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^b ≤ ε * W.scale X := by
  filter_upwards [save (k:=k) hb C,W.budget_le 1 he] with X h1 h2
  rw [one_mul] at h2
  exact h1.trans h2

lemma theta_nn (X : ℕ) : 0 ≤ W.theta X := sub_nonneg.mpr (gTheta_mono (W.ordered X))

lemma theta_up : ∀ᶠ X : ℕ in atTop, W.theta X ≤ 1.00001 * W.span X := by
  obtain ⟨C,hC,h⟩ := gTheta_error (↑(k+1:ℕ)) (by positivity)
  let D := C * 2 ^ (k+1)
  filter_upwards [W.wide,ssLog.eventually (eventually_ge_atTop (200000*D)),
    ssLog.eventually (eventually_gt_atTop 0),eventually_ge_atTop 4] with X hw hd hl hx
  change 0 < Real.log X at hl
  have hX : 0 < (X:ℝ) := by positivity
  have he (n : ℕ) (hlo : W.lo X ≤ n) (hhi : n ≤ X) :
      |gTheta n - (n:ℝ)| ≤ 0.000005 * W.span X := by
    have hs := hw.1.trans (Nat.cast_le.mpr hlo)
    have hn : 2 ≤ n := by
      have h4 := Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr hx)
      norm_num at h4
      exact_mod_cast h4.trans hs
    have hm := Real.log_le_log (Real.sqrt_pos.2 hX) hs
    rw [Real.log_sqrt hX.le] at hm
    have hp : 0 < Real.log n := by linarith
    have h1 := h n hn
    rw [Real.rpow_natCast] at h1
    have h2 : D * X / Real.log X ^ (k+1) ≤ 0.000005 * W.span X := by
      rw [div_le_iff₀ (by positivity),pow_succ]
      have h3 := mul_le_mul_of_nonneg_left hw.2 (show 0 ≤ Real.log X by positivity)
      have h4 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg X : (0:ℝ) ≤ X)
      unfold span
      linarith only [h3,h4]
    refine h1.trans (le_trans ?_ h2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow := pow_le_pow_left₀ hl.le (show Real.log X ≤ 2 * Real.log n by linarith) (k+1)
    rw [mul_pow] at hpow
    unfold D
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hhi) hC.le)
      hpow (by positivity) (by positivity)).trans_eq (by ring)
  have hlower := (abs_le.mp (he _ le_rfl ((W.ordered X).trans (W.bounded X)))).1
  have hupper := (abs_le.mp (he _ (W.ordered X) (W.bounded X))).2
  unfold theta
  unfold span at *
  linarith only [hlower,hupper]

end Window
end
end Profile40
