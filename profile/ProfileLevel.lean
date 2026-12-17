import Profile40
/- SPDX-License-Identifier: Apache-2.0
   Specialization of ../strong/Rough239.lean to the three integration intervals. -/
namespace Profile40
open Conjectures.Goldbach Conjectures.Goldbach.Ogp12SieveEven_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset Filter Topology Ogp12ErdosTotal_aux SComp ChenMertens
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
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
-- Adapted from SsLevel.lean
lemma vssChoose : ∃ θ : ℝ, 0.124 ≤ θ ∧ θ < 1/8 ∧
    0.99238 ≤ sievef (θ*(40)) ∧ ∀ t ∈ Set.Icc (1/40:ℝ) 0.0932,
      sieveF ((θ-t)*(40)) ≤ sieveF ((1/8-t)*(40)) + 0.00001 := by
  have hf := sievef_continuousOn.mono (show Set.Icc (1:ℝ) (5) ⊆ Set.Ici 1 from fun _ hx => hx.1)
  have hF := sieveF_continuousOn.mono (show Set.Icc (1:ℝ) (5) ⊆ Set.Ici 1 from fun _ hx => hx.1)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) 0.00001 (by norm_num)
  obtain ⟨γ,hγ,hg⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) 0.00001 (by norm_num)
  simp_rw [Real.dist_eq] at hd hg
  let w := min 0.01 (min δ γ)
  let θ := ((5)-w)/(40)
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 0.01 := min_le_left _ _
  have hd' : w ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hg' : w ≤ γ := (min_le_right _ _).trans (min_le_right _ _)
  have hθ : 0.124 ≤ θ := by unfold θ; linarith
  have hθ' : θ < 1/8 := by unfold θ; linarith
  have hdiff : θ * (40) = (5)-w := by unfold θ; ring
  refine ⟨θ,hθ,hθ',?_,?_⟩
  · have h := hd (5) ⟨by norm_num,le_rfl⟩ (θ*(40)) ⟨by linarith,by linarith⟩
      (abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [f_bottom,(abs_le.mp h).2]
  · intro t ht
    obtain ⟨ht1,ht2⟩ := ht
    have h := hg ((θ-t)*(40)) ⟨by linarith,by linarith⟩ ((1/8-t)*(40)) ⟨by linarith,by linarith⟩
      (abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [(abs_le.mp h).2]

lemma vssLogRatio {X : ℕ} (hx : 1 < X) {θ : ℝ} :
    Real.log ((X:ℝ)^θ) / Real.log (vssZ X) = θ * (40) := by
  have h0 : 0 < (X:ℝ) := by positivity
  have hl : 0 < Real.log X := Real.log_pos (Nat.one_lt_cast.mpr hx)
  rw [vssZ, Real.log_rpow h0, Real.log_rpow h0]
  field_simp

lemma vssLogRatioQ {X q : ℕ} (hx : 1 < X) (hq : q.Prime) {θ : ℝ} :
    Real.log ((X:ℝ)^θ / q) / Real.log (vssZ X) = (θ - ssT X q) * (40) := by
  have h0 : 0 < (X:ℝ) := by positivity
  have h1 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.pos
  have hl : 0 < Real.log X := Real.log_pos (Nat.one_lt_cast.mpr hx)
  rw [vssZ,Real.log_div (by positivity) h1.ne', Real.log_rpow h0, Real.log_rpow h0, ssT]
  field_simp

lemma vssLevelQ {X q : ℕ} (hx : 1 < X) {θ : ℝ} (ht : 0.124 ≤ θ)
    (hq : q ∈ ssBlock X (1/40) 0.0932) :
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

-- Adapted from SsPBound.lean
def vgap (t : ℝ) := 0.44998-t

lemma vt_range {X q : ℕ} (hx : (1:ℝ) < X) (hq : q.Prime)
    (hl : vssW X ≤ q) (hu : (q:ℝ) < vssY X) :
    Real.log q / Real.log X ∈ Set.Icc (0.0932:ℝ) 0.21 := by
  have hx' : (0:ℝ) < X := by linarith
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hl' := Real.log_le_log (Real.rpow_pos_of_pos hx' _) hl
  have hu' := Real.log_le_log hq' hu.le
  unfold vssY at hu'
  rw [Real.log_rpow hx'] at hl' hu'
  exact ⟨(le_div_iff₀ (Real.log_pos hx)).mpr hl',(div_le_iff₀ (Real.log_pos hx)).mpr hu'⟩

lemma vwidth_bounds {t : ℝ} (ht : t ∈ Set.Icc (0.0932:ℝ) 0.21) :
    0.1 ≤ width t ∧ width t ≤ 0.30 ∧ 0.13 ≤ vgap t := by
  obtain ⟨hl,hu⟩ := ht
  unfold width vgap
  constructor
  · linarith
  constructor <;> linarith

-- Adapted from SePFixed.lean
lemma vseCutWidth :
    ∀ᶠ X : ℕ in atTop, ∀ c : ℤ, ∀ t ∈ Set.Icc (0.0932:ℝ) 0.21, ∀ U : ℕ,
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
    (Real.rpow_le_rpow_of_exponent_le hx1.le (show 1/40 ≤ width t by linarith)).trans hu.le
  have hs := hb c (vssZ X) (Real.one_le_rpow hx1.le (by norm_num : (0:ℝ) ≤ 1/40))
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
-- Adapted from SsSSums.lean
theorem vss_large_recip :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X 0.0932 0.21, 1/(q:ℝ)) ≤ 4 := by
  have htop : Tendsto (fun X : ℕ => (X:ℝ)^(0.0932:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0932)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun X : ℕ => (2*mertensC+1)/Real.log ((X:ℝ)^(0.0932:ℝ))) atTop
      (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp htop)
  filter_upwards [htop.eventually (eventually_ge_atTop 2),he.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1)),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop 1)] with X hA he hx
  have hxa : 0 < (X:ℝ) := by linarith only [hx]
  have hm := ssRecip_diff (S := ssBlock X 0.0932 0.21)
    (fun _ h => (ssBlock_mem.mp h).1) hA
    (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.0932:ℝ) ≤ 0.21))
    (fun _ h => (ssBlock_mem.mp h).2.1) (fun _ h => (ssBlock_mem.mp h).2.2.le)
  have hw (y : ℝ) (hy : 0 < y) :
      Real.log (Real.log ((X:ℝ)^y)) = Real.log y + Real.log (Real.log X) := by
    rw [Real.log_rpow hxa, Real.log_mul hy.ne' (Real.log_pos hx).ne']
  rw [hw 0.21 (by norm_num),hw 0.0932 (by norm_num)] at hm
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 0.21/0.0932 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at hl
  linarith only [hm,hl,he]

-- Adapted from SsASquare.lean
lemma vss_square_point {X q : ℕ} (hx : 0 < X) (hq : 0 < q) (hz : vssZ X ≤ q) :
    ((2*X / q^2 : ℕ) : ℝ) ≤
      2 * (q:ℝ)^(-(3/2:ℝ)) * (X:ℝ)^(1-1/80:ℝ) := by
  have hp : (0:ℝ) < X := by exact_mod_cast hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hs : (X:ℝ)^(1/80:ℝ) ≤ (q:ℝ)^(1/2:ℝ) := by
    have h := Real.rpow_le_rpow (by unfold vssZ; positivity) hz (by norm_num : (0:ℝ) ≤ 1/2)
    rwa [vssZ, ← Real.rpow_mul hp.le, show (1/40:ℝ)*(1/2) = 1/80 by norm_num] at h
  rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos hq')]
  calc
    _ ≤ 2 * (X:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*X) (q^2)
    _ = 2 * (X:ℝ)^(1/80:ℝ) * (X:ℝ)^(1-1/80:ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hp, show (1/80:ℝ)+(1-1/80) = 1 by norm_num, Real.rpow_one]
    _ ≤ 2 * (q:ℝ)^(1/2:ℝ) * (X:ℝ)^(1-1/80:ℝ) := by gcongr
    _ = _ := by
      have h : (q:ℝ)^(-(3/2:ℝ)) * (q:ℝ)^2 = (q:ℝ)^(1/2:ℝ) := by
        rw [← Real.rpow_natCast (q:ℝ) 2, ← Real.rpow_add hq']
        norm_num
      rw [← h]
      ring

end
end Profile40
