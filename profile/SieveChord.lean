import Conjectures.Goldbach.Anon12RoughEven

/- SPDX-License-Identifier: Apache-2.0
   Explicit estimates past the elementary formula ranges of both linear
   sieve functions. All constants in the proof are rational. -/
namespace Profile40
open Conjectures.Goldbach GaussianChen Finset
open Ogp12SieveShift_aux Ogp12SieveEven_aux Ogp12ErdosTotal_aux ChenMertens
noncomputable section
set_option maxHeartbeats 1500000

private lemma compare {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, ∃ v w, HasDerivAt f v x ∧ HasDerivAt g w x ∧ v ≤ w) :
    f b - f a ≤ g b - g a := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) :
      DifferentiableAt ℝ (g-f) x ∧ 0 ≤ deriv (g-f) x := by
    obtain ⟨v,w,hv,hw,hvw⟩ := h x hx
    exact ⟨(hw.sub hv).differentiableAt, (hw.sub hv).deriv.symm ▸ sub_nonneg.mpr hvw⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (show ContinuousOn (g-f) (Set.Icc a b) from
      fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (hd x (interior_subset hx)).2)
  have he := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  simp only [Pi.sub_apply] at he
  linarith

private lemma upper_log {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ (u - 1/u)/2 := by
  have h := compare (f:=Real.log) (g:=fun t => (t - 1/t)/2) hu (by
    intro x hx
    have h1 := hx.1
    have h0 : 0 < x := by linarith
    refine ⟨_,_,Real.hasDerivAt_log h0.ne',
      ((hasDerivAt_id' x).sub ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) h0.ne')).div_const 2,?_⟩
    field_simp
    nlinarith [sq_nonneg (x-1)])
  norm_num at h
  simpa only [one_div] using h

lemma sieve_bounds : 3.562 ≤ sieveConst ∧ sieveConst ≤ 3.5623 := by
  rw [sieveConst,le_div_iff₀ (by linarith [ss_buchstab.1]),
    div_le_iff₀ (by linarith [ss_buchstab.1])]
  constructor <;> linarith [ss_buchstab.1,ss_buchstab.2]

private lemma F_primitive {s : ℝ} (hs : 3 ≤ s) (ht : s ≤ 4) :
    s*sieveF s ≤ sieveConst * (1 + (s-3-Real.log (s-2))/2) := by
  have hp : 0 ≤ sieveConst := by linarith [sieve_bounds.1]
  have h := compare (f:=fun t => t*sieveF t)
    (g:=fun t => sieveConst*((t-3-Real.log (t-2))/2)) hs (by
      intro x hx
      obtain ⟨hl,hr⟩ := hx
      have h2 : 0 < x-2 := by linarith
      have hF := (hasDerivAt_id' x).mul (sieveF_hasDerivAt (show 2 < x by linarith))
      have hF' : HasDerivAt (fun t => t*sieveF t) (sievef (x-1)) x := by
        convert hF using 1
        field_simp
        ring
      refine ⟨_,_,hF', ((((hasDerivAt_id' x).sub_const 3).sub
        (((hasDerivAt_id' x).sub_const 2).log h2.ne')).div_const 2).const_mul sieveConst,?_⟩
      rw [sievef_Icc_two_four (by linarith) (by linarith),sub_sub,
        show (1:ℝ)+1=2 by norm_num,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hp
      apply (div_le_div_of_nonneg_right (upper_log (show 1 ≤ x-2 by linarith))
        (show 0 ≤ x-1 by linarith)).trans
      have h1 : 0 < x-1 := by linarith
      apply le_of_eq
      field_simp
      ring)
  rw [sieveF_Icc_one_three (by norm_num) le_rfl,show (3:ℝ)-2=1 by norm_num,Real.log_one] at h
  linarith

private lemma log_two : (0.6931:ℝ) ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num : (1:ℝ)/3 < 1) 5
  rw [show ((1:ℝ)+1/3)/(1-1/3) = 2 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith

theorem chord {s : ℝ} (hs : 3 ≤ s) (ht : s ≤ 4) :
    sieveF s + 0.00002 ≤ 1.188 - 0.16*(s-3) := by
  have hl := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (by norm_num : (0:ℝ)<1))
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ)<2)) (by linarith : 0 ≤ 4-s)
    (by linarith : 0 ≤ s-3) (by ring : 4-s+(s-3) = 1)
  simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add] at hl
  rw [show (4-s)*1+(s-3)*2=s-2 by ring] at hl
  have hl' := (mul_le_mul_of_nonneg_left log_two (by linarith : 0 ≤ s-3)).trans hl
  have h := (F_primitive hs ht).trans (mul_le_mul_of_nonneg_left
    (by linarith : 1+(s-3-Real.log (s-2))/2 ≤ 1+(s-3-0.6931*(s-3))/2)
    (by linarith [sieve_bounds.1] : 0 ≤ sieveConst))
  have hh := h.trans (mul_le_mul_of_nonneg_right sieve_bounds.2 (by linarith))
  apply le_of_mul_le_mul_left _ (by linarith : 0 < s)
  nlinarith only [hh,hs,ht,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]

private lemma baseline {s : ℝ} (hs : 3 ≤ s) (ht : s ≤ 4) :
    sieveConst ≤ s*sieveF s := by
  have h := compare (f:=fun _ => (0:ℝ)) (g:=fun t => t*sieveF t) hs (by
    intro x hx
    obtain ⟨hl,hr⟩ := hx
    refine ⟨_,_,hasDerivAt_const x _,(hasDerivAt_id' x).mul
      (sieveF_hasDerivAt (by linarith)),?_⟩
    have e : 1 * sieveF x + x * ((sievef (x-1)-sieveF x)/x) = sievef (x-1) := by
      have hpos : 0 < x := by linarith
      field_simp
      ring
    rw [e,sievef_Icc_two_four (by linarith) (by linarith)]
    exact div_nonneg (mul_nonneg (by linarith [sieve_bounds.1])
      (Real.log_nonneg (by linarith))) (by linarith))
  rw [sieveF_Icc_one_three (by norm_num) le_rfl] at h
  linarith

theorem f_bottom : 0.9924 ≤ sievef 5 := by
  have hlog : (1.2527:ℝ) ≤ Real.log (3.5) := by
    have h := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 5/9)
      (by norm_num : (5:ℝ)/9 < 1) 10
    rw [show ((1:ℝ)+5/9)/(1-5/9) = 3.5 by norm_num] at h
    norm_num [sum_range_succ] at h
    linarith
  have h := compare (f:=fun t => sieveConst * Real.log (t-1))
    (g:=fun t => t*sievef t) (by norm_num : (4:ℝ) ≤ 4.5) (by
      intro x hx
      obtain ⟨hl,hr⟩ := hx
      have h1 : 0 < x-1 := by linarith
      have h0 : 0 < x := by linarith
      refine ⟨_,_,(((hasDerivAt_id' x).sub_const 1).log h1.ne').const_mul _,
        (hasDerivAt_id' x).mul (sievef_hasDerivAt (by linarith)),?_⟩
      rw [one_mul, mul_div_cancel₀ _ h0.ne',add_sub_cancel,← mul_div_assoc,mul_one]
      exact (div_le_iff₀ h1).mpr (by linarith [baseline (s:=x-1) (by linarith) (by linarith)]))
  have hh := compare (f:=fun t => t) (g:=fun t => t*sievef t) (by norm_num : (4.5:ℝ) ≤ 5) (by
    intro x hx
    have hl := hx.1
    have h0 : 0 < x := by linarith
    refine ⟨_,_,hasDerivAt_id' x,(hasDerivAt_id' x).mul (sievef_hasDerivAt (by linarith)),?_⟩
    rw [one_mul, mul_div_cancel₀ _ h0.ne',add_sub_cancel]
    exact sub_nonneg.mp (sievePhi_nonneg (by linarith : 1 ≤ x-1)))
  rw [sievef_Icc_two_four (by norm_num) le_rfl,show (4.5:ℝ)-1=3.5 by norm_num] at h
  have hl := mul_le_mul sieve_bounds.1 hlog (by norm_num) (by linarith [sieve_bounds.1])
  linarith only [h,hh,hl]

#print axioms chord
#print axioms f_bottom
end
end Profile40
