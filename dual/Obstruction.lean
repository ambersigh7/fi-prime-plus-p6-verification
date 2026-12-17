import Pricing

/- SPDX-License-Identifier: Apache-2.0
   An integral obstruction to all nonnegative single-factor penalties
   supported up to 0.30 for the specified two-kernel model. -/
namespace AdditiveDual
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {z u : ℝ} {w C : ℝ → ℝ}

/-- The cost can be any integrable majorant, even with extra cost outside the window. -/
structure Admissible (z : ℝ) (w C : ℝ → ℝ) : Prop where
  lo : 0 < z
  hi : z ≤ 1/16
  nonneg : ∀ t, 0 ≤ w t
  support : ∀ t, 0.30 < t → w t = 0
  covers : Covers z w
  nn : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ C t
  charge : ∀ t ∈ Set.Icc z 0.30, price z t * w t ≤ C t

lemma averaged (h : Admissible z w C) (hu : u ∈ Set.Ioo (0:ℝ) (1/2)) :
    458 * 1.013 ≤ ∑ i ∈ range 229, pair C i u := by
  let j := ⌊229*z⌋₊
  have hj : (j:ℝ) ≤ 229*z := Nat.floor_le (by have := h.lo; positivity)
  have hj' : 229*z < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj0 : j ≤ 14 := by
    have : (j:ℝ) < 15 := by linarith [h.hi]
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  obtain ⟨ps,hcert⟩ := certified j hj0
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hcert
  obtain ⟨⟨hv,hm⟩,hf⟩ := hcert
  have hv' := List.all_eq_true.mpr hv
  have alloc := allocation hv' (fun i => pair w i u) (packet_cover h.covers hj' hu)
  have lower : 101300 ≤ (mass ps : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ 458/100000 * (∑ i ∈ range 229, (usage i ps : ℝ)*pair w i u) := by
      linarith only [alloc,lower]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have bound (t : ℝ) (h1 : (i:ℝ) ≤ 229*t) (h2 : 229*t ≤ i+1) :
          458*(usage i ps:ℝ)/100000 * w t ≤ C t := by
        have hi' : (i:ℝ)+1 ≤ 229 := by exact_mod_cast mem_range.mp hi
        have hi0 := Nat.cast_nonneg (α:=ℝ) i
        have hc := h.nn t ⟨by linarith,by linarith⟩
        by_cases hsmall : i ≤ j
        · simpa only [unused hv' hsmall,Nat.cast_zero,mul_zero,zero_div,zero_mul] using hc
        have hs : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.lt_of_not_ge hsmall
        have ht : z ≤ t := by linarith
        rcases le_or_gt t 0.30 with hb|hb
        · have hm' : i < 69 := by exact_mod_cast (show (i:ℝ)<69 by linarith)
          have hs' := grid_price h.hi hj (h.lo.trans_le ht) hb h1 h2 (hf i (List.mem_range.mpr hm'))
          exact (mul_le_mul_of_nonneg_right hs' (h.nonneg t)).trans (h.charge t ⟨ht,hb⟩)
        rw [h.support t hb,mul_zero]
        exact hc
      obtain ⟨hu1,hu2⟩ := hu
      have h1 := bound (((i:ℝ)+u)/229) (by linarith) (by linarith)
      have h2 := bound (((i:ℝ)+1-u)/229) (by linarith) (by linarith)
      unfold pair
      linarith only [h1,h2]

lemma integrate_pairs {F : ℝ → ℝ} (hf : IntervalIntegrable F volume 0 229)
    (h : ∀ u ∈ Set.Ioo (0:ℝ) (1/2), 458*1.013 ≤
      ∑ i ∈ range 229, (F ((i:ℝ)+u) + F ((i:ℝ)+1-u))) :
    229*1.013 ≤ ∫ x in (0:ℝ)..229, F x := by
  have hs (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 229) (hxy : x ≤ y) :
      IntervalIntegrable F volume x y := by
    apply hf.mono_set
    rw [Set.uIcc_of_le hxy,Set.uIcc_of_le (by norm_num : (0:ℝ)≤229)]
    exact Set.Icc_subset_Icc hx hy
  have halves (i : ℕ) (hi : i ∈ range 229) :
      IntervalIntegrable (fun u => F ((i:ℝ)+u)) volume 0 (1/2) ∧
      IntervalIntegrable (fun u => F ((i:ℝ)+1-u)) volume 0 (1/2) := by
    have hi' : (i:ℝ)+1 ≤ 229 := by exact_mod_cast mem_range.mp hi
    have hi0 := Nat.cast_nonneg (α:=ℝ) i
    constructor
    · simpa using (hs i (i+1/2) hi0 (by linarith) (by linarith)).comp_add_left (i:ℝ)
    · have ht := ((hs (i+1/2) (i+1) (by linarith) hi' (by linarith)).comp_sub_left ((i:ℝ)+1)).symm
      rwa [sub_self,show (i:ℝ)+1-(i+1/2)=1/2 by ring] at ht
  let g (i : ℕ) (u : ℝ) := F ((i:ℝ)+u) + F ((i:ℝ)+1-u)
  have hg (i : ℕ) (hi : i ∈ range 229) : IntervalIntegrable (g i) volume 0 (1/2) :=
    (halves i hi).1.add (halves i hi).2
  have hg' : IntervalIntegrable (fun u => ∑ i ∈ range 229, g i u) volume 0 (1/2) := by
    rw [show (fun u => ∑ i ∈ range 229, g i u) = ∑ i ∈ range 229, g i by
      funext u
      generalize range 229 = s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,Pi.add_apply,ih]]
    exact IntervalIntegrable.sum (range 229) (f:=g) hg
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ)≤1/2)
    (intervalIntegrable_const (c:=(458*1.013:ℝ))) hg' h
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_finsetSum hg] at hm
  have adj (i : ℕ) (hi : i < 229) : IntervalIntegrable F volume (i:ℝ) ((i+1:ℕ):ℝ) :=
    hs _ _ (by positivity) (by exact_mod_cast hi) (by push_cast; linarith)
  have eq := intervalIntegral.sum_integral_adjacent_intervals (a:=fun i : ℕ => (i:ℝ)) adj
  rw [Nat.cast_zero,show ((229:ℕ):ℝ)=229 by norm_num] at eq
  rw [← eq]
  refine le_trans (le_trans (by norm_num : (229:ℝ)*1.013 ≤ (1/2-0)*(458*1.013)) hm) ?_
  refine le_of_eq (sum_congr rfl ?_)
  intro i hi
  have hi' : (i:ℝ)+1 ≤ 229 := by exact_mod_cast mem_range.mp hi
  have hi0 := Nat.cast_nonneg (α:=ℝ) i
  unfold g
  rw [intervalIntegral.integral_add (halves i hi).1 (halves i hi).2,
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
    add_zero,sub_zero,show (i:ℝ)+1-1/2=i+1/2 by ring,Nat.cast_add,Nat.cast_one]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hs _ _ hi0 (by linarith) (by linarith)) (hs _ _ (by linarith) hi' (by linarith))

theorem obstruction (h : Admissible z w C) (hc : IntervalIntegrable C volume 0 1) :
    1.013 ≤ ∫ t in (0:ℝ)..1, C t := by
  have hh : IntervalIntegrable (fun x => C (x/229)) volume 0 229 := by
    have hx := hc.comp_mul_right (c:=(229:ℝ)⁻¹)
    simpa only [div_eq_mul_inv,zero_mul,inv_inv,one_mul] using hx
  have hi := integrate_pairs hh (fun _ hu => averaged h hu)
  rw [intervalIntegral.integral_comp_div C (by norm_num : (229:ℝ) ≠ 0),zero_div,
    div_self (by norm_num : (229:ℝ) ≠ 0),smul_eq_mul] at hi
  linarith

#print axioms averaged
#print axioms obstruction
end
end AdditiveDual
