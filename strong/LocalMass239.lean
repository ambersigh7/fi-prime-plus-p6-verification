import Intervals239

/- SPDX-License-Identifier: Apache-2.0
   Quantitative window mass. The endpoint trimming and diagonal selection
   adapt Intervals239.lean adapted here from v1.0.0. -/
namespace Rough239.Scale
open Conjectures.Goldbach
open Ogp12SieveEven_aux Ogp12SieveShift_aux Ogp12ErdosTotal_aux
open GaussianChen Ogp12FiPrimes_aux
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {a b : ℝ}

def localSet (a : ℝ) (X L H : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (pool a X A).filter fun p => L < p ∧ p ≤ H

def volume (c : ℝ) (X L H : ℕ) : ℝ :=
  c * ((H:ℝ) - L) / (Real.log X)^3

lemma window_lower (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ) (W : Window j), ∀ᶠ X : ℕ in atTop, Even X →
      ∀ A : Finset ℕ, (A.card:ℝ) ≤ 10*(X:ℝ)^b →
        volume c X (W.lo X) (W.hi X) ≤ ((W.eligible a X A).card:ℝ) := by
  obtain ⟨d,hd,hv⟩ := vseV_lower
  let B := psi 1 * (Real.pi / 2)
  have hB : 0 < B := by have := psi_one.1; unfold B; positivity
  refine ⟨0.0002 * d * B / 1.00001, by positivity, ?_⟩
  intro j W
  obtain ⟨C,hc,hC⟩ := discarded_bound ha hb
  filter_upwards [W.win_count, hv, W.raw, W.base_pos, hC,
    W.small (max_lt ha' (by linarith : b+230/239 < 1)) C (by norm_num : (0:ℝ) < 0.0001),
    ssLog.eventually (eventually_gt_atTop 0)] with X hcX hV hr hp hD hsmall hl
  intro he A hA
  have hu : W.wins X ⊆ W.eligible a X A ∪ discarded a X A := by
    intro p h
    by_cases hd' : p ∈ discarded a X A
    · exact mem_union_right _ hd'
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,hd'⟩)
  have hn : ((W.wins X).card:ℝ) ≤ ((W.eligible a X A).card:ℝ) + ((discarded a X A).card:ℝ) := by
    exact_mod_cast (card_le_card hu).trans (card_union_le _ _)
  have hs : 0.0002 * W.scale X ≤ ((W.eligible a X A).card:ℝ) := by
    linarith only [hn,hcX he,hD A hA,hsmall]
  change B * ((W.hi X:ℝ)-W.lo X) ≤ _ at hr
  change d < Real.log X * ssV X (vssZ X) at hV
  change 0 < Real.log X at hl
  have h₁ := mul_le_mul_of_nonneg_left hr hd.le
  have h₂ := mul_le_mul_of_nonneg_right hV.le
    (show 0 ≤ 1.00001 * W.base X * Real.log X ^ 2 by positivity)
  refine le_trans ?_ hs
  rw [volume,div_le_iff₀ (by positivity),Window.scale,div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  linarith only [h₁,h₂]

-- Trimming costs at most half the interval length.
lemma trim_half (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ L H, Wide k X L H →
      let M := max L ⌈Real.sqrt X⌉₊
      ((H:ℝ)-L) ≤ 2 * ((H:ℝ)-M) := by
  filter_upwards [Window.save (k:=k) (by norm_num : (1/2:ℝ) < 1) 4,
    ssLog.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with X hs hl hx
  intro L H hw
  change 2 ≤ Real.log X at hl
  have hl' : 0 < Real.log X := by linarith
  have hr : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hx)
  have hc : (↑(⌈Real.sqrt X⌉₊):ℝ) ≤ 2 * Real.sqrt X := by
    linarith only [hr,Nat.ceil_lt_add_one (Real.sqrt_nonneg (X:ℝ))]
  rw [← Real.sqrt_eq_rpow,Window.budget,le_div_iff₀ (by positivity),pow_add,← mul_assoc] at hs
  have hs' := le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by linarith : 1 ≤ Real.log X))) hs
  let M := max L ⌈Real.sqrt X⌉₊
  have hm : (M:ℝ) ≤ L + 2 * Real.sqrt X := by
    unfold M
    rw [Nat.cast_max]
    exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) L])
  apply le_of_mul_le_mul_right _ (pow_pos hl' k)
  linarith only [hs',hw.2.2,mul_le_mul_of_nonneg_right hm (pow_nonneg hl'.le k)]

/-- One constant works simultaneously for every fixed logarithmic scale. -/
theorem local_mass (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∀ᶠ X : ℕ in atTop, Even X →
      ∀ L H, Wide k X L H → ∀ A : Finset ℕ, (A.card:ℝ) ≤ 10 * (X:ℝ)^b →
        volume c X L H ≤ ((localSet a X L H A).card:ℝ) := by
  obtain ⟨c,hc,h⟩ := window_lower ha ha' hb
  refine ⟨c/2,by positivity,?_⟩
  intro k
  let P (X L H : ℕ) := Even X → ∀ A : Finset ℕ, (A.card:ℝ) ≤ 10 * (X:ℝ)^b →
    volume (c/2) X L H ≤ ((localSet a X L H A).card:ℝ)
  have pick (X : ℕ) : ∃ L H : ℕ, H ≤ X ∧
      (1 ≤ Real.log X → Wide k X L H) ∧
      (P X L H → ∀ s t, Wide k X s t → P X s t) := by
    by_cases hall : ∀ s t, Wide k X s t → P X s t
    · refine ⟨0,X,le_rfl,?_,fun _ => hall⟩
      intro hl
      refine ⟨Nat.zero_le _,le_rfl,?_⟩
      rw [Nat.cast_zero,sub_zero]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
    push Not at hall
    obtain ⟨s,t,hw,hn⟩ := hall
    exact ⟨s,t,hw.2.1,fun _ => hw,fun hp => (hn hp).elim⟩
  choose L H hp using pick
  let M := fun X => max (L X) ⌈Real.sqrt X⌉₊
  have ht : ∀ᶠ X : ℕ in atTop, M X ≤ H X ∧
      (X:ℝ) ≤ ((H X:ℝ) - M X) * Real.log X ^ (k+1) := by
    filter_upwards [trim k,ssLog.eventually (eventually_ge_atTop 1)] with X hX hl
    exact hX _ _ ((hp X).2.1 hl)
  let W : Window (k+1) :=
    {lo := fun X => min (M X) (H X)
     hi := H
     ordered := fun X => min_le_right _ _
     bounded := fun X => (hp X).1
     wide := by
       filter_upwards [ht] with X hx
       rw [min_eq_left hx.1]
       exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)),hx.2⟩}
  filter_upwards [h _ W,ht,trim_half k,ssLog.eventually (eventually_ge_atTop 1)]
    with X hX htX hh hl
  intro he s t hst
  have hP : P X (L X) (H X) := by
    intro hev A hA
    refine le_trans ?_ (le_trans (hX hev A hA) (Nat.cast_le.mpr (card_le_card ?_)))
    · change volume (c/2) X (L X) (H X) ≤ volume c X (min (M X) (H X)) (H X)
      rw [min_eq_left htX.1,volume,volume]
      apply div_le_div_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hl) _)
      have hlen : ((H X:ℝ)-L X) ≤ 2 * ((H X:ℝ)-M X) := hh _ _ ((hp X).2.1 hl)
      linarith only [mul_le_mul_of_nonneg_left hlen hc.le]
    · intro p hmem
      obtain ⟨hp',hl',hu⟩ := W.available hmem
      change min (M X) (H X) < p at hl'
      rw [min_eq_left htX.1] at hl'
      exact mem_filter.mpr ⟨hp',lt_of_le_of_lt (le_max_left _ _) hl',hu⟩
  exact (hp X).2.2 hP s t hst he

#print axioms local_mass
end
end Rough239.Scale
