import JointWindows239

/- SPDX-License-Identifier: Apache-2.0
   Bounds on the log of the state count and response to test functions. -/
namespace Rough239.Scale
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {a b c : ℝ} {k n X h : ℕ} {B : Finset ℕ}

theorem entropy (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∀ᶠ X : ℕ in atTop, Even X →
      ∀ (n : ℕ) (B : Finset ℕ), Budget b X B n → ∀ L H : Fin n → ℕ,
      (∀ i, Wide k X (L i) (H i)) →
      (n:ℝ) * (Real.log X + Real.log c - ((k:ℝ) + 3) * Real.log (Real.log X)) ≤
        Real.log (states a X B L H).card ∧
      Real.log (states a X B L H).card ≤ (n:ℝ) * Real.log X := by
  obtain ⟨c,hc,hv⟩ := joint_volume ha ha' hb
  refine ⟨c,hc,fun k => ?_⟩
  filter_upwards [hv k,eventually_gt_atTop 1] with X hvX hx
  intro he n B hB L H hw
  obtain ⟨hl,hu⟩ := hvX he n B hB L H hw
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hlog := Real.log_pos hx'
  have hm : (c * (X:ℝ) / Real.log X ^ (k+3)) ^ n ≤ ((states a X B L H).card:ℝ) := by
    refine le_trans ?_ hl
    calc
      _ = ∏ _i : Fin n, (c * (X:ℝ) / Real.log X ^ (k+3)) := by
        rw [prod_const,card_univ,Fintype.card_fin]
      _ ≤ _ := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
        rw [volume,pow_add,← div_div]
        exact div_le_div_of_nonneg_right (by
          rw [div_le_iff₀ (by positivity),mul_assoc]
          exact mul_le_mul_of_nonneg_left (hw i).2.2 hc.le) (by positivity)
  have hM : ((states a X B L H).card:ℝ) ≤ (X:ℝ)^n := by
    refine hu.trans ?_
    calc
      _ ≤ ∏ _i : Fin n, (X:ℝ) := by
        refine prod_le_prod₀ (fun i _ => sub_nonneg.mpr (Nat.cast_le.mpr (hw i).1)) fun i _ => ?_
        exact (sub_le_self _ (by positivity)).trans (Nat.cast_le.mpr (hw i).2.1)
      _ = _ := by simp
  have hp : 0 < (c * (X:ℝ) / Real.log X ^ (k+3)) ^ n := by positivity
  constructor
  · have ht := Real.log_le_log hp hm
    rw [Real.log_pow,Real.log_div (by positivity) (by positivity),
      Real.log_mul hc.ne' (by positivity),Real.log_pow] at ht
    push_cast at ht
    rwa [add_comm (Real.log X)]
  · simpa only [Real.log_pow] using Real.log_le_log (hp.trans_le hm) hM

/-- Uniform in the dimension n, forbidden set and all windows, with fixed k. -/
theorem exponent (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ (n : ℕ) (B : Finset ℕ), Budget b X B n →
      ∀ L H : Fin n → ℕ, (∀ i, Wide k X (L i) (H i)) →
      (n:ℝ) * ((1-ε) * Real.log X) ≤ Real.log (states a X B L H).card ∧
      Real.log (states a X B L H).card ≤ (n:ℝ) * Real.log X := by
  obtain ⟨c,hc,hs⟩ := entropy ha ha' hb
  have hsave := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Conjectures.Goldbach.Ogp12FiWeighted_aux.power_saving
      (show 1-ε < 1 by linarith) c⁻¹ 0 (k+3))
  filter_upwards [hs k,hsave,eventually_gt_atTop 1] with X hX hv hx
  intro he n B hB L H hw
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hlog := Real.log_pos hx'
  obtain ⟨hl,hu⟩ := hX he n B hB L H hw
  refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) hl,hu⟩
  change c⁻¹ * Real.log X ^ 0 * (X:ℝ)^(1-ε) ≤ (X:ℝ) / Real.log X ^ (k+3) at hv
  rw [pow_zero,mul_one] at hv
  have ht := Real.log_le_log (by positivity) hv
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),Real.log_pow] at ht
  push_cast at ht
  linarith only [ht]

def left (X h : ℕ) (t : ℝ) := min ⌊t * X⌋₊ (X-h)

lemma near {t : ℝ} (hx : 1 < X) (hh : 0 < h) (hh' : h ≤ X)
    (hs : (X:ℝ) ≤ h * Real.log X ^ k) (ht : 0 ≤ t ∧ t ≤ 1) :
    Wide k X (left X h t) (left X h t + h) ∧
    ∀ p : ℕ, left X h t < p → p ≤ left X h t + h → |(p:ℝ)/X - t| ≤ (h:ℝ)/X := by
  have hl : left X h t ≤ X-h := min_le_right _ _
  refine ⟨⟨by omega,by omega,?_⟩,?_⟩
  · rw [Nat.cast_add,add_sub_cancel_left]
    exact hs
  intro p hp hp'
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h₀ : (left X h t:ℝ) ≤ t * X :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (mul_nonneg ht.1 hx'.le))
  have h₁ : t * X ≤ (left X h t:ℝ) + h := by
    unfold left
    rcases le_total ⌊t * X⌋₊ (X-h) with he|he
    · rw [min_eq_left he]
      exact (Nat.lt_floor_add_one _).le.trans
        (add_le_add_right (Nat.one_le_cast.mpr hh) _)
    · rw [min_eq_right he,Nat.cast_sub hh',sub_add_cancel]
      exact mul_le_of_le_one_left hx'.le ht.2
  have h₂ : (left X h t:ℝ) < p := by exact_mod_cast hp
  have h₃ : (p:ℝ) ≤ (left X h t:ℝ) + h := by exact_mod_cast hp'
  rw [div_sub' hx'.ne',abs_div,abs_of_pos hx']
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hx'.le

lemma response {s t : Fin n → ℝ} {δ : ℝ} (hs : ∀ i, |s i - t i| ≤ δ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (f : ℝ → ℝ) (hf : ∀ x y, |f x - f y| ≤ |x-y|) :
    |(∑ i, w i * f (s i)) - ∑ i, w i * f (t i)| ≤ δ := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * δ := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left ((hf _ _).trans (hs i)) (hw i)
    _ = _ := by rw [← sum_mul,hw',one_mul]

theorem prescribe (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ (n : ℕ) (B : Finset ℕ), Budget b X B n →
      ∀ h : ℕ, 0 < h → h ≤ X → (X:ℝ) ≤ h * Real.log X ^ k →
      ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) →
      ∃ p : Fin n → ℕ, Compatible a X B p ∧
        (∀ i, |(p i:ℝ)/X - t i| ≤ (h:ℝ)/X) ∧
        ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        ∀ f : ℝ → ℝ, (∀ x y, |f x - f y| ≤ |x-y|) →
        |(∑ i, w i * f ((p i:ℝ)/X)) - ∑ i, w i * f (t i)| ≤ (h:ℝ)/X := by
  obtain ⟨c,hc,hv⟩ := joint_volume ha ha' hb
  filter_upwards [hv k,eventually_gt_atTop 1] with X hvX hx
  intro he n B hB h hh hh' hs t ht
  let L := fun i => left X h (t i)
  let H := fun i => L i + h
  have hw (i) : Wide k X (L i) (H i) := (near hx hh hh' hs (ht i)).1
  have hp := lt_of_lt_of_le (prod_pos fun i _ => volume_pos hx hc (hw i))
    (hvX he n B hB L H hw).1
  obtain ⟨p,hp'⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨hr,hcomp⟩ := mem_states.mp hp'
  have hnear (i) := (near hx hh hh' hs (ht i)).2 _ (hr i).1 (hr i).2
  exact ⟨p,hcomp,hnear,response (s:=fun i => (p i:ℝ)/X) (t:=t) hnear⟩

def width (k X : ℕ) := ⌈(X:ℝ) / Real.log X ^ k⌉₊

def ensemble (a : ℝ) (k X : ℕ) (B : Finset ℕ) (t : Fin n → ℝ) :=
  let L := fun i => left X (width k X) (t i)
  states a X B L (fun i => L i + width k X)

/-- At the rounded minimum width the uniform probability measure on all
    admissible tuples in the specified windows has the same error bound. -/
theorem normalized_response (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ (n : ℕ) (B : Finset ℕ), Budget b X B n →
      ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) →
      let S := ensemble a k X B t
      let ρ := (S.card:ℝ)⁻¹
      (∑ _p ∈ S, ρ) = 1 ∧
      ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∀ f : ℝ → ℝ, (∀ x y, |f x - f y| ≤ |x-y|) →
      |(∑ p ∈ S, ρ * (∑ i, w i * f ((p i:ℝ)/X))) - ∑ i, w i * f (t i)| ≤
        1 / Real.log X ^ k + 1 / (X:ℝ) := by
  obtain ⟨c,hc,hv⟩ := joint_volume ha ha' hb
  filter_upwards [hv k,eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))] with X hvX hx hl
  intro he n B hB t ht S ρ
  change 1 ≤ Real.log X at hl
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog : 0 < Real.log X ^ k := zero_lt_one.trans_le (one_le_pow₀ hl)
  let d := width k X
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have hd' : d ≤ X := Nat.ceil_le.mpr (div_le_self hx'.le (one_le_pow₀ hl))
  have hs : (X:ℝ) ≤ d * Real.log X ^ k := (div_le_iff₀ hlog).mp (Nat.le_ceil _)
  let L := fun i => left X d (t i)
  let H := fun i => L i + d
  have hw (i) : Wide k X (L i) (H i) := (near hx hd hd' hs (ht i)).1
  have hp : 0 < (S.card:ℝ) := lt_of_lt_of_le (prod_pos fun i _ => volume_pos hx hc (hw i))
    (hvX he n B hB L H hw).1
  have hnorm : (∑ _p ∈ S, ρ) = 1 := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ hp.ne'
  refine ⟨hnorm,?_⟩
  intro w h0 h1 f hf
  let F := fun p : Fin n → ℕ => ∑ i, w i * f ((p i:ℝ)/X)
  let y := ∑ i, w i * f (t i)
  have hy : y = ∑ _p ∈ S, ρ * y := by rw [← sum_mul,hnorm,one_mul]
  change |(∑ p ∈ S, ρ * F p) - y| ≤ _
  rw [hy,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ S, ρ * ((d:ℝ)/X) := by
      refine sum_le_sum fun p hmem => ?_
      have hr : ∀ i, L i < p i ∧ p i ≤ H i := (mem_states.mp hmem).1
      have hnear (i) := (near hx hd hd' hs (ht i)).2 _ (hr i).1 (hr i).2
      have hρ : 0 ≤ ρ := inv_nonneg.mpr hp.le
      rw [← mul_sub,abs_mul,abs_of_nonneg hρ]
      exact mul_le_mul_of_nonneg_left
        (response (s:=fun i => (p i:ℝ)/X) (t:=t) hnear w h0 h1 f hf) hρ
    _ = (d:ℝ)/X := by rw [← sum_mul,hnorm,one_mul]
    _ ≤ ((X:ℝ) / Real.log X ^ k + 1) / X :=
      div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hx'.le
    _ = _ := by rw [add_div,div_right_comm,div_self hx'.ne']

#print axioms normalized_response
#print axioms entropy
#print axioms exponent
#print axioms prescribe
end
end Rough239.Scale
