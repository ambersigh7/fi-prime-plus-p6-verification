import Certificates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/- SPDX-License-Identifier: Apache-2.0
   The conservative two-kernel envelope and a uniform lower price on
   every cell used by one of the finite packing certificates. -/
namespace AdditiveDual
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def price (z t : ℝ) : ℝ :=
  let late := 1/(t*(1/2-2*z-t))
  if t < 1/8 then min late (max (1/t) (3.562*z/(t*(1/8-t)))) else late

lemma grid_price {z t : ℝ} {j i m : ℕ} (hz : z ≤ 1/16)
    (hj : (j:ℝ) ≤ 229*z) (ht : 0 < t) (ht' : t ≤ 0.30)
    (hi : (i:ℝ) ≤ 229*t) (hi' : 229*t ≤ (i:ℝ)+1)
    (hf : fits j i m = true) :
    458*m/100000 ≤ price z t := by
  simp only [fits,decide_eq_true_eq] at hf
  have hl := hf.1
  have hc : (2:ℝ)*m*(i+1)*229 ≤
      458*100000 + 2*(m:ℝ)*(i+1)*(4*(j:ℝ)+2*(i:ℝ)) := by exact_mod_cast hl
  have h1 : 229*t*(229*(1-4*z-2*t)) ≤ ((i:ℝ)+1)*(229-4*j-2*i) := by
    have h0 : 0 < 1-4*z-2*t := by linarith
    exact mul_le_mul hi' (by linarith) (by positivity) (by positivity)
  have hlate : 458*m/100000 ≤ 1/(t*(1/2-2*z-t)) := by
    have h0 : 0 < 1/2-2*z-t := by linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hc,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) m)]
  unfold price
  split_ifs with h
  · refine le_min hlate ?_
    rcases hf.2 with hsmall|hlarge
    · apply le_max_of_le_left
      have h2 : (2:ℝ)*m*(i+1) ≤ 100000 := by exact_mod_cast hsmall
      rw [div_le_div_iff₀ (by norm_num) ht]
      linarith only [h2,mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg (α:=ℝ) m)]
    · apply le_max_of_le_right
      have h2 : (1000:ℝ)*(2*m*(i+1))*229 ≤
          8*3562*j*100000 + 1000*(2*(m:ℝ)*(i+1))*(8*(i:ℝ)) := by exact_mod_cast hlarge
      have h3 : 229*t*(229*(1-8*t)) ≤ ((i:ℝ)+1)*(229-8*i) :=
        mul_le_mul hi' (by linarith) (by linarith) (by positivity)
      rw [div_le_div_iff₀ (by norm_num) (mul_pos ht (sub_pos.mpr h))]
      linarith only [h2,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) m),hj]
  · exact hlate

/-- The hypothesis only tests sextuples of distinct exponents summing to one. -/
def Covers (z : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ a b c d e f : ℝ, z < a → a < b → b < c → c < d → d < e → e < f → f < 1 →
    a+b+c+d+e+f=1 → 1 ≤ w a+w b+w c+w d+w e+w f

def pair (w : ℝ → ℝ) (i : ℕ) (u : ℝ) :=
  w (((i:ℝ)+u)/229) + w (((i:ℝ)+1-u)/229)

lemma packet_cover {z u : ℝ} {j : ℕ} {w : ℝ → ℝ} (hw : Covers z w)
    (hj : 229*z < (j:ℝ)+1) (hu : u ∈ Set.Ioo (0:ℝ) (1/2))
    (p : Packet) (hp : valid j p = true) :
    1 ≤ pair w p.a u + pair w p.b u + pair w p.c u := by
  simp only [valid,decide_eq_true_eq] at hp
  obtain ⟨ha,hb,hc,hd,he⟩ := hp
  have ha' : (j:ℝ)+1 ≤ p.a := by exact_mod_cast ha
  have hb' : (p.a:ℝ)+1 ≤ p.b := by exact_mod_cast hb
  have hc' : (p.b:ℝ)+1 ≤ p.c := by exact_mod_cast hc
  have hd' : (p.c:ℝ) < 92 := by exact_mod_cast hd
  have he' : (p.a:ℝ)+p.b+p.c = 113 := by exact_mod_cast he
  obtain ⟨hu,hu'⟩ := hu
  unfold pair
  simp only [← add_assoc]
  exact hw _ _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)

lemma packet_sum {p : Packet} (hl : p.a < 229) (hm : p.b < 229) (hn : p.c < 229)
    (g : ℕ → ℝ) :
    (∑ i ∈ range 229, (unitAt p i : ℝ)*g i) = p.m*(g p.a+g p.b+g p.c) := by
  simp only [unitAt,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,add_mul,sum_add_distrib,
    ite_mul,zero_mul,sum_ite_eq,mem_range,ite_eq_left hl,ite_eq_left hm,ite_eq_left hn]
  ring

lemma allocation {j : ℕ} {ps : List Packet} (hv : ps.all (valid j) = true)
    (g : ℕ → ℝ) (h : ∀ p, valid j p = true → 1 ≤ g p.a+g p.b+g p.c) :
    (mass ps : ℝ) ≤ ∑ i ∈ range 229, (usage i ps : ℝ)*g i := by
  induction ps with
  | nil => simp [mass,usage]
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hv
    have hp := h p hv.1
    specialize ih hv.2
    have ht := hv.1
    simp only [valid,decide_eq_true_eq] at ht
    simp only [mass,usage,Nat.cast_add,add_mul,sum_add_distrib]
    rw [packet_sum (by omega) (by omega) (by omega)]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hp) ih

lemma unused {i j : ℕ} {ps : List Packet} (hv : ps.all (valid j) = true) (hi : i ≤ j) :
    usage i ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hv
    have ht := hv.1
    simp only [valid,decide_eq_true_eq] at ht
    rw [usage,ih hv.2,unitAt,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega)]
end
end AdditiveDual
