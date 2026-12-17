import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/- SPDX-License-Identifier: Apache-2.0
   These upper bounds do not require a lower bound on p, a gap cutoff
   or distinctness of the p values. No external scan enters the proof. -/
namespace FISixBoundary
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def Valid (X l m : ℕ) : Prop :=
  l.Prime ∧ l^2+m^2 < X/2 ∧ (l^2+m^2).Prime ∧ (X-(l^2+m^2)).Prime

instance (X l m : ℕ) : Decidable (Valid X l m) := by
  unfold Valid
  letI := Nat.decidablePrime'
  infer_instance

lemma cover_five : ∀ i j : Fin 71, Valid 9938 i.val j.val →
    i.val = 3 ∨ j.val = 6 ∨ j.val = 24 ∨ j.val = 30 := by
  decide +kernel

theorem limit_five {n : ℕ} (l m : Fin n → ℕ)
    (hr : ∀ i, Valid 9938 (l i) (m i)) (hl : Function.Injective l)
    (hm : Function.Injective m) : n ≤ 4 := by
  have h (i) : l i = 3 ∨ m i = 6 ∨ m i = 24 ∨ m i = 30 := by
    have hx := (hr i).2.1
    change l i ^ 2 + m i ^ 2 < 4969 at hx
    have hu : l i < 71 := by nlinarith
    have hv : m i < 71 := by nlinarith
    exact cover_five ⟨l i,hu⟩ ⟨m i,hv⟩ (hr i)
  let key (i) : Fin 4 :=
    if l i = 3 then 0 else if m i = 6 then 1 else if m i = 24 then 2 else 3
  have hi : Function.Injective key := by
    intro i j hij
    have h1 := h i
    have h2 := h j
    have hs : l i = l j ∨ m i = m j := by
      unfold key at hij
      split_ifs at hij <;> omega
    exact hs.elim (fun he => hl he) (fun he => hm he)
  simpa using Fintype.card_le_of_injective key hi

#print axioms limit_five

lemma cover_six : ∀ i j : Fin 86, Valid 14468 i.val j.val →
    i.val = 41 ∨ j.val = 6 ∨ j.val = 30 ∨ j.val = 36 ∨ j.val = 60 := by
  decide +kernel

theorem limit_six {n : ℕ} (l m : Fin n → ℕ)
    (hr : ∀ i, Valid 14468 (l i) (m i)) (hl : Function.Injective l)
    (hm : Function.Injective m) : n ≤ 5 := by
  have h (i) : l i = 41 ∨ m i = 6 ∨ m i = 30 ∨ m i = 36 ∨ m i = 60 := by
    have hx := (hr i).2.1
    change l i ^ 2 + m i ^ 2 < 7234 at hx
    have hu : l i < 86 := by nlinarith
    have hv : m i < 86 := by nlinarith
    exact cover_six ⟨l i,hu⟩ ⟨m i,hv⟩ (hr i)
  let key (i) : Fin 5 :=
    if l i = 41 then 0 else if m i = 6 then 1 else if m i = 30 then 2 else if m i = 36 then 3 else 4
  have hi : Function.Injective key := by
    intro i j hij
    have h1 := h i
    have h2 := h j
    have hs : l i = l j ∨ m i = m j := by
      unfold key at hij
      split_ifs at hij <;> omega
    exact hs.elim (fun he => hl he) (fun he => hm he)
  simpa using Fintype.card_le_of_injective key hi

#print axioms limit_six

end FISixBoundary
