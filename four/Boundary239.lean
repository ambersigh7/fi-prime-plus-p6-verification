import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/- SPDX-License-Identifier: Apache-2.0
   These upper bounds do not require a lower bound on p, a gap cutoff
   or distinctness of the p values. No external scan enters the proof. -/
namespace FIBoundary
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def Valid (X l m : ℕ) : Prop :=
  l.Prime ∧ l^2+m^2 < X/2 ∧ (l^2+m^2).Prime ∧ (X-(l^2+m^2)).Prime

instance (X l m : ℕ) : Decidable (Valid X l m) := by
  unfold Valid
  letI := Nat.decidablePrime'
  infer_instance

lemma small1 : ∀ i j : Fin 48, Valid 4598 i.val j.val → j.val = 6 ∨ j.val = 30 := by
  decide +kernel

lemma small2 : ∀ i j : Fin 65, Valid 8198 i.val j.val →
    i.val = 3 ∨ i.val = 29 ∨ j.val = 30 := by
  decide +kernel

theorem limit_three {n : ℕ} (l m : Fin n → ℕ)
    (hr : ∀ i, Valid 4598 (l i) (m i)) (hm : Function.Injective m) : n ≤ 2 := by
  have h (i) : m i = 6 ∨ m i = 30 := by
    have hx := (hr i).2.1
    change l i ^ 2 + m i ^ 2 < 2299 at hx
    have hl : l i < 48 := by nlinarith
    have hu : m i < 48 := by nlinarith
    exact small1 ⟨l i,hl⟩ ⟨m i,hu⟩ (hr i)
  let key (i) : Fin 2 := if m i = 6 then 0 else 1
  have hi : Function.Injective key := by
    intro i j hij
    apply hm
    have h1 := h i
    have h2 := h j
    unfold key at hij
    split at hij <;> split at hij <;> omega
  simpa using Fintype.card_le_of_injective key hi

theorem limit_four {n : ℕ} (l m : Fin n → ℕ)
    (hr : ∀ i, Valid 8198 (l i) (m i)) (hl : Function.Injective l)
    (hm : Function.Injective m) : n ≤ 3 := by
  have h (i) : l i = 3 ∨ l i = 29 ∨ m i = 30 := by
    have hx := (hr i).2.1
    change l i ^ 2 + m i ^ 2 < 4099 at hx
    have hu : l i < 65 := by nlinarith
    have hv : m i < 65 := by nlinarith
    exact small2 ⟨l i,hu⟩ ⟨m i,hv⟩ (hr i)
  let key (i) : Fin 3 := if l i = 3 then 0 else if l i = 29 then 1 else 2
  have hi : Function.Injective key := by
    intro i j hij
    have h1 := h i
    have h2 := h j
    have hs : l i = l j ∨ m i = m j := by
      unfold key at hij
      split_ifs at hij <;> omega
    exact hs.elim (fun he => hl he) (fun he => hm he)
  simpa using Fintype.card_le_of_injective key hi

#print axioms limit_three
#print axioms limit_four
end FIBoundary
