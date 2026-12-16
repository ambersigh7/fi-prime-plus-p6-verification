import LocalMass239

/- SPDX-License-Identifier: Apache-2.0
   A state is an ordered list of prime summands. Multiple coordinate
   witnesses for the same list give exactly one state. -/
namespace Rough239.Scale
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {a b c : ℝ} {k n X : ℕ} {B : Finset ℕ}

def Compatible (a : ℝ) (X : ℕ) (B : Finset ℕ) (p : Fin n → ℕ) : Prop :=
  ∃ u : Fin n → Row,
    (∀ i, (u i).1 = p i ∧ Data a X (u i).1 (u i).2.1 (u i).2.2 ∧
      Disjoint (mark X (u i)) B) ∧
    ∀ i j, i ≠ j → Disjoint (mark X (u i)) (mark X (u j))

def states (a : ℝ) (X : ℕ) (B : Finset ℕ) (L H : Fin n → ℕ) :=
  (Fintype.piFinset (fun i => Ioc (L i) (H i))).filter (Compatible a X B)

lemma mem_states {L H p : Fin n → ℕ} : p ∈ states a X B L H ↔
    (∀ i, L i < p i ∧ p i ≤ H i) ∧ Compatible a X B p := by
  simp only [states,mem_filter,Fintype.mem_piFinset,mem_Ioc]

lemma Compatible.separate {p : Fin n → ℕ} (h : Compatible a X B p) :
    Function.Injective p ∧ ∃ l m : Fin n → ℕ,
      (∀ i, Data a X (p i) (l i) (m i) ∧ Squarefree (l i * (p i * (X-p i)))) ∧
      ∀ i j, i ≠ j → l i ≠ l j ∧ m i ≠ m j ∧
        Nat.Coprime (l i * (p i * (X-p i))) (l j * (p j * (X-p j))) := by
  obtain ⟨u,hu,hs⟩ := h
  have hrow (i) := structure_of_row (r:=u i) (hu i).2.1
  constructor
  · intro i j he
    by_contra hn
    have hh : (u i).1 = (u j).1 := by rw [(hu i).1,(hu j).1,he]
    exact disjoint_left.mp (hs i j hn) (mark_mem X (u i)) (by rw [hh]; exact mark_mem _ _)
  refine ⟨fun i => (u i).2.1,fun i => (u i).2.2,?_,?_⟩
  · intro i
    rw [← (hu i).1]
    exact ⟨(hu i).2.1,(hrow i).1⟩
  · intro i j hn
    have hd := hs i j hn
    rw [← (hu i).1,← (hu j).1]
    refine ⟨?_,?_,?_⟩
    · intro h'
      change (u i).2.1 = (u j).2.1 at h'
      exact disjoint_left.mp hd (by simp [mark,tags] : (u i).2.1 ∈ mark X (u i))
        (by rw [h']; simp [mark,tags])
    · intro h'
      change (u i).2.2 = (u j).2.2 at h'
      exact disjoint_left.mp hd (by simp [mark,tags] : (u i).2.2 ∈ mark X (u i))
        (by rw [h']; simp [mark,tags])
    · exact (Nat.disjoint_primeFactors (hrow i).1.ne_zero (hrow j).1.ne_zero).mp
        (hd.mono (hrow i).2 (hrow j).2)

def Budget (b : ℝ) (X : ℕ) (B : Finset ℕ) (n : ℕ) : Prop :=
  (B.card:ℝ) + 9 * n ≤ 10 * (X:ℝ)^b

def Lower (a b c : ℝ) (k X : ℕ) : Prop :=
  ∀ L H, Wide k X L H → ∀ A : Finset ℕ, (A.card:ℝ) ≤ 10 * (X:ℝ)^b →
    volume c X L H ≤ ((localSet a X L H A).card:ℝ)

def tail {α : Type} (v : Fin (n+1) → α) (i : Fin n) := v i.succ

lemma step (hx : 1 < X) (h : Lower a b c k X) (hB : Budget b X B (n+1))
    (L H : Fin (n+1) → ℕ) (hw : Wide k X (L 0) (H 0))
    (p : Fin n → ℕ) (hp : p ∈ states a X B (tail L) (tail H)) :
    volume c X (L 0) (H 0) ≤
      (((states a X B L H).filter fun v => tail v = p).card:ℝ) := by
  obtain ⟨hw',u,hu,hd⟩ := mem_states.mp hp
  let U := univ.biUnion fun i => mark X (u i)
  have hU : U.card ≤ n*9 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun i _ => mark_size (r:=u i) (hu i).2.1)).trans ?_)
    simp
  have hs : (↑((B ∪ U).card):ℝ) ≤ 10 * (X:ℝ)^b := by
    have h₁ : (↑((B ∪ U).card):ℝ) ≤ (B.card:ℝ) + (n:ℝ)*9 := by
      exact_mod_cast (card_union_le B U).trans (Nat.add_le_add le_rfl hU)
    unfold Budget at hB
    push_cast at hB
    linarith
  refine (h _ _ hw _ hs).trans (Nat.cast_le.mpr ?_)
  let prepend : ℕ → (Fin (n+1) → ℕ) := fun q => Fin.cons q p
  apply card_le_card_of_injOn prepend
  · intro q hq
    obtain ⟨hpool,hpos⟩ := mem_filter.mp hq
    obtain ⟨l,m,hdata,havoid⟩ := pool_data hx hpool
    let r : Row := (q,l,m)
    have hsep (i) : Disjoint (mark X r) (mark X (u i)) :=
      disjoint_left.mpr fun _ ht ht' => disjoint_left.mp havoid ht
        (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,ht'⟩))
    refine mem_filter.mpr ⟨mem_states.mpr ⟨?_,Fin.cons r u,?_,?_⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hpos
      | succ j => simpa [prepend,tail] using hw' j
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨rfl,hdata,disjoint_left.mpr fun _ ht hb =>
          disjoint_left.mp havoid ht (mem_union_left _ hb)⟩
      | succ j => simpa [prepend] using hu j
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · rename_i j
        simpa using hsep j
      · rename_i i
        simpa using (hsep i).symm
      · simp only [Fin.cons_succ]
        exact hd _ _ (fun he => hij (congrArg Fin.succ he))
    · funext i
      simp [tail,prepend]
  · intro q _ r _ he
    exact congrFun he 0

lemma volume_pos {L H : ℕ} (hx : 1 < X) (hc : 0 < c) (hw : Wide k X L H) :
    0 < volume c X L H := by
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have hd : 0 < (H:ℝ) - L := by
    by_contra! hn
    have := hw.2.2.trans (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))
    linarith
  unfold volume
  positivity

theorem bounds (hx : 1 < X) (hc : 0 < c) (h : Lower a b c k X) (hB : Budget b X B n)
    (L H : Fin n → ℕ) (hw : ∀ i, Wide k X (L i) (H i)) :
    (∏ i, volume c X (L i) (H i)) ≤ ((states a X B L H).card:ℝ) ∧
    ((states a X B L H).card:ℝ) ≤ ∏ i, ((H i:ℝ) - L i) := by
  constructor
  · induction n with
    | zero =>
      rw [Fin.prod_univ_zero]
      have hp : (fun _ : Fin 0 => 0) ∈ states a X B L H :=
        mem_states.mpr ⟨fun i => Fin.elim0 i,fun _ => (0,0,0),
          fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
      exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ⟨_,hp⟩)
    | succ n ih =>
      let T := states a X B (tail L) (tail H)
      let S := states a X B L H
      have hB' : Budget b X B n := by
        unfold Budget at *
        push_cast at hB
        linarith
      have hi := ih hB' (tail L) (tail H) (fun i => hw i.succ)
      rw [Fin.prod_univ_succ]
      refine (mul_le_mul_of_nonneg_left hi (volume_pos hx hc (hw 0)).le).trans ?_
      calc
        volume c X (L 0) (H 0) * (T.card:ℝ) =
            ∑ _p ∈ T, volume c X (L 0) (H 0) := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ ∑ p ∈ T, ∑ v ∈ S with tail v = p, (1:ℝ) := by
          refine sum_le_sum fun p hp => ?_
          rw [sum_const,nsmul_eq_mul,mul_one]
          exact step hx h hB L H (hw 0) p hp
        _ ≤ ∑ _v ∈ S, (1:ℝ) :=
          sum_fiberwise_le_sum_of_sum_fiber_nonneg (fun _ _ => sum_nonneg fun _ _ => zero_le_one)
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]
  · unfold states
    refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans_eq ?_
    rw [Fintype.card_piFinset,Nat.cast_prod]
    exact prod_congr rfl fun i _ => by rw [Nat.card_Ioc,Nat.cast_sub (hw i).1]

theorem joint_volume (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∀ᶠ X : ℕ in atTop, Even X →
      ∀ (n : ℕ) (B : Finset ℕ), Budget b X B n → ∀ L H : Fin n → ℕ,
      (∀ i, Wide k X (L i) (H i)) →
      (∏ i, volume c X (L i) (H i)) ≤ ((states a X B L H).card:ℝ) ∧
      ((states a X B L H).card:ℝ) ≤ ∏ i, ((H i:ℝ) - L i) := by
  obtain ⟨c,hc,hl⟩ := local_mass ha ha' hb
  refine ⟨c,hc,fun k => ?_⟩
  filter_upwards [hl k,eventually_gt_atTop 1] with X h hx
  exact fun he _ _ hB => bounds hx hc (h he) hB

#print axioms joint_volume
#print axioms Compatible.separate
end
end Rough239.Scale
