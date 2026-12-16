import Intervals239
import Mathlib.NumberTheory.Chebyshev

/- SPDX-License-Identifier: Apache-2.0
   A countably infinite family with disjoint marks across different even targets.
   Each request is allowed a separate window, quota and forbidden set. -/
namespace Rough239.Stream
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {a b : ℝ} {k : ℕ}

def cost (m : ℕ → ℕ) (i : ℕ) := (∑ j ∈ range i, m j) * 9

def Block (a : ℝ) (X L H m : ℕ) (B : Finset ℕ) (T : Finset Row) : Prop :=
  T.card = m ∧ Selection a X B T ∧ ∀ t ∈ T, L < t.1 ∧ t.1 ≤ H

def Separated (X : ℕ → ℕ) (T : ℕ → Finset Row) : Prop :=
  ∀ i j, i < j → ∀ r ∈ T i, ∀ s ∈ T j, Disjoint (mark (X i) r) (mark (X j) s)

lemma thin {X L H m : ℕ} {B : Finset ℕ} {T : Finset Row}
    (hc : m ≤ T.card) (hs : Selection a X B T) (hw : ∀ t ∈ T, L < t.1 ∧ t.1 ≤ H) :
    ∃ S : Finset Row, Block a X L H m B S := by
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq hc
  exact ⟨S,hcard,⟨fun r hr => hs.1 _ (hS hr),
    fun r hr s ht => hs.2 r (hS hr) s (hS ht)⟩,fun r hr => hw r (hS hr)⟩

lemma block_marks {X L H m : ℕ} {B : Finset ℕ} {T : Finset Row}
    (hc : Block a X L H m B T) : (T.biUnion (mark X)).card ≤ m * 9 := by
  refine card_biUnion_le.trans ((sum_le_sum
    (fun r hr => mark_size (r:=r) (hc.2.1.1 r hr).1)).trans ?_)
  rw [sum_const,smul_eq_mul,hc.1]

/-- Build a growing memory of marks, with an explicit bound on its size. -/
theorem accumulate (X L H m : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (h : ∀ i (A : Finset ℕ), A.card ≤ cost m i →
      ∃ T : Finset Row, Block a (X i) (L i) (H i) (m i) (B i ∪ A) T) :
    ∃ T : ℕ → Finset Row, (∀ i, Block a (X i) (L i) (H i) (m i) (B i) (T i)) ∧
      Separated X T := by
  let Mem (i : ℕ) := {A : Finset ℕ // A.card ≤ cost m i}
  have get (i) (A : Mem i) := h i A.val A.property
  choose pick hp using get
  let advance : ∀ i, Mem i → Mem (i+1) := fun i A =>
    ⟨A.val ∪ (pick i A).biUnion (mark (X i)),by
      refine (card_union_le _ _).trans ((Nat.add_le_add A.property (block_marks (hp i A))).trans ?_)
      rw [cost,cost,sum_range_succ,add_mul]⟩
  let memory : (i : ℕ) → Mem i := Nat.rec (motive:=Mem) ⟨∅,by simp⟩ advance
  let T (i) := pick i (memory i)
  have hstep (i) : (memory (i+1)).val =
      (memory i).val ∪ (T i).biUnion (mark (X i)) := rfl
  have hmono : Monotone fun i => (memory i).val := by
    refine monotone_nat_of_le_succ fun i => ?_
    rw [hstep]
    exact subset_union_left
  refine ⟨T,?_,?_⟩
  · intro i
    obtain ⟨hc,⟨hr,hd⟩,hw⟩ := hp i (memory i)
    exact ⟨hc,⟨fun r hm => ⟨(hr r hm).1,(hr r hm).2.mono_right subset_union_left⟩,hd⟩,hw⟩
  · intro i j hij r hr s hs
    have hsub : mark (X i) r ⊆ (memory (i+1)).val := by
      rw [hstep]
      exact fun _ hq => mem_union_right _ (mem_biUnion.mpr ⟨r,hr,hq⟩)
    have incl : mark (X i) r ⊆ B j ∪ (memory j).val :=
      hsub.trans ((show (memory (i+1)).val ⊆ (memory j).val from hmono hij).trans subset_union_right)
    exact (((hp j (memory j)).2.1.1 s hs).2.mono_right incl).symm

/-- No monotonicity of the targets is needed. Only the cumulative budget matters. -/
theorem across_targets (k : ℕ) (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) :
    ∃ N : ℕ, ∀ X L H m : ℕ → ℕ, ∀ B : ℕ → Finset ℕ,
      (∀ i, N ≤ X i ∧ Even (X i) ∧ Wide k (X i) (L i) (H i) ∧
        (m i:ℝ) ≤ (X i:ℝ)^b ∧ ((B i).card:ℝ) + cost m i ≤ (X i:ℝ)^b) →
      ∃ T : ℕ → Finset Row, (∀ i, Block a (X i) (L i) (H i) (m i) (B i) (T i)) ∧
        Separated X T := by
  obtain ⟨N,hN⟩ := all_selections k ha ha' hb
  refine ⟨N,?_⟩
  intro X L H m B h
  apply accumulate
  intro i A hA
  obtain ⟨hx,he,hw,hm,hb'⟩ := h i
  have hu : (↑((B i ∪ A).card):ℝ) ≤ (X i:ℝ)^b := by
    refine le_trans ?_ hb'
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add le_rfl hA)
  obtain ⟨T,hc,hs,ht⟩ := hN (X i) hx he _ _ hw (B i ∪ A) hu
  exact thin (Nat.cast_le.mp (hm.trans hc)) hs ht

lemma cross_coprime {X L H m : ℕ → ℕ} {B : ℕ → Finset ℕ} {T : ℕ → Finset Row}
    (h : ∀ i, Block a (X i) (L i) (H i) (m i) (B i) (T i)) (hs : Separated X T)
    (i j : ℕ) (hij : i < j) (r : Row) (hr : r ∈ T i) (s : Row) (ht : s ∈ T j) :
    Nat.Coprime (value (X i) r) (value (X j) s) := by
  obtain ⟨hf,ha'⟩ := structure_of_row (r:=r) ((h i).2.1.1 r hr).1
  obtain ⟨hg,hb'⟩ := structure_of_row (r:=s) ((h j).2.1.1 s ht).1
  exact (Nat.disjoint_primeFactors hf.ne_zero hg.ne_zero).mp
    ((hs i j hij r hr s ht).mono ha' hb')

/-- A concrete infinite sequence. Every large even shift works simultaneously
    for all even targets Y + 2(18i+2)^27. Each target receives two alternatives. -/
theorem two_per_target :
    ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y → Even Y →
      let X := fun i : ℕ => Y + 2 * (18*i+2)^27
      ∃ T : ℕ → Finset Row,
        (∀ i, Block 0.999 (X i) 0 (X i) 2 ∅ (T i)) ∧ Separated X T := by
  obtain ⟨N,hN⟩ := across_targets 0 (by norm_num : (3/4:ℝ) ≤ 0.999)
    (by norm_num) (by norm_num : (1/27:ℝ) < 9/239)
  refine ⟨N,?_⟩
  intro Y hY he X
  apply hN X (fun _ => 0) X (fun _ => 2) (fun _ => ∅)
  intro i
  have hx : (18*i+2)^27 ≤ X i := by unfold X; omega
  have hx' : 0 < X i := lt_of_lt_of_le (by positivity) hx
  have hpow : (↑(18*i+2):ℝ) ≤ (X i:ℝ)^(1/27:ℝ) := by
    apply le_of_pow_le_pow_left₀ (show 27 ≠ (0:ℕ) by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),show (1/27:ℝ)*(27:ℕ)=1 by norm_num,Real.rpow_one]
    exact_mod_cast hx
  refine ⟨hY.trans (Nat.le_add_right _ _),he.add (even_two.mul_right _),
    ⟨Nat.zero_le _,le_rfl,by simp⟩,?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr (by omega)) hpow
  · simp only [cost,sum_const,card_range,smul_eq_mul,card_empty,Nat.cast_zero,zero_add]
    exact le_trans (Nat.cast_le.mpr (by omega)) hpow

/-- The prime coordinate is a finite resource even across different targets. -/
theorem capacity {n M : ℕ} (X : Fin n → ℕ) (r : Fin n → Row)
    (hm : ∀ i, X i ≤ M)
    (hd : ∀ i, Data a (X i) (r i).1 (r i).2.1 (r i).2.2)
    (hs : ∀ i j, i ≠ j → Disjoint (mark (X i) (r i)) (mark (X j) (r j))) :
    n^2 ≤ M := by
  let f := fun i => (r i).2.1
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    exact disjoint_left.mp (hs i j hn) (by simp [f,mark,tags] : f i ∈ mark (X i) (r i))
      (by rw [he]; simp [f,mark,tags])
  have hu : univ.image f ⊆ Icc 1 (Nat.sqrt M) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨_,hl,he,hp,_⟩ := hd i
    have ht := hm i
    exact mem_Icc.mpr ⟨hl.pos,Nat.le_sqrt.mpr (by unfold f; nlinarith)⟩
  have hh := card_le_card hu
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin,Nat.card_Icc] at hh
  have hn : n ≤ Nat.sqrt M := by omega
  simpa only [pow_two] using Nat.le_sqrt.mp hn

/-- One cannot ask for globally disjoint marks at every even number in a tail. -/
theorem dense_obstruction (Y : ℕ) :
    ¬ ∃ r : ℕ → Row,
      (∀ i, Data a (Y+2*i) (r i).1 (r i).2.1 (r i).2.2) ∧
      ∀ i j, i ≠ j → Disjoint (mark (Y+2*i) (r i)) (mark (Y+2*j) (r j)) := by
  rintro ⟨r,hd,hs⟩
  have h := capacity (n:=Y+4) (M:=Y+2*(Y+4)) (a:=a) (fun i => Y+2*i.val)
    (fun i => r i.val) (fun i => by omega) (fun i => hd i.val)
    (fun i j hij => hs i.val j.val (fun he => hij (Fin.ext he)))
  nlinarith

/-- There must be room for n distinct primes among the first coordinates. -/
lemma prime_capacity {n D : ℕ} (X : Fin n → ℕ) (r : Fin n → Row)
    (hm : ∀ i, (r i).2.1 ≤ D)
    (hd : ∀ i, Data a (X i) (r i).1 (r i).2.1 (r i).2.2)
    (hs : ∀ i j, i ≠ j → Disjoint (mark (X i) (r i)) (mark (X j) (r j))) :
    n ≤ Nat.primeCounting D ∧ n ≤ D := by
  let f := fun i => (r i).2.1
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    exact disjoint_left.mp (hs i j hn) (by simp [f,mark,tags] : f i ∈ mark (X i) (r i))
      (by rw [he]; simp [f,mark,tags])
  have hu : univ.image f ⊆ Nat.primesLE D := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact Nat.mem_primesLE.mpr ⟨hm i,(hd i).2.1⟩
  have hsub : Nat.primesLE D ⊆ Icc 1 D :=
    fun _ ht => mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE ht).pos,Nat.le_of_mem_primesLE ht⟩
  have h1 := card_le_card hu
  have h2 := card_le_card (hu.trans hsub)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin,Nat.primesLE_card_eq_primeCounting] at h1
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin,Nat.card_Icc] at h2
  exact ⟨h1,by omega⟩

/-- At least one of the first n targets exceeds a constant times n² log² n. -/
theorem growth (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℕ) (r : Fin n → Row),
      (∀ i, Data a (X i) (r i).1 (r i).2.1 (r i).2.2) →
      (∀ i j, i ≠ j → Disjoint (mark (X i) (r i)) (mark (X j) (r j))) →
      ∃ i, ((n:ℝ)*Real.log n)^2 < (Real.log 4 + ε)^2 * (X i:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le he))
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop N] with n hn hn'
  intro X r hd hs
  let f := fun i => (r i).2.1
  obtain ⟨j,_,hj⟩ := exists_max_image univ f ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨hp,hnj⟩ := prime_capacity X r (D:=f j) (fun i => hj i (mem_univ _)) hd hs
  have hpi := hN (f j) (hn'.trans hnj)
  change (Nat.primeCounting ⌊(f j:ℝ)⌋₊:ℝ) ≤ _ at hpi
  rw [Nat.floor_natCast] at hpi
  have hn1 := (Nat.one_lt_cast.mpr hn : 1 < (n:ℝ))
  have hf1 := hn1.trans_le (Nat.cast_le.mpr hnj)
  have hb : (n:ℝ)*Real.log n ≤ (Real.log 4 + ε) * (f j:ℝ) := by
    refine (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr hnj)) (Nat.cast_nonneg n)).trans ?_
    exact (le_div_iff₀ (Real.log_pos hf1)).mp ((Nat.cast_le.mpr hp).trans hpi)
  have hf : (f j:ℝ)^2 < X j := by
    obtain ⟨_,_,h1,h2,_⟩ := hd j
    exact_mod_cast (show (f j)^2 < X j by unfold f; omega)
  have hlog := Real.log_pos hn1
  have h4 := Real.log_pos (show (1:ℝ) < 4 by norm_num)
  refine ⟨j,(pow_le_pow_left₀ (by positivity) hb 2).trans_lt ?_⟩
  rw [mul_pow]
  exact mul_lt_mul_of_pos_left hf (by positivity)

#print axioms growth
#print axioms capacity
#print axioms dense_obstruction
#print axioms across_targets
#print axioms cross_coprime
#print axioms two_per_target
end
end Rough239.Stream
