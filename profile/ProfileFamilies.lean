import ProfileWin


/- SPDX-License-Identifier: Apache-2.0
   Avoidance and packing for the winners in ProfileWin.lean.
   All auxiliary bounds are uniform in the forbidden set B, which can depend on X. -/

namespace Profile40
open Conjectures.Goldbach Conjectures.Goldbach.Ogp12SieveEven_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter Topology Ogp12ErdosTotal_aux
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- Uniform polynomial bounds for sets of discarded indices. -/
def Bound (b : ℝ) (F : ℕ → Finset ℕ → Finset ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ B : Finset ℕ,
    (B.card:ℝ) ≤ 10 * (X:ℝ)^b → ((F X B).card:ℝ) ≤ C * (X:ℝ)^a

variable {b a d : ℝ} {F G : ℕ → Finset ℕ → Finset ℕ}

lemma Bound.relax (h : Bound b F a) (had : a ≤ d) : Bound b F d := by
  obtain ⟨C,hc,he⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with X hX hx
  exact fun B hB => (hX B hB).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx) had) hc.le)

lemma Bound.union (h : Bound b F a) (k : Bound b G a) :
    Bound b (fun X B => F X B ∪ G X B) a := by
  obtain ⟨C,hc,hf⟩ := h
  obtain ⟨D,hd,hg⟩ := k
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hf,hg] with X hX kX
  intro B hB
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hX B hB) (kX B hB))
  exact_mod_cast card_union_le (F X B) (G X B)

lemma Bound.image (h : Bound b F a) (f : ℕ → ℕ → ℕ) :
    Bound b (fun X B => (F X B).image (f X)) a := by
  obtain ⟨C,hc,he⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [he] with X hX
  exact fun B hB => (Nat.cast_le.mpr card_image_le).trans (hX B hB)

lemma Bound.pairs (h : Bound b F a) (k : Bound b G d) (f : ℕ → ℕ × ℕ → ℕ) :
    Bound b (fun X B => ((F X B) ×ˢ (G X B)).image (f X)) (a+d) := by
  obtain ⟨C,hc,hf⟩ := h
  obtain ⟨D,hd,hg⟩ := k
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hf,hg,eventually_gt_atTop 0] with X hX kX hx
  intro B hB
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product,Nat.cast_mul,Real.rpow_add (by positivity),mul_mul_mul_comm]
  exact mul_le_mul (hX B hB) (kX B hB) (by positivity) (by positivity)

def box (X : ℕ) (t : ℝ) := range (⌊(X:ℝ)^t⌋₊+1)

lemma box_mem {X n : ℕ} {t : ℝ} (h : (n:ℝ) ≤ (X:ℝ)^t) : n ∈ box X t :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h))

lemma box_bound (ha : 0 ≤ a) : Bound b (fun X _ => box X a) a := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hx
  intro B _
  rw [box,card_range,Nat.cast_add,Nat.cast_one]
  linarith only [Real.one_le_rpow (Nat.one_le_cast.mpr hx : (1:ℝ) ≤ X) ha,
    Nat.floor_le (show 0 ≤ (X:ℝ)^a by positivity)]

lemma B_bound : Bound b (fun _ B => B) b := ⟨10,by norm_num,Eventually.of_forall fun _ _ h => h⟩

lemma div_lim : ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, n ≤ X →
    (n.divisors.card:ℝ) ≤ C * (X:ℝ)^(1/100:ℝ) := by
  obtain ⟨C,hc,h⟩ := divisor_count_le_rpow (by norm_num : (0:ℝ) < 1/100)
  refine ⟨C,hc,?_⟩
  intro X n hn
  by_cases hz : n = 0
  · simp only [hz,Nat.divisors_zero,card_empty,Nat.cast_zero]
    positivity
  exact (h n (Nat.pos_of_ne_zero hz)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hn) (by norm_num)) hc.le)

lemma div_bound : Bound b (fun X _ => X.divisors) (1/100) := by
  obtain ⟨C,hc,h⟩ := div_lim
  exact ⟨C,hc,Eventually.of_forall fun X _ _ => h X X le_rfl⟩

def form (z : ℕ × ℕ) := z.1^2 + z.2^2

/-- A repeated prime coordinate dividing the remainder satisfies ℓ ∣ X − m². -/
def repeats (X : ℕ) : Finset ℕ :=
  (box X (1/2)).biUnion fun m => (X-m^2).divisors.image fun l => l^2 + m^2

lemma repeat_bound : Bound b (fun X _ => repeats X) (1/2+1/100) := by
  obtain ⟨C,hc,h⟩ := div_lim
  obtain ⟨D,hd,he⟩ := box_bound (b:=b) (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨D*C,by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with X hX hx
  intro B hB
  have hm (m : ℕ) (_ : m ∈ box X (1/2)) :
      ((((X-m^2).divisors.image fun l => l^2 + m^2).card):ℝ) ≤ C * (X:ℝ)^(1/100:ℝ) :=
    (Nat.cast_le.mpr card_image_le).trans (h X _ (Nat.sub_le _ _))
  unfold repeats
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hm).trans ?_
  rw [sum_const,nsmul_eq_mul,Real.rpow_add (by positivity),mul_mul_mul_comm D C]
  exact mul_le_mul_of_nonneg_right (hX B hB) (by positivity)

/-- Discard short summands, short coordinates, and collisions with B or X. -/
def discarded (a : ℝ) (X : ℕ) (B : Finset ℕ) :=
  let I := box X a
  let U := B ∪ X.divisors ∪ box X (a-1/2)
  I ∪ I.image (fun j => X-j) ∪ B ∪ X.divisors ∪
    (U ×ˢ box X (1/2)).image form ∪ repeats X ∪
    (B ×ˢ box X (39/40)).image (fun z => X-z.1*z.2)

lemma discarded_bound (ha : 3/4 ≤ a) (hb : b < 1/40) :
    Bound b (discarded a) (max a (b+39/40)) := by
  have hx := le_max_left a (b+39/40)
  have hI := box_bound (b:=b) (by linarith : 0 ≤ a)
  have hU := ((B_bound (b:=b) |>.relax (by linarith : b ≤ a-1/2)).union
    (div_bound.relax (by linarith))).union (box_bound (by linarith))
  have hP := hU.pairs (box_bound (by norm_num : (0:ℝ) ≤ 1/2)) (fun _ => form)
  have hR := B_bound.pairs (box_bound (by norm_num : (0:ℝ) ≤ 39/40))
    (fun X z => X-z.1*z.2) (b:=b)
  exact ((((((hI.relax hx).union ((hI.image (fun X j => X-j)).relax hx)).union
    (B_bound.relax (by linarith))).union (div_bound.relax (by linarith))).union
    (hP.relax (by linarith))).union (repeat_bound.relax (by linarith))).union
    (hR.relax (le_max_right _ _))

def pool (a : ℝ) (X : ℕ) (B : Finset ℕ) := (seA X).filter (keep X) \ discarded a X B

lemma coord_bound {X n : ℕ} (h : n^2 ≤ X) : n ∈ box X (1/2) := by
  apply box_mem
  rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast h

def Data (a : ℝ) (X p l m : ℕ) : Prop :=
  p.Prime ∧ l.Prime ∧ p = l^2 + m^2 ∧ p < X ∧
  (X:ℝ)^a < p ∧ (X:ℝ)^a < (↑(X-p):ℝ) ∧
  (X:ℝ)^(a-1/2) < l ∧ (X:ℝ)^(a-1/2) < m ∧
  p.Coprime (X-p) ∧ l.Coprime X ∧ l.Coprime (X-p) ∧
  Squarefree (X-p) ∧ (X-p).primeFactorsList.length ≤ 6 ∧
  Profile X (X-p) ∧ ∀ q : ℕ, q.Prime → q ∣ X-p → X ≤ q^40

def tags (X p l m : ℕ) := insert m (insert l (insert p (X-p).primeFactors))

lemma pool_data {X p : ℕ} {B : Finset ℕ} (hx : 1 < X) (hp : p ∈ pool a X B) :
    ∃ l m : ℕ, Data a X p l m ∧ Disjoint (tags X p l m) B := by
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hp
  obtain ⟨hr,hs,hc,hprof,hq⟩ := mem_filter.mp hw
  obtain ⟨_,hpp,⟨l,m,hl,heq⟩,hlt⟩ := seA_mem.mp hr
  have hX : X ≠ 0 := by omega
  have h1 := coord_bound (show l^2 ≤ X by omega)
  have h2 := coord_bound (show m^2 ≤ X by omega)
  simp only [discarded,mem_union,not_or] at hn
  obtain ⟨⟨⟨⟨⟨⟨hu,hv⟩,hB⟩,hd⟩,hcoords⟩,hrpt⟩,hrem⟩ := hn
  let U := B ∪ X.divisors ∪ box X (a-1/2)
  have hl' : l ∉ U := fun h => hcoords (mem_image.mpr
    ⟨(l,m),mem_product.mpr ⟨h,h2⟩,heq.symm⟩)
  have hm' : m ∉ U := fun h => hcoords (mem_image.mpr
    ⟨(m,l),mem_product.mpr ⟨h,h1⟩,show m^2 + l^2 = p by omega⟩)
  simp only [U,mem_union,not_or] at hl' hm'
  refine ⟨l,m,⟨hpp,hl,heq,hlt,?_,?_,?_,?_,?_,?_,?_,hs,hc,hprof,?_⟩,?_⟩
  · exact lt_of_not_ge fun h => hu (box_mem h)
  · exact lt_of_not_ge fun h => hv (mem_image.mpr ⟨X-p,box_mem h,by omega⟩)
  · exact lt_of_not_ge fun h => hl'.2 (box_mem h)
  · exact lt_of_not_ge fun h => hm'.2 (box_mem h)
  · apply hpp.coprime_iff_not_dvd.mpr
    intro h
    apply hd
    exact Nat.mem_divisors.mpr ⟨by simpa [Nat.sub_add_cancel hlt.le] using dvd_add h (dvd_refl p),hX⟩
  · exact hl.coprime_iff_not_dvd.mpr fun h => hl'.1.2 (Nat.mem_divisors.mpr ⟨h,hX⟩)
  · apply hl.coprime_iff_not_dvd.mpr
    intro h
    have hd' : l ∣ X-m^2 := by
      rw [show X-m^2 = (X-p) + l^2 by omega]
      exact dvd_add h (dvd_pow_self l (by norm_num : 2 ≠ 0))
    exact hrpt (mem_biUnion.mpr ⟨m,h2,mem_image.mpr
      ⟨l,Nat.mem_divisors.mpr ⟨hd',by omega⟩,heq.symm⟩⟩)
  · exact fun q hprime hd' => hq q (Nat.mem_primeFactors.mpr ⟨hprime,hd',by unfold seN; omega⟩)
  · refine disjoint_left.mpr fun q hq' hqb => ?_
    simp only [tags,mem_insert] at hq'
    rcases hq' with rfl|rfl|rfl|hh
    · exact hm'.1.1 hqb
    · exact hl'.1.1 hqb
    · exact hB hqb
    obtain ⟨j,hj⟩ := Nat.dvd_of_mem_primeFactors hh
    have hqlo : (X:ℝ)^(1/40:ℝ) ≤ q := by
      apply le_of_pow_le_pow_left₀ (show 40 ≠ (0:ℕ) by decide) (by positivity)
      rw [← Real.rpow_mul_natCast (by positivity),
        show (1/40:ℝ) * (40:ℕ) = 1 by norm_num,Real.rpow_one]
      exact_mod_cast hq q hh
    have hj' : (j:ℝ) ≤ (X:ℝ)^(39/40:ℝ) := by
      apply le_of_mul_le_mul_left _ (show 0 < (X:ℝ)^(1/40:ℝ) by positivity)
      rw [← Real.rpow_add (by positivity),show (1/40:ℝ)+39/40=1 by norm_num,Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right hqlo (Nat.cast_nonneg j)).trans
        (by exact_mod_cast (show q*j ≤ X by omega))
    exact hrem (mem_image.mpr ⟨(q,j),mem_product.mpr ⟨hqb,box_mem hj'⟩,show X-q*j=p by omega⟩)

abbrev Row := ℕ × ℕ × ℕ

def mark (X : ℕ) (r : Row) := tags X r.1 r.2.1 r.2.2
def value (X : ℕ) (r : Row) := r.2.1 * (r.1 * (X-r.1))

lemma mark_size {X : ℕ} {r : Row} (h : Data a X r.1 r.2.1 r.2.2) :
    (mark X r).card ≤ 9 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := h
  have hq : (X-r.1).primeFactors.card ≤ 6 := (List.toFinset_card_le _).trans hc
  unfold mark tags
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (card_insert_le _ _).trans (by omega)

lemma mark_mem (X : ℕ) (r : Row) : r.1 ∈ mark X r := by simp [mark,tags]

def Selection (a : ℝ) (X : ℕ) (B : Finset ℕ) (T : Finset Row) : Prop :=
  (∀ r ∈ T, Data a X r.1 r.2.1 r.2.2 ∧ Disjoint (mark X r) B) ∧
  ∀ r ∈ T, ∀ s ∈ T, r ≠ s → Disjoint (mark X r) (mark X s)

lemma structure_of_row {X : ℕ} {r : Row} (h : Data a X r.1 r.2.1 r.2.2) :
    Squarefree (value X r) ∧ (value X r).primeFactors ⊆ mark X r := by
  rcases r with ⟨p,l,m⟩
  change Data a X p l m at h
  obtain ⟨hp,hl,he,ht,_,_,_,_,hpr,_,hlr,hs,_,_⟩ := h
  have hlp : l.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    exact fun hd => by
      have hl2 := hl.two_le
      have := Nat.le_of_dvd hl.pos hd
      nlinarith
  have hr := (Nat.sub_pos_of_lt ht).ne'
  change Squarefree (l * (p * (X-p))) ∧ (l * (p * (X-p))).primeFactors ⊆ tags X p l m
  constructor
  · exact Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨hlp,hlr⟩,
      hl.squarefree,Nat.squarefree_mul_iff.mpr ⟨hpr,hp.squarefree,hs⟩⟩
  · rw [Nat.primeFactors_mul hl.ne_zero (mul_ne_zero hp.ne_zero hr),
      Nat.primeFactors_mul hp.ne_zero hr,hl.primeFactors,hp.primeFactors,
      singleton_union,singleton_union]
    exact subset_insert _ _

end
end Profile40
