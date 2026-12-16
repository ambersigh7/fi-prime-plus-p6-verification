import Families239
import WindowSieve239

/- SPDX-License-Identifier: Apache-2.0
   Combining the window sieve with avoidance. The endpoint selectors
   are arbitrary. A diagonal argument gives one threshold for all
   windows, including those with left endpoint zero. -/
namespace Rough239
open Conjectures.Goldbach
open Ogp12SieveEven_aux Ogp12SieveShift_aux Ogp12ErdosTotal_aux
open GaussianChen Filter Topology Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {a b : ℝ} {k : ℕ}

namespace Window
variable (W : Window k)

def eligible (a : ℝ) (X : ℕ) (B : Finset ℕ) := W.wins X \ discarded a X B

lemma available {X p : ℕ} {B : Finset ℕ} (h : p ∈ W.eligible a X B) :
    p ∈ pool a X B ∧ W.lo X < p ∧ p ≤ W.hi X := by
  obtain ⟨hwin,hn⟩ := mem_sdiff.mp h
  obtain ⟨hr,hk⟩ := mem_filter.mp hwin
  obtain ⟨ha,hfree⟩ := mem_filter.mp hr
  obtain ⟨hp,hpos⟩ := mem_filter.mp ha
  exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hfree⟩,hk⟩,hn⟩,hpos⟩

lemma supply (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ A : Finset ℕ,
      (A.card:ℝ) ≤ 10 * (X:ℝ)^b → (W.eligible a X A).Nonempty := by
  obtain ⟨C,hc,hC⟩ := discarded_bound ha hb
  filter_upwards [hC,W.plenty (max_lt ha' (by linarith : b+230/239 < 1)) (C+1),
    eventually_gt_atTop 0] with X hX hp hx
  intro he A hA
  by_contra hn
  have hs : W.wins X ⊆ discarded a X A := fun p h => by
    by_contra ht
    exact hn ⟨p,mem_sdiff.mpr ⟨h,ht⟩⟩
  have hh := (Nat.cast_le.mpr (card_le_card hs)).trans (hX A hA)
  linarith only [hh,hp he,show 0 < (X:ℝ)^(max a (b+230/239)) by positivity]


lemma grow_in {X : ℕ} {B : Finset ℕ} (hx : 1 < X) (hB : (B.card:ℝ) ≤ (X:ℝ)^b)
    (supply : ∀ A : Finset ℕ, (A.card:ℝ) ≤ 10 * (X:ℝ)^b → (W.eligible a X A).Nonempty)
    (n : ℕ) (hn : n ≤ ⌈(X:ℝ)^b⌉₊) :
    ∃ T : Finset Row, T.card = n ∧ Selection a X B T ∧
      ∀ t ∈ T, W.lo X < t.1 ∧ t.1 ≤ W.hi X := by
  induction n with
  | zero => exact ⟨∅,rfl,by simp [Selection]⟩
  | succ n ih =>
    obtain ⟨T,ht,⟨hdata,hd⟩,hpos⟩ := ih (by omega)
    let U := T.biUnion (mark X)
    have hu : U.card ≤ n*9 := by
      refine card_biUnion_le.trans ((sum_le_sum (fun r hr => mark_size (hdata r hr).1)).trans ?_)
      rw [sum_const,smul_eq_mul,ht]
    have hsmall : (↑((B ∪ U).card):ℝ) ≤ 10 * (X:ℝ)^b := by
      have h1 : (↑((B ∪ U).card):ℝ) ≤ (B.card:ℝ) + (n:ℝ)*9 := by
        exact_mod_cast (card_union_le B U).trans (Nat.add_le_add le_rfl hu)
      have h2 : (n:ℝ) < (X:ℝ)^b := Nat.lt_ceil.mp hn
      linarith
    obtain ⟨p,hp⟩ := supply (B ∪ U) hsmall
    obtain ⟨l,m,hrow,havoid⟩ := pool_data hx (W.available hp).1
    let r : Row := (p,l,m)
    have hsep (s) (hs : s ∈ T) : Disjoint (mark X r) (mark X s) :=
      disjoint_left.mpr fun q hq hq' => disjoint_left.mp havoid hq
        (mem_union_right _ (mem_biUnion.mpr ⟨s,hs,hq'⟩))
    have hnew : r ∉ T := fun h => disjoint_left.mp (hsep r h) (mark_mem X r) (mark_mem X r)
    refine ⟨insert r T,by rw [card_insert_of_notMem hnew,ht],⟨?_,?_⟩,?_⟩
    · intro s hs
      rcases mem_insert.mp hs with h|h
      · subst s
        exact ⟨hrow,disjoint_left.mpr fun _ hq hb => disjoint_left.mp havoid hq (mem_union_left _ hb)⟩
      exact hdata s h
    · intro u hu v hv hne
      rcases mem_insert.mp hu with hu|hu
      · subst u
        exact hsep v ((mem_insert.mp hv).resolve_left (Ne.symm hne))
      rcases mem_insert.mp hv with hv|hv
      · subst v
        exact (hsep u hu).symm
      exact hd u hu v hv hne

    · intro u hu
      rcases mem_insert.mp hu with h|h
      · subst u
        exact (W.available hp).2
      exact hpos u h

end Window

def Wide (k X L H : ℕ) : Prop :=
  L ≤ H ∧ H ≤ X ∧ (X:ℝ) ≤ ((H:ℝ)-L) * Real.log X ^ k

/-- Widen the quantifiers, not the assumed minimum length. At most
    ceil(sqrt X) positions are removed at the left. -/
lemma trim (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ L H, Wide k X L H →
      let M := max L ⌈Real.sqrt X⌉₊
      M ≤ H ∧ (X:ℝ) ≤ ((H:ℝ)-M) * Real.log X ^ (k+1) := by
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
  have ht : (X:ℝ) ≤ 2 * (((H:ℝ)-M) * Real.log X ^ k) := by
    linarith only [hs',hw.2.2,mul_le_mul_of_nonneg_right hm (pow_nonneg hl'.le k)]
  have hn : 0 ≤ ((H:ℝ)-M) * Real.log X ^ k := by linarith [Nat.cast_nonneg (α:=ℝ) X]
  constructor
  · have h' := nonneg_of_mul_nonneg_left hn (pow_pos hl' k)
    exact Nat.cast_le.mp (sub_nonneg.mp h')
  · rw [pow_succ,← mul_assoc]
    exact ht.trans (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hl hn)

lemma uniform (k : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (mono : ∀ X L M H, L ≤ M → P X M H → P X L H)
    (h : ∀ W : Window (k+1), ∀ᶠ X : ℕ in atTop, P X (W.lo X) (W.hi X)) :
    ∀ᶠ X : ℕ in atTop, ∀ L H, Wide k X L H → P X L H := by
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
  filter_upwards [h W,ht] with X hX htX
  change P X (min (M X) (H X)) (H X) at hX
  rw [min_eq_left htX.1] at hX
  exact (hp X).2.2 (mono _ _ _ _ (le_max_left _ _) hX)

theorem all_selections (k : ℕ) (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X → ∀ L H, Wide k X L H →
      ∀ B : Finset ℕ, (B.card:ℝ) ≤ (X:ℝ)^b →
      ∃ T : Finset Row, (X:ℝ)^b ≤ T.card ∧ Selection a X B T ∧
        ∀ t ∈ T, L < t.1 ∧ t.1 ≤ H := by
  let P (X L H : ℕ) := Even X → ∀ B : Finset ℕ, (B.card:ℝ) ≤ (X:ℝ)^b →
      ∃ T : Finset Row, (X:ℝ)^b ≤ T.card ∧ Selection a X B T ∧
        ∀ t ∈ T, L < t.1 ∧ t.1 ≤ H
  have hm : ∀ X L M H, L ≤ M → P X M H → P X L H := by
    intro X L M H h h' he B hB
    obtain ⟨T,ht,hs,hw⟩ := h' he B hB
    exact ⟨T,ht,hs,fun t hT => ⟨h.trans_lt (hw t hT).1,(hw t hT).2⟩⟩
  have hw (W : Window (k+1)) : ∀ᶠ X : ℕ in atTop, P X (W.lo X) (W.hi X) := by
    filter_upwards [W.supply ha ha' hb,eventually_gt_atTop 1] with X h hx
    intro he B hB
    obtain ⟨T,ht,hs,hu⟩ := W.grow_in hx hB (h he) _ le_rfl
    exact ⟨T,by rw [ht]; exact Nat.le_ceil _,hs,hu⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform k P hm hw)
  exact ⟨N,fun X hx he L H hw => hN X hx L H hw he⟩


/-- In any prescribed admissible interval every large even number admits many mutually coprime representations,
    uniformly after excluding an arbitrary set of at most X^b integers.
    A triple stores p, ℓ and m. Its remainder r is X − p. -/
theorem in_intervals (k : ℕ) {a b : ℝ} (ha : 3/4 ≤ a) (ha' : a < 1) (hb : b < 9/239) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X → ∀ L H : ℕ, L ≤ H → H ≤ X →
      (X:ℝ) ≤ ((H:ℝ)-L) * Real.log X ^ k → ∀ B : Finset ℕ, (B.card:ℝ) ≤ (X:ℝ)^b →
      ∃ T : Finset (ℕ × ℕ × ℕ), (X:ℝ)^b ≤ T.card ∧
        (∀ t ∈ T, let p := t.1; let l := t.2.1; let m := t.2.2; let r := X-p
          p.Prime ∧ l.Prime ∧ p = l^2 + m^2 ∧ X = p+r ∧ L < p ∧ p ≤ H ∧ 1 < r ∧
          (X:ℝ)^a < p ∧ (X:ℝ)^a < r ∧ (X:ℝ)^(a-1/2) < l ∧ (X:ℝ)^(a-1/2) < m ∧
          Squarefree (l*(p*r)) ∧ l.Coprime X ∧ p.Coprime r ∧
          Squarefree r ∧ r.primeFactorsList.length ≤ 6 ∧
          (∀ q : ℕ, q.Prime → q ∣ r → X^9 ≤ q^239) ∧
          p ∉ B ∧ l ∉ B ∧ m ∉ B ∧ Disjoint r.primeFactors B) ∧
        ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
          t.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 ∧ t.2.2 ≠ u.2.2 ∧
          Nat.Coprime (t.2.1 * (t.1 * (X-t.1))) (u.2.1 * (u.1 * (X-u.1))) := by
  obtain ⟨N,h⟩ := all_selections k ha ha' hb
  refine ⟨max N 2,?_⟩
  intro X hx he L H hlH hh hw B hB
  obtain ⟨T,hsize,⟨hdata,hsep⟩,hpos⟩ := h X (le_trans (le_max_left _ _) hx) he L H ⟨hlH,hh,hw⟩ B hB
  refine ⟨T,hsize,?_,?_⟩
  · rintro ⟨p,l,m⟩ ht
    obtain ⟨hd,hdj⟩ := hdata (p,l,m) ht
    have hsf := (structure_of_row hd).1
    change Data a X p l m at hd
    change Disjoint (tags X p l m) B at hdj
    obtain ⟨hp,hl,hpm,hlt,hpl,hr,hll,hml,hpr,hlx,_,hs,hc,hq⟩ := hd
    have hr' : 1 < X-p := Nat.one_lt_cast.mp
      ((Real.one_le_rpow (Nat.one_le_cast.mpr (show 1 ≤ X by omega)) (by linarith)).trans_lt hr)
    exact ⟨hp,hl,hpm,(Nat.add_sub_of_le hlt.le).symm,(hpos _ ht).1,(hpos _ ht).2,hr',hpl,hr,hll,hml,hsf,hlx,hpr,hs,hc,hq,
      fun h => disjoint_left.mp hdj (by simp [tags] : p ∈ tags X p l m) h,
      fun h => disjoint_left.mp hdj (by simp [tags] : l ∈ tags X p l m) h,
      fun h => disjoint_left.mp hdj (by simp [tags] : m ∈ tags X p l m) h,
      disjoint_left.mpr fun q hq' hb' => disjoint_left.mp hdj (by simp [tags,hq']) hb'⟩
  · intro t ht u hu htu
    have hd := hsep t ht u hu htu
    obtain ⟨hst,hst'⟩ := structure_of_row (hdata t ht).1
    obtain ⟨hsu,hsu'⟩ := structure_of_row (hdata u hu).1
    refine ⟨fun h => disjoint_left.mp hd (mark_mem X t) (h.symm ▸ mark_mem X u),?_,?_,?_⟩
    · intro h
      exact disjoint_left.mp hd (by simp [mark,tags] : t.2.1 ∈ mark X t) (by simp [mark,tags,h])
    · intro h
      exact disjoint_left.mp hd (by simp [mark,tags] : t.2.2 ∈ mark X t) (by simp [mark,tags,h])
    · exact (Nat.disjoint_primeFactors hst.ne_zero hsu.ne_zero).mp (hd.mono hst' hsu')


#print axioms Window.win_count
#print axioms in_intervals
end
end Rough239
