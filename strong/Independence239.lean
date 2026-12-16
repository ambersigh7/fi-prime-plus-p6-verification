import JointWindows239

/- SPDX-License-Identifier: Apache-2.0
   Comparison with the product of the actual one-window counts. -/
namespace Rough239.Scale
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {a b c d ε : ℝ} {k n X L H : ℕ} {B U : Finset ℕ}

/-- A single prime may have several witnesses. Count it once. -/
def choices (a : ℝ) (X L H : ℕ) (B : Finset ℕ) :=
  (Ioc L H).filter fun p => ∃ l m, Data a X p l m ∧ Disjoint (tags X p l m) B

def independent (a : ℝ) (X : ℕ) (B : Finset ℕ) (L H : Fin n → ℕ) :=
  Fintype.piFinset fun i => choices a X (L i) (H i) B

lemma subset_independent (L H : Fin n → ℕ) :
    states a X B L H ⊆ independent a X B L H := by
  intro p hp
  obtain ⟨hr,u,hu,_⟩ := mem_states.mp hp
  refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_Ioc.mpr (hr i),?_⟩
  rw [← (hu i).1]
  exact ⟨_,_,(hu i).2⟩

lemma local_subset (hx : 1 < X) : localSet a X L H B ⊆ choices a X L H B := by
  intro p hp
  obtain ⟨hpool,hw⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr hw,pool_data hx hpool⟩

/-- Outside the elementary cover of size O(X^(b + 230/239)), every choice
    of coordinates avoids the marks of the already selected rows. -/
lemma safe {p l m : ℕ} (hx : 1 < X) (hp : Data a X p l m)
    (hn : p ∉ discarded (3/4) X U) : Disjoint (tags X p l m) U := by
  obtain ⟨_,_,heq,hlt,_,_,_,_,_,_,_,_,_,hrough⟩ := hp
  have h1 := coord_bound (show l^2 ≤ X by omega)
  have h2 := coord_bound (show m^2 ≤ X by omega)
  simp only [discarded,mem_union,not_or] at hn
  obtain ⟨⟨⟨⟨⟨_,hB⟩,_⟩,hcoords⟩,_⟩,hrem⟩ := hn
  refine disjoint_left.mpr fun q hq hu => ?_
  simp only [tags,mem_insert] at hq
  rcases hq with hq|hq|hq|hh
  · subst q
    exact hcoords (mem_image.mpr ⟨(m,l),mem_product.mpr
      ⟨mem_union_left _ (mem_union_left _ hu),h1⟩,show m^2+l^2=p by omega⟩)
  · subst q
    exact hcoords (mem_image.mpr ⟨(l,m),mem_product.mpr
      ⟨mem_union_left _ (mem_union_left _ hu),h2⟩,heq.symm⟩)
  · exact hB (hq ▸ hu)
  have hqlo : (X:ℝ)^(9/239:ℝ) ≤ q := by
    apply le_of_pow_le_pow_left₀ (show 239 ≠ (0:ℕ) by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),
      show (9/239:ℝ) * (239:ℕ) = ((9:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact_mod_cast hrough q (Nat.prime_of_mem_primeFactors hh) (Nat.dvd_of_mem_primeFactors hh)
  obtain ⟨j,hj⟩ := Nat.dvd_of_mem_primeFactors hh
  have hj' : (j:ℝ) ≤ (X:ℝ)^(230/239:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (X:ℝ)^(9/239:ℝ) by positivity)
    rw [← Real.rpow_add (by positivity),show (9/239:ℝ)+230/239=1 by norm_num,Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right hqlo (Nat.cast_nonneg j)).trans
      (by exact_mod_cast (show q*j ≤ X by omega))
  exact hrem (mem_image.mpr ⟨(q,j),mem_product.mpr ⟨hu,box_mem hj'⟩,show X-q*j=p by omega⟩)

def LossBound (a d : ℝ) (k X N : ℕ) (B : Finset ℕ) : Prop :=
  ∀ L H, Wide k X L H → ∀ U : Finset ℕ, U.card ≤ N*9 →
    ((discarded (3/4) X U).card:ℝ) ≤ d * ((choices a X L H B).card:ℝ)

lemma fiber (hx : 1 < X) {N : ℕ} (h : LossBound a d k X N B) (hn : n ≤ N)
    (L H : Fin (n+1) → ℕ) (hw : Wide k X (L 0) (H 0))
    (p : Fin n → ℕ) (hp : p ∈ states a X B (tail L) (tail H)) :
    (1-d) * ((choices a X (L 0) (H 0) B).card:ℝ) ≤
      (((states a X B L H).filter fun v => tail v = p).card:ℝ) := by
  obtain ⟨hw',u,hu,hd⟩ := mem_states.mp hp
  let U := univ.biUnion fun i => mark X (u i)
  have hU : U.card ≤ n*9 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun i _ => mark_size (r:=u i) (hu i).2.1)).trans ?_)
    simp
  let C := choices a X (L 0) (H 0) B
  let D := discarded (3/4) X U
  have hsub : C ⊆ C \ D ∪ D := by
    intro q hq
    by_cases hd' : q ∈ D
    · exact mem_union_right _ hd'
    exact mem_union_left _ (mem_sdiff.mpr ⟨hq,hd'⟩)
  have hcard : (C.card:ℝ) ≤ ((C \ D).card:ℝ) + D.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hD : (D.card:ℝ) ≤ d * (C.card:ℝ) := h _ _ hw U (hU.trans (Nat.mul_le_mul_right _ hn))
  have hcount : (1-d) * (C.card:ℝ) ≤ ((C \ D).card:ℝ) := by linarith
  refine hcount.trans (Nat.cast_le.mpr ?_)
  let prepend : ℕ → (Fin (n+1) → ℕ) := fun q => Fin.cons q p
  apply card_le_card_of_injOn prepend
  · intro q hq
    obtain ⟨hc,hout⟩ := mem_sdiff.mp hq
    obtain ⟨hpos,l,m,hdata,havoid⟩ := mem_filter.mp hc
    let r : Row := (q,l,m)
    have hsep (i) : Disjoint (mark X r) (mark X (u i)) :=
      disjoint_left.mpr fun _ ht ht' => disjoint_left.mp (safe hx hdata hout) ht
        (mem_biUnion.mpr ⟨i,mem_univ _,ht'⟩)
    refine mem_filter.mpr ⟨mem_states.mpr ⟨?_,Fin.cons r u,?_,?_⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact mem_Ioc.mp hpos
      | succ j => simpa [prepend,tail] using hw' j
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨rfl,hdata,havoid⟩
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

lemma survival (hx : 1 < X) {N : ℕ} (h : LossBound a d k X N B)
    (hd' : d ≤ 1) (hn : n ≤ N) (L H : Fin n → ℕ) (hw : ∀ i, Wide k X (L i) (H i)) :
    (1-d)^n * (∏ i, ((choices a X (L i) (H i) B).card:ℝ)) ≤
      ((states a X B L H).card:ℝ) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero,pow_zero,mul_one]
    have hp : (fun _ : Fin 0 => 0) ∈ states a X B L H :=
      mem_states.mpr ⟨fun i => Fin.elim0 i,fun _ => (0,0,0),
        fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ⟨_,hp⟩)
  | succ n ih =>
    let T := states a X B (tail L) (tail H)
    let S := states a X B L H
    let C := ((choices a X (L 0) (H 0) B).card:ℝ)
    let P := ∏ i : Fin n, ((choices a X (L i.succ) (H i.succ) B).card:ℝ)
    have hC : 0 ≤ C := Nat.cast_nonneg _
    have hn' : n ≤ N := by omega
    have hi : (1-d)^n*P ≤ (T.card:ℝ) := ih hn' (tail L) (tail H) (fun i => hw i.succ)
    rw [Fin.prod_univ_succ,pow_succ]
    calc
      (1-d)^n * (1-d) * (C * P) = ((1-d)*C) * ((1-d)^n*P) := by ring
      _ ≤ ((1-d)*C) * (T.card:ℝ) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg (sub_nonneg.mpr hd') hC)
      _ = ∑ _p ∈ T, (1-d)*C := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ p ∈ T, ∑ v ∈ S with tail v = p, (1:ℝ) := by
        refine sum_le_sum fun p hp => ?_
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact fiber hx h hn' L H (hw 0) p hp
      _ ≤ ∑ _v ∈ S, (1:ℝ) :=
        sum_fiberwise_le_sum_of_sum_fiber_nonneg (fun _ _ => sum_nonneg fun _ _ => zero_le_one)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]

lemma mass_min (hx : 1 < X) (hc : 0 < c) (hw : Wide k X L H) :
    c * (X:ℝ) / Real.log X ^ (k+3) ≤ volume c X L H := by
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hlog := Real.log_pos hx'
  rw [volume,pow_add,← div_div]
  exact div_le_div_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left hw.2.2 hc.le) (by positivity)

lemma small_loss {β η : ℝ} (ha : 3/4 ≤ a) (ha' : a < 1) (hβ : β < 9/239)
    (hb : 0 ≤ b) (hgap : b + η < 9/239) (hη : 0 < η) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ B : Finset ℕ, (B.card:ℝ) ≤ 10*(X:ℝ)^β →
      ∀ n : ℕ, (n:ℝ) ≤ (X:ℝ)^b → LossBound a ((X:ℝ)^(-η)) k X n B := by
  obtain ⟨c,hc,hm⟩ := local_mass ha ha' hβ
  obtain ⟨C,hC,hcov⟩ := discarded_bound (by norm_num : (3/4:ℝ) ≤ 3/4)
    (by linarith : b < 9/239)
  have hsave := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Conjectures.Goldbach.Ogp12FiWeighted_aux.power_saving
      (show b+230/239+η < 1 by linarith) (C/c) 0 (k+3))
  filter_upwards [hm k,hcov,hsave,eventually_gt_atTop 1] with X hmX hcovX hs hx
  intro he B hB n hn L H hw U hU
  have hx' : 0 < (X:ℝ) := by positivity
  have hu : (U.card:ℝ) ≤ 10*(X:ℝ)^b := by
    have h : (U.card:ℝ) ≤ (n:ℝ)*9 := by exact_mod_cast hU
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hcU := hcovX U hu
  rw [max_eq_right (by linarith : (3/4:ℝ) ≤ b+230/239)] at hcU
  have hv := (mass_min hx hc hw).trans ((hmX he L H hw B hB).trans
    (Nat.cast_le.mpr (card_le_card (local_subset hx))))
  refine hcU.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity)))
  change C/c * Real.log X ^ 0 * (X:ℝ)^(b+230/239+η) ≤ (X:ℝ) / Real.log X ^ (k+3) at hs
  rw [pow_zero,mul_one,Real.rpow_add hx',div_mul_eq_mul_div,div_le_iff₀ hc] at hs
  rw [Real.rpow_neg hx'.le,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  rw [mul_assoc, mul_comm c, mul_div_right_comm]
  exact hs

/-- Control of the relative count per coordinate throughout the packing range. -/
theorem product_bound {β η : ℝ} (ha : 3/4 ≤ a) (ha' : a < 1) (hβ : β < 9/239)
    (hb : 0 ≤ b) (hgap : b + η < 9/239) (hη : 0 < η) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ B : Finset ℕ, (B.card:ℝ) ≤ 10*(X:ℝ)^β →
      ∀ n : ℕ, (n:ℝ) ≤ (X:ℝ)^b → ∀ L H : Fin n → ℕ,
      (∀ i, Wide k X (L i) (H i)) →
      0 < (independent a X B L H).card ∧
      (1-(X:ℝ)^(-η))^n * ((independent a X B L H).card:ℝ) ≤ ((states a X B L H).card:ℝ) ∧
      (states a X B L H).card ≤ (independent a X B L H).card := by
  obtain ⟨c,hc,hm⟩ := local_mass ha ha' hβ
  filter_upwards [small_loss ha ha' hβ hb hgap hη k,hm k,eventually_gt_atTop 1] with X hs hmX hx
  intro he B hB n hn L H hw
  refine ⟨?_,?_,card_le_card (subset_independent L H)⟩
  · rw [independent,Fintype.card_piFinset]
    refine prod_pos fun i _ => ?_
    have hp := (volume_pos hx hc (hw i)).trans_le (hmX he _ _ (hw i) B hB)
    exact lt_of_lt_of_le (Nat.cast_pos.mp hp) (card_le_card (local_subset hx))
  · rw [independent,Fintype.card_piFinset,Nat.cast_prod]
    exact survival hx (hs he B hB n hn)
      (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hx.le) (by linarith))
      le_rfl L H hw

/-- The independent product loses at most X^(-η) of its mass to collisions.
    Both the forbidden set and the windows may depend on X. -/
theorem independence {β η : ℝ} (ha : 3/4 ≤ a) (ha' : a < 1) (hβ : β < 9/239)
    (hb : 0 ≤ b) (hgap : 2*b + η < 9/239) (hη : 0 < η) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ B : Finset ℕ, (B.card:ℝ) ≤ 10*(X:ℝ)^β →
      ∀ n : ℕ, (n:ℝ) ≤ (X:ℝ)^b → ∀ L H : Fin n → ℕ,
      (∀ i, Wide k X (L i) (H i)) →
      (1-(X:ℝ)^(-η)) * ((independent a X B L H).card:ℝ) ≤ ((states a X B L H).card:ℝ) ∧
      (states a X B L H).card ≤ (independent a X B L H).card := by
  filter_upwards [product_bound ha ha' hβ hb (by linarith : b+(b+η) < 9/239)
    (by linarith) k,eventually_gt_atTop 1] with X hs hx
  intro he B hB n hn L H hw
  refine ⟨?_,card_le_card (subset_independent L H)⟩
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hd : (X:ℝ)^(-(b+η)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx'.le (by linarith)
  have hu : n * (X:ℝ)^(-(b+η)) ≤ (X:ℝ)^(-η) := by
    refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (X:ℝ)^(-(b+η)))).trans_eq ?_
    rw [← Real.rpow_add (by positivity),show b + -(b+η) = -η by ring]
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hu 1) (Nat.cast_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (hs he B hB n hn L H hw).2.1
  simpa only [mul_neg,sub_eq_add_neg] using
    one_add_mul_le_pow (show -2 ≤ -((X:ℝ)^(-(b+η))) by linarith) n

def rate {α : Type} (S : Finset α) (P : α → Prop) : ℝ :=
  ((S.filter P).card:ℝ) / S.card

lemma comparison {α : Type} {S T : Finset α} (h : S ⊆ T) (ht : 0 < (T.card:ℝ))
    (he : ε < 1) (hp : (1-ε) * (T.card:ℝ) ≤ (S.card:ℝ)) (P : α → Prop) :
    0 < S.card ∧ |rate S P - rate T P| ≤ ε := by
  have hs := (mul_pos (sub_pos.mpr he) ht).trans_le hp
  have hst : (S.card:ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card h)
  have aux (Q : α → Prop) : rate S Q - rate T Q ≤ ε := by
    have hq : ((S.filter Q).card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have hq' : ((S.filter Q).card:ℝ) ≤ (T.filter Q).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))
    unfold rate
    rw [div_sub_div _ _ hs.ne' ht.ne',div_le_iff₀ (mul_pos hs ht)]
    linarith only [mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hst),
      mul_le_mul_of_nonneg_right hq' hs.le,mul_le_mul_of_nonneg_right hp hs.le]
  have complement (R : Finset α) (hr : 0 < (R.card:ℝ)) :
      rate R P + rate R (fun x => ¬P x) = 1 := by
    rw [rate,rate,← add_div,← Nat.cast_add,card_filter_add_card_filter_not,div_self hr.ne']
  exact ⟨Nat.cast_pos.mp hs,abs_le.mpr ⟨by
    linarith only [aux (fun x => ¬P x),complement S hs,complement T ht],aux P⟩⟩

/-- Uniform event comparison, including events depending on all coordinates. -/
theorem total_variation {β η : ℝ} (ha : 3/4 ≤ a) (ha' : a < 1) (hβ : β < 9/239)
    (hb : 0 ≤ b) (hgap : 2*b + η < 9/239) (hη : 0 < η) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ B : Finset ℕ, (B.card:ℝ) ≤ 10*(X:ℝ)^β →
      ∀ n : ℕ, (n:ℝ) ≤ (X:ℝ)^b → ∀ L H : Fin n → ℕ,
      (∀ i, Wide k X (L i) (H i)) → ∀ P : (Fin n → ℕ) → Prop,
      0 < (states a X B L H).card ∧
      |rate (states a X B L H) P - rate (independent a X B L H) P| ≤ (X:ℝ)^(-η) := by
  filter_upwards [independence ha ha' hβ hb hgap hη k,
    product_bound ha ha' hβ hb (by linarith : b+η < 9/239) hη k,
    eventually_gt_atTop 1] with X hi hp hx
  intro he B hB n hn L H hw P
  exact comparison (subset_independent L H) (Nat.cast_pos.mpr (hp he B hB n hn L H hw).1)
    (Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hx) (neg_neg_of_pos hη))
    (hi he B hB n hn L H hw).1 P

#print axioms product_bound
#print axioms independence
#print axioms total_variation
end
end Rough239.Scale
