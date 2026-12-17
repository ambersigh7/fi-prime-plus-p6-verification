import ProfileSieve

/- SPDX-License-Identifier: Apache-2.0
   Use the whole Richert weight, retaining simultaneous inequalities for
   every subproduct instead of recording only the number of factors. -/
namespace Profile40
open Conjectures.Goldbach Ogp12SieveEven_aux Ogp12SieveShift_aux Ogp12ErdosTotal_aux
open GaussianChen Filter Topology Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

/-- Every collection of distinct prime divisors pays a minimum size cost. -/
def Profile (X n : ℕ) : Prop :=
  ∀ D ⊆ n.primeFactors, X^(21*D.card) < X^45 * (∏ q ∈ D, q)^100

/-- The complementary form when there are exactly six primes. -/
def SixCaps (X n : ℕ) : Prop :=
  ∀ D ⊆ n.primeFactors, (∏ q ∈ D, q)^100 < X^(19+21*D.card)

lemma length_card {n : ℕ} (hs : Squarefree n) :
    n.primeFactorsList.length = n.primeFactors.card := by
  rw [← ArithmeticFunction.cardFactors_apply]
  exact ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
    hs.ne_zero).mpr hs).symm.trans ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors

theorem count_le {X n : ℕ} (hx : 1 < X) (hn : n ≤ X) (hs : Squarefree n)
    (hp : Profile X n) : n.primeFactorsList.length ≤ 6 := by
  rw [length_card hs]
  have h := hp n.primeFactors (Subset.refl _)
  rw [Nat.prod_primeFactors_of_squarefree hs] at h
  by_contra! hf
  have ht : X^45 * n^100 ≤ X^(21*n.primeFactors.card) := by
    calc
      _ ≤ X^45 * X^100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
      _ = X^(45+100) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  exact (not_lt.mpr ht) h

theorem six_caps {X n : ℕ} (hx : 1 < X) (hn : n ≤ X) (hs : Squarefree n)
    (hp : Profile X n) (hc : n.primeFactorsList.length = 6) : SixCaps X n := by
  rw [length_card hs] at hc
  intro D hd
  let E := n.primeFactors \ D
  let d := ∏ q ∈ D, q
  let e := ∏ q ∈ E, q
  have hmul : e*d=n := (prod_sdiff hd).trans (Nat.prod_primeFactors_of_squarefree hs)
  have hd0 : 0 < d := prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (hd hq)).pos
  have h := hp E sdiff_subset
  have hsize : E.card+D.card=6 := by
    rw [show E=n.primeFactors \ D from rfl, card_sdiff_of_subset hd]
    have := card_le_card hd
    omega
  change X^(21*E.card) < X^45*e^100 at h
  have hx0 : 0 < X := by omega
  have hh : X^(21*E.card)*d^100 < X^(21*E.card)*X^(19+21*D.card) := by
    calc
      _ < X^45*e^100*d^100 := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = X^45*n^100 := by rw [mul_assoc,← mul_pow,hmul]
      _ ≤ X^45*X^100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
      _ = _ := by rw [← pow_add,← pow_add,show 45+100=21*E.card+(19+21*D.card) by omega]
  exact lt_of_mul_lt_mul_left hh (by positivity)

theorem six_single {X n : ℕ} (h : SixCaps X n) {q : ℕ} (hq : q.Prime) (hd : q ∣ n)
    (hn : n ≠ 0) : q^5 < X^2 := by
  have hq' := h {q} (singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hq,hd,hn⟩))
  rw [prod_singleton,card_singleton,show 19+21*1=40 by decide] at hq'
  by_contra! hu
  have h' := Nat.pow_le_pow_left hu 20
  rw [← pow_mul, ← pow_mul] at h'
  exact hq'.not_ge h'

def keep (X p : ℕ) : Prop :=
  Squarefree (seN X p) ∧ (seN X p).primeFactorsList.length ≤ 6 ∧
  Profile X (seN X p) ∧ ∀ q ∈ (seN X p).primeFactors, X ≤ q^40

namespace Window

variable {k : ℕ} (W : Window k)

def cost (X p : ℕ) : ℝ :=
  ∑ q ∈ ssBlock X (1/40) 0.21 with q ∣ seN X p, vssWeight X q

lemma cost_nonneg {X : ℕ} (hx : 1 < X) (p : ℕ) : 0 ≤ cost X p :=
  sum_nonneg fun q hq => (vssWeight_mem hx (mem_filter.mp hq).1 (by norm_num) le_rfl).1

lemma cost_subset {X p : ℕ} (hx : 1 < X) (hp : p ∈ W.rough X)
    {D : Finset ℕ} (hd : D ⊆ (seN X p).primeFactors) :
    (∑ q ∈ D, vssWeight X q) ≤ cost X p := by
  have h0 : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  let f (q : ℕ) := if (q:ℝ) < vssY X then vssWeight X q else 0
  have hnn (q) (hq : q ∈ (seN X p).primeFactors) : 0 ≤ f q := by
    unfold f
    split_ifs with hq'
    · have hu : q ∈ (seN X p).primeFactors.filter (fun t : ℕ => (t:ℝ) < vssY X) :=
        mem_filter.mpr ⟨hq,hq'⟩
      rw [← W.block_rough hp] at hu
      exact (vssWeight_mem hx (mem_filter.mp hu).1 (by norm_num) le_rfl).1
    exact le_rfl
  rw [cost,W.block_rough hp,sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hd (fun q hq _ => hnn q hq))
  refine sum_le_sum fun q _ => ?_
  split_ifs with h
  · exact le_rfl
  have hge : (X:ℝ)^(0.21:ℝ) ≤ q := le_of_not_gt h
  have hh := Real.log_le_log (Real.rpow_pos_of_pos h0 _) hge
  rw [Real.log_rpow h0] at hh
  exact sub_nonpos.mpr ((one_le_div (by norm_num : (0:ℝ)<0.21)).mpr
    ((le_div_iff₀ (Real.log_pos (Nat.one_lt_cast.mpr hx))).mpr hh))

theorem profile_of_cost {X p : ℕ} (hx : 1 < X) (hp : p ∈ W.rough X)
    (hc : cost X p < 2.14) : Profile X (seN X p) := by
  intro D hd
  have hl := Real.log_pos (Nat.one_lt_cast.mpr hx : (1:ℝ) < X)
  have hX : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq (q) (h : q ∈ D) : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (hd h)).pos
  have hp' := prod_pos hq
  have h := (W.cost_subset hx hp hd).trans_lt hc
  unfold vssWeight ssT at h
  rw [sum_sub_distrib,← sum_div,← sum_div,sum_const,nsmul_eq_mul,mul_one,
    sub_lt_comm,lt_div_iff₀ (by norm_num : (0:ℝ)<0.21),lt_div_iff₀ hl] at h
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  by_contra! hh
  have hle := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_prod (fun q h => (hq q h).ne')] at hle
  push_cast at hle
  linarith only [h,hl,hle]

def wins (X : ℕ) := (W.rough X).filter (keep X)

lemma qualify {X p : ℕ} (hx : 1 < X) (hp : p ∈ W.rough X)
    (hs : Squarefree (seN X p)) (hc : cost X p < 2.14) : p ∈ W.wins X := by
  have h := W.profile_of_cost hx hp hc
  have hle : seN X p ≤ X := Nat.sub_le _ _
  refine mem_filter.mpr ⟨hp,hs,count_le hx hle hs h,h,?_⟩
  intro q hq
  have hq' := pow_le_pow_left₀ (by unfold vssZ; positivity : 0 ≤ vssZ X)
    ((W.rough_mem.mp hp).2 q hq) 40
  rw [vssZ,← Real.rpow_mul_natCast (by positivity),
    show (1/40:ℝ) * (40:ℕ) = 1 by norm_num,Real.rpow_one] at hq'
  exact_mod_cast hq'

lemma charge (X : ℕ) (hx : 1 < X) :
    let F := (W.rough X).filter fun p => ¬ Squarefree (seN X p)
    2.14 * (((W.rough X).card:ℝ) - F.card - (W.wins X).card) ≤
      vsePenalty X (W.rough X) (1/40) 0.21 := by
  intro F
  let B := (W.rough X).filter fun p => 2.14 ≤ cost X p
  have hu : W.rough X ⊆ W.wins X ∪ (F ∪ B) := by
    intro p hp
    by_cases hs : Squarefree (seN X p)
    · rcases lt_or_ge (cost X p) 2.14 with hc|hc
      · exact mem_union_left _ (W.qualify hx hp hs hc)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,hc⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,hs⟩))
  have hh : ((W.rough X).card:ℝ) ≤ (W.wins X).card + ((F.card:ℝ) + B.card) := by
    exact_mod_cast (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add (le_refl _) (card_union_le _ _)))
  rw [vseSwap]
  calc
    _ ≤ 2.14 * (B.card:ℝ) := by linarith only [hh]
    _ = ∑ _ ∈ B, (2.14:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ p ∈ B, cost X p := sum_le_sum fun _ hp => (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ W.rough X, cost X p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => cost_nonneg hx p

theorem win_count :
    ∀ᶠ X : ℕ in atTop, Even X → 0.0018 * W.scale X ≤ ((W.wins X).card:ℝ) := by
  filter_upwards [W.early,W.late ss_ray,W.nonsq,W.scale_pos,eventually_gt_atTop 1]
    with X h1 h2 h3 hm hx
  intro he
  have hb := W.charge X hx
  rw [vseWeight_split] at hb
  linarith only [hm,(h1 he).1,(h1 he).2,h2 he,h3,hb]

theorem plenty {b : ℝ} (hb : b < 1) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, Even X → C * (X:ℝ)^b ≤ ((W.wins X).card:ℝ) := by
  filter_upwards [W.win_count,W.small hb C (by norm_num : (0:ℝ) < 0.0018)]
    with X h h'
  exact fun he => h'.trans (h he)

end Window
#print axioms count_le
#print axioms six_caps
#print axioms six_single
#print axioms Window.profile_of_cost
#print axioms Window.win_count
end
end Profile40
