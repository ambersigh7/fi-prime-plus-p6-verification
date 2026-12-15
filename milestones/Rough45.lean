import Conjectures.Goldbach.Anon12RoughEven

/- A stronger lower cutoff for the prime factors in the even FI + P6 sieve.
   Based on fi-prime-plus-p6 a12943ee, especially SeLinear and SeFinish.
   SPDX-License-Identifier: Apache-2.0 -/
namespace Rough45
open Conjectures.Goldbach.Ogp12SieveEven_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset Filter Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000

def band (X : ℕ) := ssBlock X (1/56) (1/45)

lemma upperFive : sieveF 5 ≤ 1.002 := by
  have hu := ss_upper5 5 (by norm_num) (by norm_num)
  rw [show 2*((5:ℝ)-(5:ℤ))-1 = ((-1:ℤ):ℝ) by norm_num, ss_eval_at,
    show ssAt (-1) ssUpper5 = 14060916324 by decide] at hu
  have h := (abs_le.mp hu).2
  unfold ssJ at h
  norm_num at h
  by_contra! ht
  have hb := mul_le_mul ss_buchstab.1 ht.le (by norm_num) (by linarith [ss_buchstab.1])
  linarith only [hb,h]

lemma bandMass :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ band X, ssG X q) ≤ 0.2191 := by
  have ha : (0:ℝ) < 1/56 := by norm_num
  have hb : (0:ℝ) < 1/45 := by norm_num
  have hh : Real.log (1/45) - Real.log (1/56) < 0.219 := by
    rw [← Real.log_div hb.ne' ha.ne', Real.log_lt_iff_lt_exp (by positivity)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.219) 5)
    norm_num [sum_range_succ, Nat.factorial]
  have h := ss_window_mass ha (show (1/56:ℝ) < 1/45 by norm_num) (by norm_num : (1:ℤ) ≠ 0)
  filter_upwards [h.eventually (gt_mem_nhds hh),
    (ssPower ha).eventually (eventually_ge_atTop 100000000)] with X hx he
  have hcmp := se_compare_sum (b:=1/45) he (fun _ => 1) (fun _ _ => by norm_num)
  simp only [mul_one] at hcmp
  change (∑ q ∈ band X, ssG 1 q) < 0.219 at hx
  change (∑ q ∈ band X, ssG X q) ≤ 1.00001 * (∑ q ∈ band X, ssG 1 q) at hcmp
  linarith only [hx,hcmp]

lemma bandIncidence :
    ∀ᶠ X : ℕ in atTop, Even X →
      (∑ q ∈ band X, ((seFiber X (seRough X) q).card:ℝ)) ≤ 0.220 * ssScale X X := by
  obtain ⟨C,hC,hlin⟩ := seLinear
  filter_upwards [eventually_gt_atTop 1,ssZ_top.eventually (eventually_ge_atTop 2),
    ssBase_pos ssVolume,seScale_pos ssVolume,ssLevelTiny C hC,bandMass,
    seTail_small ssVolume ssBV (by norm_num : (0:ℝ) ≤ 0.124)
      (by norm_num) (by norm_num : (0:ℝ) < 0.00002)]
    with X hx hz hbase hs htiny hmass herr
  intro he
  let D := (X:ℝ)^(0.124:ℝ)
  have hx1 : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx.le
  have hd : ssZ X ≤ D := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/56:ℝ) ≤ 0.124)
  have hr := (hlin X D he hz hbase hd).2
  have hq (q) (h : q ∈ band X) :
      ((seFiber X (seRough X) q).card:ℝ) ≤
        ssScale X X * 1.00201 * ssG X q + seErrQ X q D := by
    obtain ⟨hp,hl,hu⟩ := ssBlock_mem.mp h
    have hm : q ∈ ssBlock X (1/56) 0.102 :=
      ssBlock_mem.mpr ⟨hp,hl,hu.trans_le (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))⟩
    have hD : ssZ X ≤ D/q := ssLevelQ hx (by norm_num : (0.124:ℝ) ≤ 0.124) hm
    have ht := (ssT_range hx (show q ∈ ssBlock X (1/56) (1/45) from h)).2
    have hs5 : 5 ≤ Real.log (D/q) / Real.log (ssZ X) := by
      unfold D
      rw [ssLogRatioQ hx hp]
      linarith only [ht]
    have hu5 := sieveF_antitone_and_sievef_monotone.1
      (show 5 ∈ Set.Ici (1:ℝ) by norm_num) (Set.mem_Ici.mpr (le_trans (by norm_num) hs5)) hs5
    refine (hr q hp hl hD).trans (add_le_add ?_ le_rfl)
    rw [mul_right_comm (ssScale X X) 1.00201]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hs.le (ssG_mem X hp).1)
    unfold ssAErr
    linarith only [upperFive,hu5,(htiny _ hD).1]
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have hmain := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ ssScale X X * 1.00201 by positivity)
  have he' := (seErrQ_sum X D (band X)).trans (herr he)
  linarith only [hmain,he',hs]

def localWeight (X p : ℕ) :=
  ∑ q ∈ ssBlock X (1/56) 0.289 with q ∣ seN X p, ssWeight X q

def hits (X p : ℕ) : ℝ := ((band X).filter (fun q => q ∣ seN X p)).card

lemma sum_hits (X : ℕ) :
    ∑ p ∈ seRough X, hits X p =
      ∑ q ∈ band X, ((seFiber X (seRough X) q).card:ℝ) := by
  unfold hits seFiber
  simp_rw [← sum_boole]
  rw [sum_comm]

def keep (X p : ℕ) : Prop :=
  Squarefree (seN X p) ∧ (seN X p).primeFactorsList.length ≤ 6 ∧
    ∀ q ∈ (seN X p).primeFactors, X ≤ q^45

def winners (X : ℕ) := (seRough X).filter (keep X)

lemma band_cost {X p q : ℕ} (hx : 1 < X) (hq : q ∈ band X) (hd : q ∣ seN X p) :
    3.5397 ≤ localWeight X p + 2.62 * hits X p := by
  have hhit : 1 ≤ hits X p := by
    unfold hits
    exact_mod_cast (show 1 ≤ ((band X).filter (fun q => q ∣ seN X p)).card from
      card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hd⟩⟩)
  obtain ⟨hp,hl,hu⟩ := ssBlock_mem.mp hq
  have hq' : q ∈ ssBlock X (1/56) 0.289 :=
    ssBlock_mem.mpr ⟨hp,hl,hu.trans_le
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx.le) (by norm_num))⟩
  have hterm : ssWeight X q ≤ localWeight X p :=
    single_le_sum (f := ssWeight X)
      (fun r hr => (ssWeight_mem hx (mem_filter.mp hr).1 (by norm_num) le_rfl).1)
      (mem_filter.mpr ⟨hq',hd⟩)
  have ht := (ssT_range hx (show q ∈ ssBlock X (1/56) (1/45) from hq)).2
  unfold ssWeight at hterm
  rw [show (0.289:ℝ) = 289/1000 by norm_num] at hterm
  linarith only [hterm,ht,hhit]

lemma cost {X p : ℕ} (hx : 1 < X) (hl : 100000 * Real.log 2 ≤ Real.log X)
    (hp : p ∈ seRough X) :
    (3.5397:ℝ) ≤ localWeight X p + 2.62 * hits X p +
      3.5397 * ((if ¬ Squarefree (seN X p) then (1:ℝ) else 0) +
        (if keep X p then (1:ℝ) else 0)) := by
  have hw : 0 ≤ localWeight X p :=
    sum_nonneg fun q hq => (ssWeight_mem hx (mem_filter.mp hq).1 (by norm_num) le_rfl).1
  have hh : 0 ≤ hits X p := by unfold hits; positivity
  by_cases hs : Squarefree (seN X p)
  · rw [ite_eq_right (not_not.mpr hs)]
    by_cases hk : keep X p
    · rw [ite_eq_left hk]
      linarith
    rw [ite_eq_right hk, add_zero, mul_zero, add_zero]
    by_cases hc : (seN X p).primeFactorsList.length ≤ 6
    · have bad : ¬ ∀ q ∈ (seN X p).primeFactors, X ≤ q^45 := fun h => hk ⟨hs,hc,h⟩
      push Not at bad
      obtain ⟨q,hq,hlt⟩ := bad
      have high : (q:ℝ) < (X:ℝ)^(1/45:ℝ) := by
        by_contra! hn
        have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (X:ℝ)^(1/45:ℝ)) hn 45
        rw [← Real.rpow_mul_natCast (by positivity),show (1/45:ℝ)*(45:ℕ) = 1 by norm_num,
          Real.rpow_one] at ht
        exact hlt.not_ge (by exact_mod_cast ht)
      exact band_cost hx (ssBlock_mem.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        (seRough_mem.mp hp).2 q hq,high⟩) (Nat.dvd_of_mem_primeFactors hq)
    · have hbad : 3.5397 ≤ localWeight X p := se_richert_one hx hl hp hs (by omega)
      linarith
  · rw [ite_eq_left hs,ite_eq_right (fun h : keep X p => hs h.1)]
    linarith

theorem count45 :
    ∀ᶠ X : ℕ in atTop, Even X → 0.005 * ssScale X X ≤ ((winners X).card:ℝ) := by
  filter_upwards [seEarly ssVolume ssBV, seLate ssVolume ss_ray, se_nonsq ssVolume,
    bandIncidence, seScale_pos ssVolume, eventually_gt_atTop (1:ℕ),
    ssLog.eventually (eventually_ge_atTop (100000 * Real.log 2))]
    with X hearly hlate hsquare hband hscale hx hlog
  intro he
  have h := sum_le_sum (s := seRough X) (fun p hp => cost hx hlog hp)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
    ← mul_sum, sum_hits, ← mul_sum, sum_add_distrib, sum_boole, sum_boole] at h
  have hw : ∑ p ∈ seRough X, localWeight X p =
      sePenalty X (seRough X) (1/56) 0.102 + sePenalty X (seRough X) 0.102 0.289 :=
    (seSwap X (seRough X) (1/56) 0.289).symm.trans (seWeight_split X (seRough X))
  rw [hw] at h
  unfold winners
  linarith only [h,(hearly he).1,(hearly he).2,hlate he,hsquare,hband he,hscale]

theorem plentiful {b : ℝ} (hb : b < 1) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, Even X → C * (X:ℝ)^b ≤ ((winners X).card:ℝ) := by
  filter_upwards [count45,sePowSmall ssVolume hb C (by norm_num : (0:ℝ) < 0.005)]
    with X h h'
  exact fun he => h'.trans (h he)

theorem rough45 :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
      ∃ p l m r : ℕ, p.Prime ∧ l.Prime ∧ p = l^2 + m^2 ∧ X = p + r ∧
        1 < r ∧ Squarefree r ∧ r.primeFactorsList.length ≤ 6 ∧
        ∀ q : ℕ, q.Prime → q ∣ r → X ≤ q^45 := by
  apply Filter.eventually_atTop.1
  filter_upwards [plentiful (by norm_num : (0:ℝ) < 1) 2] with X h
  intro he
  have hcard : 1 < (winners X).card := by
    have ht := h he
    rw [Real.rpow_zero, mul_one] at ht
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) ht)
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
  have hex : ∃ p ∈ winners X, p ≠ X-1 := by
    by_cases h : a = X-1
    · exact ⟨b,hb,fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨p,hp,hne⟩ := hex
  obtain ⟨hp',hs,hc,hq⟩ := mem_filter.mp hp
  obtain ⟨_,hpp,⟨l,m,hl,heq⟩,hlt⟩ := seA_mem.mp (seRough_mem.mp hp').1
  refine ⟨p,l,m,X-p,hpp,hl,heq,by omega,by omega,hs,hc,?_⟩
  exact fun q hprime hd => hq q (Nat.mem_primeFactors.mpr
    ⟨hprime,hd,(Nat.sub_pos_of_lt hlt).ne'⟩)

#print axioms count45
#print axioms plentiful
#print axioms rough45


open Conjectures.Goldbach.Ogp12ErdosTotal_aux

/-- A fixed positive constant works for all large even X. -/
theorem log_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, Even X →
      c * X / (Real.log X)^3 ≤ ((winners X).card:ℝ) := by
  obtain ⟨d,hd,hv⟩ := seV_lower
  let B := psi 1 * (Real.pi / 2)
  have hB : 0 < B := by have := psi_one.1; unfold B; positivity
  refine ⟨0.005 * d * B / 1.00001, by positivity, ?_⟩
  filter_upwards [count45, hv, ssRawBound ssVolume,ssBase_pos ssVolume,
    ssLog.eventually (eventually_gt_atTop 0)] with X hc hV hr hp hl
  intro he
  change B * X ≤ _ at hr
  change d < Real.log X * ssV X (ssZ X) at hV
  change 0 < Real.log (X:ℝ) at hl
  have h₁ := mul_le_mul_of_nonneg_left hr hd.le
  have h₂ := mul_le_mul_of_nonneg_right hV.le
    (show 0 ≤ 1.00001 * ssBase X * Real.log X ^ 2 by positivity)
  refine le_trans ?_ (hc he)
  rw [div_le_iff₀ (by positivity),ssScale, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  linarith only [h₁,h₂]

#print axioms log_bound


/- Packing representations without reusing any prime factor. -/
def scale (X : ℕ) := (X:ℝ)^(44/45:ℝ)
def width (X : ℕ) := ⌊scale X⌋₊
def segment (X : ℕ) := Icc 1 (width X)

lemma seg_size (X : ℕ) : (segment X).card = width X := by
  simp [segment, Nat.card_Icc]

lemma scale_id {X : ℕ} (hx : 1 < X) :
    (X:ℝ)^(1/45:ℝ) * scale X = X := by
  unfold scale
  rw [← Real.rpow_add (by positivity), show (1/45:ℝ)+44/45=1 by norm_num,Real.rpow_one]

lemma quotient_small {X q a : ℕ} (hx : 1 < X) (hq : (X:ℝ)^(1/45:ℝ) ≤ q)
    (ha : 0 < a) (h : q*a ≤ X) : a ∈ segment X := by
  refine mem_Icc.mpr ⟨ha, Nat.le_floor ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (X:ℝ)^(1/45:ℝ) by positivity)
  rw [scale_id hx]
  exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg a)).trans (by exact_mod_cast h)

def ends (X : ℕ) :=
  segment X ∪ (segment X).image (fun j => X-j) ∪ (segment X).image (fun j => X/j)
def core (X : ℕ) := winners X \ ends X

lemma ends_card (X : ℕ) : (ends X).card ≤ 3 * width X := by
  unfold ends
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) card_image_le).trans
  apply (Nat.add_le_add (Nat.add_le_add le_rfl card_image_le) le_rfl).trans
  rw [seg_size]
  omega

lemma winner_data {X p : ℕ} (hp : p ∈ winners X) :
    p.Prime ∧ (∃ l m : ℕ, l.Prime ∧ p = l^2 + m^2) ∧ p < X ∧ keep X p := by
  obtain ⟨h,hk⟩ := mem_filter.mp hp
  obtain ⟨_,hpr,hrep,hlt⟩ := seA_mem.mp (seRough_mem.mp h).1
  exact ⟨hpr,hrep,hlt,hk⟩

lemma central {X p : ℕ} (hx : 1 < X) (hp : p ∈ core X) :
    scale X < p ∧ scale X < (↑(X-p):ℝ) ∧ ¬ p ∣ X := by
  obtain ⟨hw,he⟩ := mem_sdiff.mp hp
  obtain ⟨hpr,_,hlt,_⟩ := winner_data hw
  have hlo : scale X < p := by
    by_contra! h
    exact he (mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hpr.pos,Nat.le_floor h⟩)))
  refine ⟨hlo,?_,?_⟩
  · by_contra! h
    exact he (mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨X-p,mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt,Nat.le_floor h⟩,by omega⟩)))
  · rintro ⟨a,ha⟩
    have ha' : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at ha; omega)
    have hu : (X:ℝ)^(1/45:ℝ) ≤ p :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx.le)
        (by norm_num : (1/45:ℝ) ≤ 44/45)).trans hlo.le
    have hmem := quotient_small hx hu ha' ha.symm.le
    exact he (mem_union_right _ (mem_image.mpr ⟨a,hmem,by
      show X/a = p
      rw [ha, Nat.mul_div_cancel _ ha']⟩))

def supports (X p : ℕ) := insert p (X-p).primeFactors

lemma support_card {X p : ℕ} (hp : p ∈ core X) : (supports X p).card ≤ 7 := by
  have hk := (winner_data (mem_sdiff.mp hp).1).2.2.2
  have h : (X-p).primeFactors.card ≤ 6 :=
    (List.toFinset_card_le _).trans hk.2.1
  exact (card_insert_le _ _).trans (by omega)

lemma big_factor {X p q : ℕ} (hx : 1 < X) (hp : p ∈ core X) (hq : q ∈ supports X p) :
    (X:ℝ)^(1/45:ℝ) ≤ q := by
  rcases mem_insert.mp hq with h|h
  · subst q
    exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx.le)
      (by norm_num : (1/45:ℝ) ≤ 44/45)).trans (central hx hp).1.le
  · have hh := (winner_data (mem_sdiff.mp hp).1).2.2.2.2.2 q h
    have hh' : (X:ℝ) ≤ (q:ℝ)^45 := by exact_mod_cast hh
    have hv := Real.rpow_le_rpow (Nat.cast_nonneg _) hh' (by norm_num : (0:ℝ) ≤ 1/45)
    rw [← Real.rpow_natCast_mul (by positivity),show ((45:ℕ):ℝ)*(1/45:ℝ)=1 by norm_num,
      Real.rpow_one] at hv
    exact hv


def cloud (X q : ℕ) := insert q ((segment X).image (fun j => X-q*j))

lemma covered {X p q : ℕ} (hx : 1 < X) (hp : p ∈ core X) (hq : q ∈ supports X p) :
    p ∈ cloud X q := by
  have hu := big_factor hx hp hq
  rcases mem_insert.mp hq with h|h
  · exact mem_insert.mpr (.inl h.symm)
  obtain ⟨a,ha⟩ := Nat.dvd_of_mem_primeFactors h
  have hlt := (winner_data (mem_sdiff.mp hp).1).2.2.1
  have ha' : 0 < a := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at ha; omega)
  exact mem_insert.mpr (.inr (mem_image.mpr
    ⟨a,quotient_small hx hu ha' (by omega),by omega⟩))

def separate (X : ℕ) (T : Finset ℕ) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Disjoint (supports X p) (supports X q)

lemma packing {X : ℕ} (hx : 1 < X) :
    ∃ T ⊆ core X, separate X T ∧
      (winners X).card ≤ 3 * width X + T.card * (7 * (width X + 1)) := by
  let choices := (core X).powerset.filter (separate X)
  have hn : choices.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [separate]⟩⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image choices card hn
  obtain ⟨hsub,hsep⟩ := mem_filter.mp hT
  have ht := mem_powerset.mp hsub
  let hood := fun a => (supports X a).biUnion (cloud X)
  have hcov : core X ⊆ T.biUnion hood := by
    intro p hp
    by_contra h
    have hd (a) (ha : a ∈ T) : Disjoint (supports X p) (supports X a) := by
      refine disjoint_left.mpr fun q hq hq' => h ?_
      exact mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨q,hq',covered hx hp hq⟩⟩
    have hnot : p ∉ T := by
      intro hmem
      exact disjoint_left.mp (hd p hmem) (mem_insert_self _ _) (mem_insert_self _ _)
    have hin : insert p T ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp ht),?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with ha0|ha0
      · subst a
        exact hd b ((mem_insert.mp hb).resolve_left (Ne.symm hab))
      · rcases mem_insert.mp hb with hb0|hb0
        · subst b
          exact (hd a ha0).symm
        · exact hsep a ha0 b hb0 hab
    have := hmax _ hin
    rw [card_insert_of_notMem hnot] at this
    omega
  have hbound (a) (ha : a ∈ T) : (hood a).card ≤ 7 * (width X + 1) := by
    have hc (q) (_ : q ∈ supports X a) : (cloud X q).card ≤ width X + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add
        (card_image_le.trans (seg_size X).le) le_rfl)
    refine card_biUnion_le.trans ((sum_le_sum hc).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (support_card (ht ha))
  have hu : winners X ⊆ ends X ∪ T.biUnion hood := by
    intro a ha
    by_cases he : a ∈ ends X
    · exact mem_union_left _ he
    · exact mem_union_right _ (hcov (mem_sdiff.mpr ⟨ha,he⟩))
  refine ⟨T,ht,hsep,(card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add (ends_card X) (card_biUnion_le.trans ((sum_le_sum hbound).trans ?_))))⟩
  rw [sum_const,smul_eq_mul]


lemma product_factors {X p : ℕ} (hp : p ∈ core X) :
    (p*(X-p)).primeFactors = supports X p := by
  obtain ⟨hpr,_,hlt,_⟩ := winner_data (mem_sdiff.mp hp).1
  rw [Nat.primeFactors_mul hpr.ne_zero (Nat.sub_pos_of_lt hlt).ne_zero,
      hpr.primeFactors,singleton_union]
  rfl

/-- Each summand exceeds X^(44/45), and no prime is reused. -/
def Family (X : ℕ) (T : Finset ℕ) : Prop :=
  (∀ p ∈ T, p.Prime ∧ (∃ l m : ℕ, l.Prime ∧ p = l^2 + m^2) ∧
    p < X ∧ (X:ℝ)^(44/45:ℝ) < p ∧ (X:ℝ)^(44/45:ℝ) < (↑(X-p):ℝ) ∧
    p.Coprime (X-p) ∧ Squarefree (X-p) ∧ (X-p).primeFactorsList.length ≤ 6 ∧
    ∀ q : ℕ, q.Prime → q ∣ X-p → X ≤ q^45) ∧
  ∀ p ∈ T, ∀ a ∈ T, p ≠ a → Nat.Coprime (p*(X-p)) (a*(X-a))

lemma family_of_core {X : ℕ} {T : Finset ℕ} (hx : 1 < X) (ht : T ⊆ core X)
    (hs : separate X T) : Family X T := by
  constructor
  · intro p hp
    obtain ⟨hpr,hrep,hlt,hsq,hc,hq⟩ := winner_data (mem_sdiff.mp (ht hp)).1
    obtain ⟨hp1,hp2,hn⟩ := central hx (ht hp)
    refine ⟨hpr,hrep,hlt,hp1,hp2,hpr.coprime_iff_not_dvd.mpr ?_,hsq,hc,?_⟩
    · intro hd
      exact hn (by simpa [Nat.sub_add_cancel hlt.le] using dvd_add hd (dvd_refl p))
    · exact fun q hprime hd => hq q (Nat.mem_primeFactors.mpr
        ⟨hprime,hd,(Nat.sub_pos_of_lt hlt).ne'⟩)
  · intro p hp a ha hne
    have nz (v) (hv : v ∈ T) : v*(X-v) ≠ 0 := by
      obtain ⟨hpr,_,hlt,_⟩ := winner_data (mem_sdiff.mp (ht hv)).1
      exact mul_ne_zero hpr.ne_zero (Nat.sub_pos_of_lt hlt).ne'
    rw [← Nat.disjoint_primeFactors (nz p hp) (nz a ha),
      product_factors (ht hp),product_factors (ht ha)]
    exact hs p hp a ha hne

theorem disjoint_representations {b : ℝ} (hb : 0 ≤ b) (hu : b < 1/45) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
      ∃ T : Finset ℕ, (X:ℝ)^b ≤ T.card ∧
        Family X T := by
  apply Filter.eventually_atTop.1
  filter_upwards [plentiful (by linarith : b + 44/45 < 1) 18,
    eventually_gt_atTop 1] with X h hx
  intro he
  obtain ⟨T,ht,hs,hpack⟩ := packing hx
  refine ⟨T,?_,family_of_core hx ht hs⟩
  · have h1 : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx.le
    have hB := Real.one_le_rpow h1 hb
    have hS : 1 ≤ scale X := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 44/45)
    have hm : (width X:ℝ) ≤ scale X := Nat.floor_le (by linarith)
    have hcount := h he
    rw [Real.rpow_add (by positivity)] at hcount
    have hpacked := Nat.cast_le (α := ℝ) |>.mpr hpack
    push_cast at hpacked
    by_contra! hsmall
    have h₁ := mul_le_mul hsmall.le (show (width X:ℝ) + 1 ≤ 2 * scale X by linarith)
      (by positivity) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hB (show 0 ≤ scale X by linarith)
    change 18 * ((X:ℝ)^b * scale X) ≤ _ at hcount
    linarith only [hcount,hpacked,h₁,h₂,hm,hS]

/-- The exponent 1/45 is attainable up to a cubic logarithmic loss. -/
theorem packed_log :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
      ∃ T : Finset ℕ, c * (X:ℝ)^(1/45:ℝ) / (Real.log X)^3 ≤ T.card ∧ Family X T := by
  obtain ⟨c,hc,hlog⟩ := log_bound
  refine ⟨c/28,by positivity,Filter.eventually_atTop.1 ?_⟩
  filter_upwards [plentiful (by norm_num : (44/45:ℝ) < 1) 6, hlog,
    eventually_gt_atTop 1] with X h h' hx
  intro he
  obtain ⟨T,ht,hs,hpack⟩ := packing hx
  refine ⟨T,?_,family_of_core hx ht hs⟩
  have hS : 1 ≤ scale X := Real.one_le_rpow (Nat.one_le_cast.mpr hx.le)
    (by norm_num : (0:ℝ) ≤ 44/45)
  have hm : (width X:ℝ) ≤ scale X := Nat.floor_le (by linarith)
  have hpacked := Nat.cast_le (α := ℝ) |>.mpr hpack
  push_cast at hpacked
  have h₁ := mul_le_mul_of_nonneg_left (show (width X:ℝ) + 1 ≤ 2 * scale X by linarith)
    (Nat.cast_nonneg T.card : (0:ℝ) ≤ T.card)
  have h₂ : 6 * scale X ≤ ((winners X).card:ℝ) := h he
  have h₃ : c * X / (Real.log X)^3 ≤ 28 * (T.card:ℝ) * scale X := by
    linarith only [hpacked,h₁,h₂,hm,h' he]
  apply le_of_mul_le_mul_right _ (show 0 < scale X by linarith)
  calc
    _ = (c * X / (Real.log X)^3) / 28 := by
      rw [div_mul_eq_mul_div, mul_assoc (c/28), scale_id hx]
      ring
    _ ≤ _ := by linarith only [h₃]

#print axioms packed_log
#print axioms disjoint_representations
end
end Rough45
