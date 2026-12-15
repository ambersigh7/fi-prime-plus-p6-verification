import Conjectures.Goldbach.Anon12RoughEven

private theorem residue (a : ℕ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases a % 4 <;> decide

theorem independent_form :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
      ∃ (p l m : ℕ) (S : Finset ℕ),
        p.Prime ∧ l.Prime ∧ p = l^2 + m^2 ∧ p % 4 = 1 ∧
        X = p + ∏ q ∈ S, q ∧ S.card ≤ 6 ∧
        (∀ q ∈ S, Nat.Prime q ∧ X ≤ q^56) ∧
        (X % 4 = 0 → S.Nonempty) := by
  obtain ⟨N,hN⟩ := Conjectures.Goldbach.Anon12RoughEven
  refine ⟨N, ?_⟩
  intro X hX he
  obtain ⟨p,hp,⟨hp',l,m,hl,heq⟩,hr,hs,hc,hq⟩ := hN X hX he
  have hn : p ≠ 2 := by
    have ht := hl.two_le
    nlinarith
  have hmod : p % 4 = 1 := by
    obtain ⟨k,hk⟩ := hp'.odd_of_ne_two hn
    have := residue l
    have hm := residue m
    omega
  have hsum : X = p + ∏ q ∈ (X-p).primeFactors, q := by
    rw [Nat.prod_primeFactors_of_squarefree hs]
    omega
  refine ⟨p,l,m,_,hp',hl,heq,hmod,hsum,?_,?_,?_⟩
  · exact (List.toFinset_card_le _).trans hc
  · exact fun q h => ⟨(Nat.mem_primeFactors.mp h).1,hq q h⟩
  · intro hd
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.prod_empty] at hsum
    omega

#print axioms independent_form
#print axioms New.grh
#print axioms Conjectures.Goldbach.Ogp12SieveShift_aux.ss_ray
#print axioms Conjectures.Goldbach.Ogp12SieveEven_aux.seFinal

open Filter Finset Conjectures.Goldbach.Ogp12SieveEven_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped Classical

-- Recombine the intermediate estimates, without using seFinal or se_finish.
theorem check_margin :
    ∀ᶠ X : ℕ in atTop, Even X →
      5.275 * ssS (X:ℤ) * ssBase X / Real.log X ≤ ((seTarget X).card:ℝ) := by
  filter_upwards [seEarly ssVolume ssBV, seLate ssVolume ss_ray, se_nonsq ssVolume,
    seSeries, ssBase_pos ssVolume, seScale_pos ssVolume, eventually_gt_atTop (1:ℕ),
    ssLog.eventually (eventually_ge_atTop (100000 * Real.log 2))]
    with X hearly hlate hsquare hseries hbase hscale hx hlog
  intro he
  have hl : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hb := se_richert_total hx hlog
  rw [seWeight_split] at hb
  have hgood : 0.16829 * ssScale X X ≤ ((seTarget X).card:ℝ) := by
    refine le_trans ?_ (Nat.cast_le.mpr (card_le_card (seSubset X)))
    linarith only [hscale, (hearly he).1, (hearly he).2, hlate he, hsquare,
      hb, se_richert_count X]
  apply le_trans _ hgood
  rw [div_le_iff₀ hl, ssScale]
  have hpos := (ssRatio_lim (show (X:ℤ) ≠ 0 by omega)).1
  linarith only [mul_le_mul_of_nonneg_right hseries hbase.le, mul_pos hpos hbase]

#print axioms check_margin

-- Keep the unnormalised lower bound to control the exceptional remainder 1.
theorem many_choices {b : ℝ} (hb : b < 1) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, Even X →
      C * (X:ℝ)^b ≤ ((seTarget X).card:ℝ) := by
  filter_upwards [seEarly ssVolume ssBV, seLate ssVolume ss_ray, se_nonsq ssVolume,
    sePowSmall ssVolume hb C (by norm_num : (0:ℝ) < 0.16829),
    seScale_pos ssVolume, eventually_gt_atTop (1:ℕ),
    ssLog.eventually (eventually_ge_atTop (100000 * Real.log 2))]
    with X hearly hlate hsquare hsmall hscale hx hlog
  intro he
  have hp := se_richert_total hx hlog
  rw [seWeight_split] at hp
  refine hsmall.trans (le_trans ?_ (Nat.cast_le.mpr (card_le_card (seSubset X))))
  linarith only [hscale, (hearly he).1, (hearly he).2, hlate he, hsquare,
      hp, se_richert_count X]

theorem nonunit_remainder :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
      ∃ p l m r : ℕ, p.Prime ∧ l.Prime ∧ p = l^2 + m^2 ∧ X = p + r ∧
        1 < r ∧ Squarefree r ∧ r.primeFactorsList.length ≤ 6 ∧
        ∀ q : ℕ, q.Prime → q ∣ r → X ≤ q^56 := by
  apply Filter.eventually_atTop.1
  filter_upwards [many_choices (by norm_num : (0:ℝ) < 1) 2] with X h
  intro he
  have hcard : 1 < (seTarget X).card := by
    have ht := h he
    rw [Real.rpow_zero, mul_one] at ht
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) ht)
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
  have hex : ∃ p ∈ seTarget X, p ≠ X-1 := by
    by_cases h : a = X-1
    · exact ⟨b,hb,fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨p,hp,hne⟩ := hex
  unfold seTarget at hp
  obtain ⟨_,hpp,⟨l,m,hl,heq⟩,hr,hs,hc,hq⟩ := Finset.mem_filter.mp hp
  unfold seN at hr hs hc hq
  refine ⟨p,l,m,X-p,hpp,hl,heq,by omega,by omega,hs,hc,?_⟩
  exact fun q hprime hd => hq q (Nat.mem_primeFactors.mpr ⟨hprime,hd,hr.ne'⟩)

#print axioms many_choices
#print axioms nonunit_remainder
