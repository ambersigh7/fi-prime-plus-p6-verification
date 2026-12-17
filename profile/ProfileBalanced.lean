import ProfileIntervals

/- SPDX-License-Identifier: Apache-2.0
   An application with an explicit distance bound about the midpoint.
   Profile and SixCaps are the finite subproduct bounds in ProfileWin.lean. -/

open Finset Filter Conjectures.Goldbach.Ogp12SieveShift_aux
namespace Profile40

lemma half_interval (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, Even X →
      ∃ L H : ℕ, L ≤ H ∧ H ≤ X ∧ (X:ℝ) ≤ ((H:ℝ)-L) * Real.log X ^ (k+1) ∧
      ∀ p r : ℕ, X = p+r → L < p → p ≤ H → p ≤ r ∧
        ((r:ℝ)-p) * Real.log X ^ k ≤ X := by
  filter_upwards [ssLog.eventually (eventually_ge_atTop 4),eventually_ge_atTop 4]
    with X hl hx
  intro he
  change 4 ≤ Real.log X at hl
  have hl' : 0 < Real.log X := by linarith
  obtain ⟨H,hH⟩ := he
  have hH' : (X:ℝ) = H + (H:ℝ) := by exact_mod_cast hH
  let J := ⌈(X:ℝ) / Real.log X ^ (k+1)⌉₊
  have hj : J ≤ H := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by positivity),pow_succ]
    have h1 : 1 ≤ Real.log X ^ k := one_le_pow₀ (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 hl'.le
    have h3 : 2 ≤ Real.log X ^ k * Real.log X := by linarith
    linarith only [hH',mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg H)]
  refine ⟨H-J,H,by omega,by omega,?_,?_⟩
  · rw [Nat.cast_sub hj,sub_sub_cancel]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  intro p r heq hlo hhi
  refine ⟨by omega,?_⟩
  have hd : ((H-p:ℕ):ℝ) < X / Real.log (X:ℝ) ^ (k+1) :=
    Nat.lt_ceil.mp (show H-p < J by omega)
  rw [Nat.cast_sub hhi,lt_div_iff₀ (by positivity),pow_succ,← mul_assoc] at hd
  have h1 := mul_le_mul_of_nonneg_left (show 2 ≤ Real.log X by linarith)
    (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hhi : (p:ℝ) ≤ H)) (pow_nonneg hl'.le k))
  have hr : (r:ℝ) - p = 2*((H:ℝ)-p) := by
    have h' : (X:ℝ) = p + (r:ℝ) := by exact_mod_cast heq
    linarith
  rw [hr]
  linarith only [hd,h1]

/-- For each fixed k, the two summands may be forced within X/(log X)^k.
    Each tuple lists the prime, its prime coordinate and the other coordinate. -/
theorem balanced (k : ℕ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
      ∃ T : Finset (ℕ × ℕ × ℕ), X ≤ T.card ^ 41 ∧
      (∀ t ∈ T, let p := t.1; let l := t.2.1; let m := t.2.2
        ∃ r : ℕ, X = p+r ∧ p < r ∧ ((r:ℝ)-p) * Real.log X ^ k ≤ X ∧
          p.Prime ∧ l.Prime ∧ p = l^2 + m^2 ∧
          Squarefree (l*(p*r)) ∧ Squarefree r ∧ r.primeFactorsList.length ≤ 6 ∧
          (∀ q : ℕ, q.Prime → q ∣ r → X ≤ q^40) ∧ Profile X r ∧
          (r.primeFactorsList.length = 6 → SixCaps X r ∧
            ∀ q : ℕ, q.Prime → q ∣ r → q^5 < X^2)) ∧
      ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
        t.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 ∧ t.2.2 ≠ u.2.2 ∧
        Nat.Coprime (t.2.1 * (t.1 * (X-t.1))) (u.2.1 * (u.1 * (X-u.1))) := by
  obtain ⟨N,hN⟩ := in_intervals (k+1) (by norm_num : (3:ℝ)/4 ≤ 0.999)
    (by norm_num) (by norm_num : (1:ℝ)/41 < 1/40)
  apply eventually_atTop.mp
  filter_upwards [half_interval k,eventually_ge_atTop N] with X h hx
  intro he
  obtain ⟨L,H,hL,hH,hw,hclose⟩ := h he
  obtain ⟨T,hsize,ht,hd⟩ := hN X hx he L H hL hH hw ∅ (by simp only [card_empty,Nat.cast_zero]; positivity)
  refine ⟨T,?_,?_,hd⟩
  · have hpow := pow_le_pow_left₀ (by positivity) hsize 41
    rw [← Real.rpow_mul_natCast (by positivity),
      show (1/41:ℝ)*(41:ℕ)=1 by norm_num,Real.rpow_one] at hpow
    exact_mod_cast hpow
  · rintro ⟨p,l,m⟩ hmem
    obtain ⟨hp,hl,heq,hs,hlo,hhi,_,_,_,_,_,hsf,_,hpr,hfree,hc,hprof,hq,_⟩ := ht (p,l,m) hmem
    obtain ⟨hle,hgap⟩ := hclose p (X-p) hs hlo hhi
    have hlt : p < X-p := hle.lt_of_ne fun h' =>
      hp.coprime_iff_not_dvd.mp hpr (dvd_of_eq h')
    refine ⟨X-p,hs,hlt,hgap,hp,hl,heq,hsf,hfree,hc,hq,hprof,?_⟩
    intro hsix
    have hcap := six_caps (show 1 < X by have := hp.two_le; omega) (Nat.sub_le X p)
      hfree hprof hsix
    exact ⟨hcap,fun _ hq' hdiv => six_single hcap hq' hdiv hfree.ne_zero⟩

#print axioms balanced

end Profile40
