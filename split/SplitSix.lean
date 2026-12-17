import ProfileBalanced

/- SPDX-License-Identifier: Apache-2.0
   Two balanced multiplicative decompositions of the six-factor alternative.
   Here a,...,f stand for logarithms, L for log X. -/
namespace Profile40
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem partition_logs {a b c d e f L : ℝ}
    (hL : 0 < L) (ha : L ≤ 40*a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f)
    (ht : a+b+c+d+e+f < L) (hf : 5*f < 2*L) (h3 : 100*(d+e+f) < 82*L) :
    ((200*(a+b+f) < 117*L ∧ 200*(c+d+e) < 117*L) ∨
     (200*(a+f) < 117*L ∧ 200*(b+c+d+e) < 117*L) ∨
     (200*(a+c+f) < 117*L ∧ 200*(b+d+e) < 117*L) ∨
     (200*(c+f) < 117*L ∧ 200*(a+b+d+e) < 117*L) ∨
     (200*(d+e) < 117*L ∧ 200*(a+b+c+f) < 117*L) ∨
     (200*(a+d+f) < 117*L ∧ 200*(b+c+e) < 117*L)) ∧
    ((25*(a+b+f) < 16*L ∧ 25*(c+d+e) < 16*L) ∨
     (25*(a+c+f) < 16*L ∧ 25*(b+d+e) < 16*L) ∨
     (25*(a+d+f) < 16*L ∧ 25*(b+c+e) < 16*L)) := by
  constructor
  · by_cases h : 117*L ≤ 200*(a+b+f)
    · exact .inr (.inl ⟨by linarith,by linarith⟩)
    by_cases h' : 117*L ≤ 200*(c+d+e)
    · by_cases hc : 117*L ≤ 200*(a+c+f)
      · exact .inr (.inr (.inr (.inl ⟨by linarith,by linarith⟩)))
      by_cases hb : 117*L ≤ 200*(b+d+e)
      · by_cases he : 117*L ≤ 200*(a+b+c+f)
        · exact .inr (.inr (.inr (.inr (.inr ⟨by linarith,by linarith⟩))))
        exact .inr (.inr (.inr (.inr (.inl ⟨by linarith,lt_of_not_ge he⟩))))
      exact .inr (.inr (.inl ⟨lt_of_not_ge hc,lt_of_not_ge hb⟩))
    exact .inl ⟨lt_of_not_ge h,lt_of_not_ge h'⟩
  · by_cases h : 16*L ≤ 25*(c+d+e)
    · by_cases h' : 16*L ≤ 25*(b+d+e)
      · exact .inr (.inr ⟨by linarith,by linarith⟩)
      exact .inr (.inl ⟨by linarith,lt_of_not_ge h'⟩)
    exact .inl ⟨by linarith,lt_of_not_ge h⟩

def Split (X n k t lo hi : ℕ) : Prop :=
  ∃ u v : ℕ, n = u*v ∧ u.Coprime v ∧
    lo ≤ u.primeFactorsList.length ∧ u.primeFactorsList.length ≤ hi ∧
    lo ≤ v.primeFactorsList.length ∧ v.primeFactorsList.length ≤ hi ∧
    u^k < X^t ∧ v^k < X^t

private lemma of_logs {u X k t : ℕ} (_hu : 0 < u) (hx : 0 < X)
    (h : (k:ℝ)*Real.log u < (t:ℝ)*Real.log X) : u^k < X^t := by
  by_contra! hn
  have h' := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hx t)) (Nat.cast_le.mpr hn)
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at h'
  exact h.not_ge h'

private lemma of_lists {X n k t lo hi : ℕ} (hx : 0 < X) (hs : Squarefree n)
    (u v : List ℕ) (hn : n=u.prod*v.prod)
    (hu : ∀ p ∈ u, Nat.Prime p) (hv : ∀ p ∈ v, Nat.Prime p)
    (hlu : lo ≤ u.length ∧ u.length ≤ hi) (hlv : lo ≤ v.length ∧ v.length ≤ hi)
    (h : (k:ℝ)*Real.log u.prod < (t:ℝ)*Real.log X ∧
         (k:ℝ)*Real.log v.prod < (t:ℝ)*Real.log X) : Split X n k t lo hi := by
  rw [hn] at hs
  have hc := (Nat.squarefree_mul_iff.mp hs).1
  have hp' : 0 < u.prod := by exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hs.ne_zero)
  have hq' : 0 < v.prod := by exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hs.ne_zero)
  have he := (Nat.primeFactorsList_unique rfl hu).length_eq
  have hf := (Nat.primeFactorsList_unique rfl hv).length_eq
  exact ⟨_,_,hn,hc,by omega,by omega,by omega,by omega,
    of_logs hp' hx h.1,of_logs hq' hx h.2⟩

private lemma six_entries {l : List ℕ} (h : l.length=6) :
    ∃ a b c d e f, l=[a,b,c,d,e,f] := by
  match l with
  | a::b::c::d::e::f::t =>
    simp only [List.length_cons] at h
    have he : t = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨a,b,c,d,e,f,by rw [he]⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => simp at h

theorem split_six {X n : ℕ} (hx : 1 < X) (hn : n < X) (hs : Squarefree n)
    (hc : n.primeFactorsList.length = 6) (hu : SixCaps X n)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → X ≤ q^40) :
    Split X n 200 117 2 4 ∧ Split X n 25 16 3 3 := by
  obtain ⟨a,b,c,d,e,f,he⟩ := six_entries hc
  have hprod := Nat.prod_primeFactorsList hs.ne_zero
  have ho := (Nat.primeFactorsList_sorted n).pairwise
  have hnod := hs.nodup_primeFactorsList
  rw [he] at ho hprod hnod
  have hmem (q : ℕ) (h : q ∈ [a,b,c,d,e,f]) : q ∈ n.primeFactors := by
    rw [← Nat.toFinset_factors,he]
    exact List.mem_toFinset.mpr h
  have primes (q : ℕ) (h : q ∈ [a,b,c,d,e,f]) := Nat.prime_of_mem_primeFactors (hmem q h)
  have pa := primes a (by simp)
  have pb := primes b (by simp)
  have pc := primes c (by simp)
  have pd := primes d (by simp)
  have pe := primes e (by simp)
  have pf := primes f (by simp)
  simp only [List.pairwise_cons,List.forall_mem_cons] at ho
  simp only [List.nodup_cons,List.mem_cons,not_or,List.not_mem_nil,or_false] at hnod
  have hmax := six_single hu pf (Nat.dvd_of_mem_primeFactors (hmem f (by simp))) hs.ne_zero
  have hmin := hl _ pa (Nat.dvd_of_mem_primeFactors (hmem a (by simp)))
  have hcap := hu {d,e,f} (by
    intro q hq
    apply hmem
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> simp)
  have hde : d ≠ e := hnod.2.2.2.1.1
  have hdf : d ≠ f := hnod.2.2.2.1.2
  have hef : e ≠ f := hnod.2.2.2.2.1
  rw [prod_insert (by simp [hde,hdf]),prod_insert (by simp [hef]),prod_singleton,
      card_insert_of_notMem (by simp [hde,hdf]),card_insert_of_notMem (by simp [hef]),
      card_singleton,show 19+21*(1+1+1)=82 by decide] at hcap
  have h0 : 0 < X := by omega
  have ha0 := pa.pos
  have hb0 := pb.pos
  have hc0 := pc.pos
  have hd0 := pd.pos
  have he0 := pe.pos
  have hf0 := pf.pos
  have hab := Real.log_le_log (Nat.cast_pos.mpr ha0) (Nat.cast_le.mpr (ho.1.1 : a ≤ b))
  have hbc := Real.log_le_log (Nat.cast_pos.mpr hb0) (Nat.cast_le.mpr (ho.2.1.1 : b ≤ c))
  have hcd := Real.log_le_log (Nat.cast_pos.mpr hc0) (Nat.cast_le.mpr (ho.2.2.1.1 : c ≤ d))
  have hde' := Real.log_le_log (Nat.cast_pos.mpr hd0) (Nat.cast_le.mpr (ho.2.2.2.1.1 : d ≤ e))
  have hef' := Real.log_le_log (Nat.cast_pos.mpr he0) (Nat.cast_le.mpr (ho.2.2.2.2.1.1 : e ≤ f))
  have h1 := Real.log_le_log (Nat.cast_pos.mpr h0) (Nat.cast_le.mpr hmin)
  have h2 := Real.log_lt_log (Nat.cast_pos.mpr (pow_pos hf0 5)) (Nat.cast_lt.mpr hmax)
  have h3 := Real.log_lt_log (Nat.cast_pos.mpr (pow_pos (Nat.mul_pos hd0 (Nat.mul_pos he0 hf0)) 100))
    (Nat.cast_lt.mpr hcap)
  have h4 := Real.log_lt_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)) (Nat.cast_lt.mpr hn)
  rw [← hprod] at h4
  simp (disch := positivity) only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_pow,Nat.cast_mul,Real.log_pow,
    Real.log_mul] at h1 h2 h3 h4
  push_cast at h1 h2 h3
  obtain ⟨hA,hB⟩ := partition_logs (Real.log_pos (Nat.one_lt_cast.mpr hx)) h1 hab hbc hcd hde' hef'
    (by linarith only [h4]) h2 (by linarith only [h3])
  simp only [List.prod_cons,List.prod_nil,mul_one] at hprod
  constructor
  · rcases hA with h|h|h|h|h|h
    · refine of_lists h0 hs [a,b,f] [c,d,e] ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [← hprod]; simp only [List.prod_cons,List.prod_nil,mul_one]; ac_rfl
      · simp only [List.forall_mem_cons]; exact ⟨pa,pb,pf,by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨pc,pd,pe,by simp⟩
      · simp (disch := positivity) only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,
          Real.log_mul]
        push_cast
        simpa only [add_assoc] using h
    · refine of_lists h0 hs [a,f] [b,c,d,e] ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [← hprod]; simp only [List.prod_cons,List.prod_nil,mul_one]; ac_rfl
      · simp only [List.forall_mem_cons]; exact ⟨pa,pf,by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨pb,pc,pd,pe,by simp⟩
      · simp (disch := positivity) only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,
          Real.log_mul]
        push_cast
        simpa only [add_assoc] using h
    · refine of_lists h0 hs [a,c,f] [b,d,e] ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [← hprod]; simp only [List.prod_cons,List.prod_nil,mul_one]; ac_rfl
      · simp only [List.forall_mem_cons]; exact ⟨pa,pc,pf,by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨pb,pd,pe,by simp⟩
      · simp (disch := positivity) only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,
          Real.log_mul]
        push_cast
        simpa only [add_assoc] using h
    · refine of_lists h0 hs [c,f] [a,b,d,e] ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [← hprod]; simp only [List.prod_cons,List.prod_nil,mul_one]; ac_rfl
      · simp only [List.forall_mem_cons]; exact ⟨pc,pf,by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨pa,pb,pd,pe,by simp⟩
      · simp (disch := positivity) only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,
          Real.log_mul]
        push_cast
        simpa only [add_assoc] using h
    · refine of_lists h0 hs [d,e] [a,b,c,f] ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [← hprod]; simp only [List.prod_cons,List.prod_nil,mul_one]; ac_rfl
      · simp only [List.forall_mem_cons]; exact ⟨pd,pe,by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨pa,pb,pc,pf,by simp⟩
      · simp (disch := positivity) only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,
          Real.log_mul]
        push_cast
        simpa only [add_assoc] using h
    · refine of_lists h0 hs [a,d,f] [b,c,e] ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [← hprod]; simp only [List.prod_cons,List.prod_nil,mul_one]; ac_rfl
      · simp only [List.forall_mem_cons]; exact ⟨pa,pd,pf,by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨pb,pc,pe,by simp⟩
      · simp (disch := positivity) only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,
          Real.log_mul]
        push_cast
        simpa only [add_assoc] using h
  · rcases hB with h|h|h
    · refine of_lists h0 hs [a,b,f] [c,d,e] ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [← hprod]; simp only [List.prod_cons,List.prod_nil,mul_one]; ac_rfl
      · simp only [List.forall_mem_cons]; exact ⟨pa,pb,pf,by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨pc,pd,pe,by simp⟩
      · simp (disch := positivity) only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,
          Real.log_mul]
        push_cast
        simpa only [add_assoc] using h
    · refine of_lists h0 hs [a,c,f] [b,d,e] ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [← hprod]; simp only [List.prod_cons,List.prod_nil,mul_one]; ac_rfl
      · simp only [List.forall_mem_cons]; exact ⟨pa,pc,pf,by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨pb,pd,pe,by simp⟩
      · simp (disch := positivity) only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,
          Real.log_mul]
        push_cast
        simpa only [add_assoc] using h
    · refine of_lists h0 hs [a,d,f] [b,c,e] ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [← hprod]; simp only [List.prod_cons,List.prod_nil,mul_one]; ac_rfl
      · simp only [List.forall_mem_cons]; exact ⟨pa,pd,pf,by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨pb,pc,pe,by simp⟩
      · simp (disch := positivity) only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,
          Real.log_mul]
        push_cast
        simpa only [add_assoc] using h

/-- A near-balanced FI + P₅ representation or a six-prime remainder
    with two controlled factorizations. Both conclusions concern the same row. -/
theorem alternative (k : ℕ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
      ∃ T : Finset (ℕ × ℕ × ℕ), X ≤ T.card ^ 41 ∧
      (∀ t ∈ T, let p := t.1; let l := t.2.1; let m := t.2.2
        ∃ r : ℕ, X = p+r ∧ p < r ∧ ((r:ℝ)-p) * Real.log X ^ k ≤ X ∧
          p.Prime ∧ l.Prime ∧ p = l^2 + m^2 ∧
          Squarefree (l*(p*r)) ∧ Squarefree r ∧
          (∀ q : ℕ, q.Prime → q ∣ r → X ≤ q^40) ∧ Profile X r ∧
          (r.primeFactorsList.length ≤ 5 ∨
            (r.primeFactorsList.length = 6 ∧ SixCaps X r ∧
              Split X r 200 117 2 4 ∧ Split X r 25 16 3 3))) ∧
      ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
        t.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 ∧ t.2.2 ≠ u.2.2 ∧
        Nat.Coprime (t.2.1 * (t.1 * (X-t.1))) (u.2.1 * (u.1 * (X-u.1))) := by
  obtain ⟨N,h⟩ := balanced k
  refine ⟨N,?_⟩
  intro X hx he
  obtain ⟨T,hT,hr,hd⟩ := h X hx he
  refine ⟨T,hT,?_,hd⟩
  rintro ⟨p,l,m⟩ hrow
  obtain ⟨r,heq,hpr,hgap,hp,hl,hpm,hs,hf,hc,hq,hprof,h6⟩ := hr (p,l,m) hrow
  refine ⟨r,heq,hpr,hgap,hp,hl,hpm,hs,hf,hq,hprof,?_⟩
  rcases le_or_gt r.primeFactorsList.length 5 with h5|h5
  · exact .inl h5
  have hlen : r.primeFactorsList.length = 6 := by omega
  have hp2 : 2 ≤ p := hp.two_le
  change X = p+r at heq
  exact .inr ⟨hlen,(h6 hlen).1,
    split_six (by omega) (by omega) hf hlen (h6 hlen).1 hq⟩

#print axioms alternative
#print axioms partition_logs
#print axioms split_six
end Profile40
