import WindowMass239

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Ogp12SieveShift/{SsPBound,SsPFixed,SsALift} and
   Ogp12SieveEven/SePFixed in OurGoldbachProofs/fi-prime-plus-p6,
   a12943ee69820f720a0f977bab0fc35298652552. The switched set is now
   the difference of two balls. We apply both discrepancy estimates
   before applying the Selberg upper bound. -/
namespace Rough239.Window
open Conjectures.Goldbach
open Ogp12SieveEven_aux Ogp12SieveShift_aux Ogp12ErdosTotal_aux
open GaussianChen Filter Topology Finset SComp
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {k : ℕ} (W : Window k)

def ann (X q : ℕ) (c : ℤ) := ssPrimeB (W.hi X) q c \ ssPrimeB (W.lo X) q c

lemma ann_count (X q m : ℕ) (z : ℝ) (c : ℤ) :
    ssSelbergCount (W.ann X q c) (fun w => Real.log (gnorm w : ℝ)) (ssBad z c) m =
      ssSelbergCount (ssPrimeB (W.hi X) q c) (fun w => Real.log (gnorm w : ℝ)) (ssBad z c) m -
      ssSelbergCount (ssPrimeB (W.lo X) q c) (fun w => Real.log (gnorm w : ℝ)) (ssBad z c) m := by
  have h : ssPrimeB (W.lo X) q c ⊆ ssPrimeB (W.hi X) q c := by
    intro w hw
    obtain ⟨hp,hq⟩ := mem_filter.mp hw
    obtain ⟨ha,hb⟩ := mem_gPrimeBall.mp hp
    exact mem_filter.mpr ⟨mem_gPrimeBall.mpr ⟨ha,hb.trans (W.ordered X)⟩,hq⟩
  let f (w) := ∀ p ∈ m.primeFactors, ssBad z c w p
  have hf : (W.ann X q c).filter f =
      (ssPrimeB (W.hi X) q c).filter f \ (ssPrimeB (W.lo X) q c).filter f := by
    ext w
    rw [ann,mem_filter,Finset.mem_sdiff,Finset.mem_sdiff,mem_filter,mem_filter]
    tauto
  unfold ssSelbergCount
  rw [hf]
  exact sum_sdiff_eq_sub (filter_subset_filter _ h)

lemma lo_top : Tendsto W.lo atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [W.wide,(ssPower (by norm_num : (0:ℝ) < 1/2)).eventually
    (eventually_ge_atTop (n:ℝ))] with X hw h
  rw [← Real.sqrt_eq_rpow] at h
  exact_mod_cast h.trans hw.1

lemma hi_top : Tendsto W.hi atTop atTop :=
  tendsto_atTop_mono W.ordered W.lo_top

lemma ray (hray : SsRay) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ q m : ℕ, q.Prime → Squarefree m → ¬ q ∣ m → q*m ≤ W.lo X →
      ∀ (z : ℝ) (c : ℤ), Even c → ¬ (q:ℤ) ∣ c →
      |ssSelbergCount (W.ann X q c) (fun w => Real.log (gnorm w : ℝ)) (ssBad z c) m -
        (4*W.theta X*((1-ssH0 q)*ssG c q)) * (∏ p ∈ m.primeFactors, ssRisk z c p)| ≤
          (3:ℝ)^(m.primeFactors.card+1)*(X:ℝ)^(1/2+ε) := by
  have hr := ssCountRay hray (ε/2) (by positivity)
  filter_upwards [W.lo_top.eventually hr,W.hi_top.eventually hr,eventually_gt_atTop 0,
    (ssPower (by positivity : 0 < ε/2)).eventually (eventually_ge_atTop 2)] with X hl hh hx h2
  intro q m hq hm hqm hX z c hc hqc
  have h1 := hl q m hq hm hqm hX z c hc hqc
  have h3 := hh q m hq hm hqm (hX.trans (W.ordered X)) z c hc hqc
  have hsum :
      (3:ℝ)^(m.primeFactors.card+1)*(W.hi X:ℝ)^(1/2+ε/2) +
      (3:ℝ)^(m.primeFactors.card+1)*(W.lo X:ℝ)^(1/2+ε/2) ≤
      (3:ℝ)^(m.primeFactors.card+1)*(X:ℝ)^(1/2+ε) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm' (n : ℕ) (hn : n ≤ X) := Real.rpow_le_rpow (Nat.cast_nonneg n)
      (Nat.cast_le.mpr hn : (n:ℝ) ≤ X) (show 0 ≤ 1/2+ε/2 by positivity)
    refine (add_le_add (hm' _ (W.bounded X)) (hm' _ ((W.ordered X).trans (W.bounded X)))).trans ?_
    rw [← two_mul,show 1/2+ε = ε/2+(1/2+ε/2) by ring]
    conv_rhs => rw [Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [W.ann_count,theta]
  rw [abs_le] at h1 h3 ⊢
  constructor <;> linarith only [h1.1,h1.2,h3.1,h3.2,hsum]


-- Adapted from SsPBound.lean
def annMass (X q : ℕ) (c : ℤ) := 4 * W.theta X * ((1-ssH0 q)*ssG c q)

def annMain (X q U : ℕ) (c : ℤ) (z : ℝ) :=
  W.annMass X q c * (∏ p ∈ U.primesLE.erase q, (1-ssRisk z c p)) /
    (cut c z U * (∏ p ∈ U.primesLE, (1-1/(p:ℝ))))

variable {X q U : ℕ} {c : ℤ} {z : ℝ}

lemma annMass_nonneg (hq : q.Prime) : 0 ≤ W.annMass X q c :=
  mul_nonneg (mul_nonneg (by norm_num) (W.theta_nn X))
    (mul_nonneg (sub_nonneg.mpr (ssH0_mem hq).2.le) (ssG_mem c hq).1)

-- Adapted from SsPBound.lean
lemma ann_compare (hq : q.Prime) (hqz : z ≤ q) (hz : z ≤ (U:ℝ)+1)
    (hcut : 0 < cut c z U) :
    W.annMain X q U c z ≤
      4*W.theta X*ssG c q*ssV c z*ssHprod U / cut c z U := by
  have hp : 0 < ∏ p ∈ U.primesLE, (1-1/(p:ℝ)) :=
    prod_pos (fun p hp => sub_pos.mpr (basic_mem (Nat.prime_of_mem_primesLE hp)).2)
  have hnn : 0 ≤ 4*W.theta X*ssG c q :=
    mul_nonneg (mul_nonneg (by norm_num) (W.theta_nn X)) (ssG_mem c hq).1
  have hr : (∏ p ∈ U.primesLE, (1-ssRisk z c p)) =
      (∏ p ∈ U.primesLE, (1-ssH0 p)) * ssV c z := by
    rw [← gate_prod c hz,← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    unfold ssRisk
    ring
  have he := mul_le_mul_of_nonneg_left (risk_remove (U:=U) (c:=c) hq hqz) hnn
  rw [hr] at he
  unfold annMain annMass ssHprod
  rw [prod_div_distrib]
  field_simp
  linarith only [he]

-- Adapted from SsPFixed.lean
lemma sift_ann (hray : SsRay) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q.Prime → ∀ U : ℕ, 1 ≤ U → (U:ℝ) ≤ (X:ℝ)^(0.30:ℝ) →
      q*U^2 ≤ W.lo X → ∀ c : ℤ, Even c → ¬ (q:ℤ) ∣ c → ∀ z : ℝ, 0 < cut c z U →
      ssSelbergSift (W.ann X q c) (fun w => Real.log (gnorm w : ℝ)) (ssBad z c)
        (U.primesLE.erase q) ≤
      W.annMain X q U c z + (X:ℝ)^(1/2+2*ε)*U^2 := by
  filter_upwards [W.ray hray ε he,ss_errors ε he] with X hr herr
  intro q hq U hu hu' hqU c hc hqc z hcut
  let A := U.primesLE.erase q
  have hs : ∀ p ∈ U.primesLE, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primesLE hp
  have ha : A ⊆ U.primesLE := erase_subset _ _
  have hA : ∀ p ∈ A, Nat.Prime p := fun p hp => hs p (ha hp)
  have hg : ∀ p ∈ U.primesLE, ssGate z c p ∈ Set.Icc (0:ℝ) 1 :=
    fun p hp => ⟨(ssGate_mem z c (hs p hp)).1,(ssGate_mem z c (hs p hp)).2.le⟩
  have hn : ∀ w ∈ W.ann X q c, 0 ≤ Real.log (gnorm w : ℝ) := by
    intro w hw
    have ht := gnorm_prime_ge_two (mem_gPrimeBall.mp (mem_filter.mp (mem_sdiff.mp hw).1).1).1
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ gnorm w))
  apply le_trans _ (add_le_add_right (herr A hA U hu') (W.annMain X q U c z))
  apply ssSelbergShift hs (fun p hp hp' => Nat.mem_primesLE.mpr ⟨hp',hp⟩) hu (ssRisk z c)
    A ha (fun p hp => ssRisk_mem z c (hA p hp)) (ssGate z c) hg
    (fun _ _ => le_rfl) hcut (W.ann X q c) _ hn (ssBad z c)
    (W.annMass X q c) (W.annMass_nonneg hq)
  intro m hm
  have hqm : ¬ q ∣ m := by
    intro h
    have hf := Nat.mem_primeFactors.mpr ⟨hq,h,(sqD hA hm).ne_zero⟩
    exact (notMem_erase q U.primesLE) (facD hA hm hf)
  exact hr q m hq (sqD hA hm) hqm
    ((Nat.mul_le_mul_left q (mem_filter.mp hm).2).trans hqU) z c hc hqc

-- Adapted from SsALift.lean
theorem ann_lift {X q : ℕ} {c : ℤ} {z : ℝ} {I A : Finset ℕ} (hx : 2 ≤ X) (hq : q.Prime)
    (hqx : (q:ℝ) ≤ (X:ℝ)^(0.30:ℝ))
    (ha : ∀ r ∈ A, r.Prime ∧ (r:ℝ) ≤ (X:ℝ)^(0.30:ℝ))
    (hi : ∀ p ∈ I, p.Prime ∧ (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
      (X:ℝ)^(0.9999:ℝ)<p ∧ (W.lo X < p ∧ p ≤ W.hi X) ∧ (q:ℤ) ∣ (p:ℤ)-c ∧
      ∀ r:ℕ, r.Prime → (r:ℝ)<z → ¬ (r:ℤ) ∣ (p:ℤ)-c) :
    4*0.9999*Real.log X*I.card ≤
      ssSelbergSift (W.ann X q c) (fun w => Real.log (gnorm w)) (ssBad z c) A := by
  let W := (W.ann X q c).filter (fun w => ∀ r ∈ A, ¬ ssBad z c w r)
  have hcard (p : ℕ) (h : p ∈ I) :
      4 ≤ (W.filter fun w => gnorm w = p).card := by
    obtain ⟨hp,⟨u,v,hu,huX,he⟩,_,hpX,hc,hrough⟩ := hi p h
    refine ss_four hp hu he _ ?_
    intro w hw hre
    have hfree (r : ℕ) (hr : r.Prime) (hrX : (r:ℝ) ≤ (X:ℝ)^(0.30:ℝ)) : ¬(r:ℤ) ∣ w.re := by
      intro hd
      have hd' : r ∣ u := by
        rcases hre with he|he
        · rwa [he, Int.natCast_dvd_natCast] at hd
        · rwa [he, Int.dvd_neg, Int.natCast_dvd_natCast] at hd
      have hur := (hu.dvd_iff_eq hr.ne_one).mp hd'
      exact (lt_of_le_of_lt hrX huX).ne (by rw [hur])
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_gPrimeBall.mpr ?_,
      hfree q hq hqx, ?_⟩, ?_⟩, ?_⟩, hw⟩
    · exact ⟨prime_of_natPrime_gnorm (by rwa [hw]), hw.le.trans hpX.2⟩
    · rw [hw]
      exact (Int.modEq_of_dvd hc).symm
    · exact fun hm => hpX.1.not_ge (hw ▸ (mem_gPrimeBall.mp (mem_filter.mp hm).1).2)
    intro r hr hbad
    rcases hbad.2 with hr'|⟨hr',hc'⟩
    · exact hfree r (ha r hr).1 (ha r hr).2 hr'
    · rw [hw] at hc'
      exact hrough r (ha r hr).1 hr' hc'.symm.dvd
  change _ ≤ ∑ w ∈ W, Real.log (gnorm w:ℝ)
  calc
    _ = ∑ _ ∈ I, 4 * (0.9999 * Real.log X) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ p ∈ I, ∑ w ∈ W with gnorm w = p, Real.log (gnorm w:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have h := hi p hp
      have hx' : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx' _) h.2.2.1.le
      rw [Real.log_rpow hx'] at hlog
      have hnn : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
      calc
        _ ≤ ((W.filter fun w => gnorm w = p).card : ℝ) * (0.9999 * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard p hp) (by positivity)
        _ = ∑ _ ∈ W.filter (fun w => gnorm w = p), (0.9999 * Real.log X) := by
          rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun w hw => by rw [(mem_filter.mp hw).2]; exact hlog
    _ ≤ _ := by
      apply Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg
      intro p _
      refine sum_nonneg fun w hw => ?_
      have hpr := (mem_gPrimeBall.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hw).1).1).1).1).1
      have hnorm := gnorm_prime_ge_two hpr
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ gnorm w))
theorem window_fixed (hray : SsRay) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ q : ℕ, q.Prime → ¬ q ∣ X → vssW X ≤ (q:ℝ) → (q:ℝ) < vssY X →
      ∀ I : Finset ℕ, (∀ p ∈ I, p.Prime ∧
        (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
        (X:ℝ)^(0.9999:ℝ)<p ∧ (W.lo X < p ∧ p ≤ W.hi X) ∧ (q:ℤ) ∣ (p:ℤ)-X ∧
        ∀ r:ℕ, r.Prime → (r:ℝ)<vssZ X → ¬ (r:ℤ) ∣ (p:ℤ)-X) →
      (I.card:ℝ) ≤ W.scale X * (ssG X q * (1.00030 / (0.42467-Real.log q/Real.log X))) +
      (X:ℝ)^(0.999995:ℝ)/q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hprod_up
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually (eventually_ge_atTop 1),
    W.raw,W.base_pos,W.theta_up,W.wide,vseCutWidth,W.sift_ann hray 0.000001 (by norm_num),
    (ssPower (show (0:ℝ)<0.1 by norm_num)).eventually (eventually_ge_atTop ((N:ℝ)+1))]
    with X hx hl hraw hbase htheta hwide hwidth hsel hn
  intro heven q hq hnq hqL hqR I hi
  let c : ℤ := X
  have hc' : Even c := (Int.even_natCast _).mpr heven
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx' : (0:ℝ) < X := by linarith
  have hlog := Real.log_pos hx1
  have hqc : ¬ (q:ℤ) ∣ c := fun hd => hnq (Int.natCast_dvd_natCast.mp hd)
  have hqX : (q:ℝ) ≤ (X:ℝ)^(0.30:ℝ) :=
    hqR.le.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (0.272:ℝ) ≤ 0.30))
  have hqz : vssZ X ≤ q :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (9/239:ℝ) ≤ 0.0786)).trans hqL
  let t := Real.log q/Real.log X
  have ht : t ∈ Set.Icc (0.0786:ℝ) 0.272 := vt_range hx1 hq hqL hqR
  obtain ⟨htL,htR,hgap⟩ := vwidth_bounds ht
  let U := ⌊(X:ℝ)^(width t)⌋₊
  have hu : (U:ℝ) ≤ (X:ℝ)^(width t) := Nat.floor_le (by positivity)
  have hu' : (X:ℝ)^(width t) < (U:ℝ)+1 := Nat.lt_floor_add_one _
  have hux := hu.trans (Real.rpow_le_rpow_of_exponent_le hx1.le htR)
  have hnu : (N:ℝ) + 1 ≤ (U:ℝ) := by
    have e : (N:ℝ)+1 ≤ (X:ℝ)^(width t) :=
      hn.trans (Real.rpow_le_rpow_of_exponent_le hx1.le htL)
    exact_mod_cast (Nat.le_floor (show ((N+1:ℕ):ℝ) ≤ (X:ℝ)^(width t) by simpa using e))
  have hnu' : N+1 ≤ U := by exact_mod_cast hnu
  have hu1 : 1 ≤ U := by omega
  have hp := hN U (by omega)
  have he := size_width hx1 hq (t:=t) rfl hu
  have hqU : q*U^2 ≤ W.lo X := by
    have h₁ : (q:ℝ)*U^2 ≤ (W.lo X:ℝ) := he.trans (le_trans (by
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (0.49999:ℝ) ≤ 1/2)) (by rw [← Real.sqrt_eq_rpow]; exact hwide.1))
    exact_mod_cast h₁
  obtain ⟨hzu,hcut,hcut'⟩ := hwidth c t ht U hu'
  have hA : ∀ r ∈ U.primesLE.erase q, r.Prime ∧ (r:ℝ) ≤ (X:ℝ)^(0.30:ℝ) := by
    intro r hr
    have hr' := (mem_erase.mp hr).2
    exact ⟨Nat.prime_of_mem_primesLE hr',
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hr')).trans hux⟩
  have hmain := W.ann_compare (X:=X) hq hqz hzu hcut
  have hscale := scale_compare hlog (ssV_pos c (vssZ X)).le (ssG_mem c hq).1
    (show 0 < psi 1 * (Real.pi / 4) by have := psi_one.1; positivity)
    hbase.le (W.theta_nn X) (show 0 < vgap t by linarith) hcut htheta
    (by linarith only [hraw]) hcut' (ssHprod U) hp
  apply le_of_mul_le_mul_left _ (show 0 < 4*0.9999*Real.log X by positivity)
  rw [mul_add]
  refine le_trans (W.ann_lift hx hq hqX hA hi) ?_
  apply le_trans (hsel q hq U hu1 hux hqU c hc' hqc (vssZ X) hcut)
  exact add_le_add (hmain.trans hscale) (error_width hx1 hq hl he)


end
end Rough239.Window
