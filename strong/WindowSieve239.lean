import WindowSwitch239

/- SPDX-License-Identifier: Apache-2.0
   Windowed version of the even sieve, adapted from the files indicated
   below via Rough239.lean. The main terms and progressions are differences
   at the two endpoints. Both errors use the common ambient bound X. -/
namespace Rough239.Window
open Conjectures.Goldbach
open Ogp12SieveEven_aux Ogp12SieveShift_aux Ogp12ErdosTotal_aux
open GaussianChen Filter Topology Finset
open Ogp12FiPrimes_aux (primeIntegral primeMass primeErr primeMain prime_weighted)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {k : ℕ} (W : Window k)

def seq (X : ℕ) := (seA X).filter fun p => W.lo X < p ∧ p ≤ W.hi X

def err (X d : ℕ) :=
  |(((W.seq X).filter (fun p => d ∣ seN X p)).card : ℝ) -
    W.base X * law (ssRes X d) d|

def tail (X : ℕ) (D : ℝ) :=
  ∑ d ∈ Icc 1 ⌊D⌋₊, tau d * W.err X d

lemma seq_mem {X p : ℕ} (hp : p ∈ W.seq X) : p ∈ seA X := (mem_filter.mp hp).1

lemma count_eq {X d : ℕ} (hx : 2 < X) (he : Even X) (hd : 0 < d) :
    ((W.seq X).filter fun p => d ∣ seN X p) =
    ssRaw (W.hi X) d (ssRes X d) \ ssRaw (W.lo X) d (ssRes X d) := by
  ext p
  rw [seq,filter_filter,mem_filter,Finset.mem_sdiff,ssRaw_mem,ssRaw_mem]
  constructor
  · rintro ⟨ha,⟨h1,h2⟩,hb⟩
    obtain ⟨_,h3,h4,_⟩ := seA_mem.mp ha
    exact ⟨⟨h2,h3,h4,(seN_dvd ha hd).mp hb⟩,fun h => h1.not_ge h.1⟩
  · rintro ⟨⟨ht,hp,hr,hm⟩,hl⟩
    have hA : p ∈ (seA X).filter fun p => d ∣ seN X p := by
      rw [seCount_eq hx he hd]
      exact ssRaw_mem.mpr ⟨ht.trans (W.bounded X),hp,hr,hm⟩
    exact ⟨(mem_filter.mp hA).1,⟨lt_of_not_ge fun h => hl ⟨h,hp,hr,hm⟩,ht⟩,(mem_filter.mp hA).2⟩

lemma err_bound {X d : ℕ} (hx : 2 < X) (he : Even X) (hd : 0 < d) :
    W.err X d ≤ primeErr (W.hi X) d (ssRes X d) + primeErr (W.lo X) d (ssRes X d) := by
  have hsub : ssRaw (W.lo X) d (ssRes X d) ⊆ ssRaw (W.hi X) d (ssRes X d) := by
    intro p hp
    obtain ⟨ha,hb⟩ := ssRaw_mem.mp hp
    exact ssRaw_mem.mpr ⟨ha.trans (W.ordered X),hb⟩
  have hB : W.base X * law (ssRes X d) d =
      primeMain (W.hi X) d (ssRes X d) - primeMain (W.lo X) d (ssRes X d) := by
    change psi 1 * (primeIntegral (W.hi X) - primeIntegral (W.lo X)) * (density d (ssRes X d) / psi 1) =
      density d (ssRes X d) * primeIntegral (W.hi X) - density d (ssRes X d) * primeIntegral (W.lo X)
    have h := psi_one.1
    field_simp
  rw [err,W.count_eq hx he hd,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),hB]
  change |primeMass (W.hi X) d (ssRes X d) - primeMass (W.lo X) d (ssRes X d) - _| ≤ _
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

lemma tail_small {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/8) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Even X → W.tail X ((X:ℝ)^θ) ≤ ε * W.scale X := by
  obtain ⟨K,N,hK,h⟩ := prime_weighted hθ hθ' (↑(k+4:ℕ)) 1
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop N),
    W.budget_le (K+K) he,eventually_gt_atTop 2] with X hx hsum hx'
  intro hev
  have hh (n : ℕ) (hn : n ≤ X) :
      (∑ d ∈ Icc 1 ⌊(X:ℝ)^θ⌋₊, tau d * primeErr n d (ssRes X d)) ≤ K * budget k X := by
    have hg := h X hx (ssRes X) (fun _ => n) (fun _ _ => ⟨by positivity,Nat.cast_le.mpr hn⟩)
    simp only [Real.rpow_natCast,Real.rpow_one] at hg
    rw [budget,← mul_div_assoc]
    exact hg
  refine le_trans ?_ hsum
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hh _ (W.bounded X)) (hh _ ((W.ordered X).trans (W.bounded X))))
  rw [← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (W.err_bound hx' hev (mem_Icc.mp hd).1) (ssTau_nn d)


-- SeRough

def rough (X : ℕ) :=
  (W.seq X).filter fun p => ∀ q ∈ ssPr (vssZ X), ¬q ∣ seN X p

lemma rough_mem {X p : ℕ} : p ∈ W.rough X ↔ p ∈ W.seq X ∧
    ∀ q ∈ (seN X p).primeFactors, vssZ X ≤ (q:ℝ) := by
  rw [rough,mem_filter]
  refine and_congr_right fun hp => ?_
  constructor
  · intro h q hq
    exact le_of_not_gt fun hl => h q (mem_ssPr.mpr ⟨Nat.prime_of_mem_primeFactors hq,hl⟩)
      (Nat.dvd_of_mem_primeFactors hq)
  · intro h q hq hd
    obtain ⟨h1,h2⟩ := mem_ssPr.mp hq
    exact h2.not_ge (h q (Nat.mem_primeFactors.mpr ⟨h1,hd,(seN_pos (W.seq_mem hp)).ne'⟩))

lemma block_rough {X p : ℕ} (hp : p ∈ W.rough X) :
    (ssBlock X (9/239) 0.272).filter (fun q => q ∣ seN X p) =
      (seN X p).primeFactors.filter (fun q : ℕ => (q:ℝ) < vssY X) := by
  ext q
  rw [mem_filter,mem_filter,ssBlock_mem]
  constructor
  · rintro ⟨⟨hq,_,hu⟩,hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,(seN_pos (W.seq_mem (W.rough_mem.mp hp).1)).ne'⟩,hu⟩
  · rintro ⟨hh,hu⟩
    exact ⟨⟨Nat.prime_of_mem_primeFactors hh,(W.rough_mem.mp hp).2 q hh,hu⟩,
      Nat.dvd_of_mem_primeFactors hh⟩

-- Adapted from SeLinear.lean
def errQ (X q : ℕ) (D : ℝ) :=
  ∑ m ∈ Icc 1 ⌊D⌋₊ with q ∣ m, W.err X m

lemma errQ_sum (X : ℕ) (D : ℝ) (S : Finset ℕ) :
    (∑ q ∈ S, W.errQ X q D) ≤ W.tail X D := by
  unfold errQ tail
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have hsub : (S.filter fun q => q ∣ m) ⊆ m.divisors := fun q hq =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, (show 0 < m from (mem_Icc.mp hm).1).ne'⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (abs_nonneg _)

lemma errQ_nn (X q : ℕ) (D : ℝ) : 0 ≤ W.errQ X q D :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma r_le (X : ℕ) (he : Even (X:ℤ)) (D : ℝ) :
    ssR (W.seq X) (fun _ => 1) (seN X) (ssG X) (ssPr (vssZ X)) (W.base X) D ≤ W.tail X D := by
  unfold ssR tail
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun d : ℕ => Squarefree d ∧ d.primeFactors ⊆ ssPr (vssZ X)) (Icc 1 ⌊D⌋₊)) (fun d _ _ =>
    mul_nonneg (ssTau_nn d) (abs_nonneg _)))
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hm,hs,_⟩ := mem_filter.mp hd
  rw [ssG_prod he hs, sum_const, nsmul_eq_mul, mul_one]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_tau (mem_Icc.mp hm).1)

-- Adapted from SeLinear.lean
set_option maxHeartbeats 600000 in
lemma r_q (X : ℕ) (he : Even (X:ℤ)) (D : ℝ) {q : ℕ} (hq : q.Prime)
    (hz : vssZ X ≤ (q:ℝ)) :
    ssR (seFiber X (W.seq X) q) (fun _ => 1) (seN X) (ssG X) (ssPr (vssZ X))
      (W.base X * ssG X q) (D / q) ≤ W.errQ X q D := by
  let S := (Icc 1 ⌊D/q⌋₊).filter (fun d : ℕ => Squarefree d ∧ d.primeFactors ⊆ ssPr (vssZ X))
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hsub : S.image (fun d => q*d) ⊆ (Icc 1 ⌊D⌋₊).filter (fun m => q ∣ m) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hle : (d:ℝ) ≤ D/q := (Nat.le_floor_iff' (by omega : d ≠ 0)).mp hd2
    rw [le_div_iff₀ hq0, mul_comm] at hle
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq.pos hd1,
      Nat.le_floor (by push_cast; exact hle)⟩,dvd_mul_right _ _⟩
  unfold errQ
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]
  refine sum_le_sum fun d hd => le_of_eq ?_
  obtain ⟨hm,hs,hss⟩ := mem_filter.mp hd
  have hcop : q.Coprime d := hq.coprime_iff_not_dvd.mpr fun h =>
    hz.not_gt (mem_ssPr.mp (hss (Nat.mem_primeFactors.mpr ⟨hq,h,hs.ne_zero⟩))).2
  have heq : ((seFiber X (W.seq X) q).filter (fun p => d ∣ seN X p)) =
      ((W.seq X).filter (fun p => q*d ∣ seN X p)) := by
    ext p
    simp only [seFiber,mem_filter]
    exact ⟨fun ⟨⟨h1,h2⟩,h3⟩ => ⟨h1,hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩,fun ⟨h1,h2⟩ =>
      ⟨⟨h1,(dvd_mul_right _ _).trans h2⟩,(dvd_mul_left _ _).trans h2⟩⟩
  have hs' := (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree,hs⟩
  have hprod : (∏ p ∈ (q*d).primeFactors, ssG X p) = ssG X q * ∏ p ∈ d.primeFactors, ssG X p := by
    rw [Nat.primeFactors_mul hq.ne_zero hs.ne_zero,hq.primeFactors, singleton_union, prod_insert]
    intro h
    exact (hq.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
  rw [heq, sum_const, nsmul_eq_mul, mul_one, err, ← ssG_prod he hs', hprod, mul_assoc]

lemma linear :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ℕ) (D : ℝ), Even X → 2 ≤ vssZ X → 0 < W.base X →
      vssZ X ≤ D →
      W.scale X * (sievef (Real.log D / Real.log (vssZ X)) -
        ssAErr D C * sieveHMinus (Real.log D / Real.log (vssZ X))) -
        W.tail X D ≤ (W.rough X).card ∧
      ∀ q : ℕ, q.Prime → vssZ X ≤ (q:ℝ) → vssZ X ≤ D/q →
      ((seFiber X (W.rough X) q).card:ℝ) ≤
        W.scale X * ssG X q * (sieveF (Real.log (D/q) / Real.log (vssZ X)) +
          ssAErr (D/q) C * sieveHPlus (Real.log (D/q) / Real.log (vssZ X))) +
        W.errQ X q D := by
  obtain ⟨C,hC,h⟩ := ss_linear_sieve seMert seMert_ge
  refine ⟨C,hC,?_⟩
  intro X D hev hz hb hd
  have he : Even (X:ℤ) := by exact_mod_cast hev
  have hp (p) (hp : p ∈ ssPr (vssZ X)) : Nat.Prime p ∧ (p:ℝ) ≤ vssZ X :=
    ⟨(mem_ssPr.mp hp).1,(mem_ssPr.mp hp).2.le⟩
  have hg (p) (hh : p ∈ ssPr (vssZ X)) := ssG_mem X (hp p hh).1
  have hm := seMert_bound X (P := ssPr (vssZ X)) (fun p hh => (hp p hh).1)
  constructor
  · have h1 := (h (W.seq X) (fun _ => 1) (seN X) (ssG X) (ssPr (vssZ X))
        (W.base X) D (vssZ X) (by intros; norm_num) hb.le hz hd hp hg hm).2
    rw [sum_const, nsmul_eq_mul, mul_one] at h1
    exact (sub_le_sub le_rfl (W.r_le X he D)).trans h1
  intro q hq hqz hqd
  have h2 := (h (seFiber X (W.seq X) q) (fun _ => 1) (seN X) (ssG X) (ssPr (vssZ X))
      (W.base X * ssG X q) (D/q) (vssZ X) (by intros; norm_num)
      (mul_nonneg hb.le (ssG_mem X hq).1) hz hqd hp hg hm).1
  have hh : ((seFiber X (W.seq X) q).filter (fun p => ∀ r ∈ ssPr (vssZ X), ¬r ∣ seN X p)) =
      seFiber X (W.rough X) q := by
    ext p
    simp only [seFiber, rough, mem_filter]
    tauto
  rw [hh, sum_const, nsmul_eq_mul, mul_one, mul_right_comm (W.base X) (ssG X q)] at h2
  exact h2.trans (add_le_add le_rfl (W.r_q X he D hq hqz))

-- SeEarly

set_option maxHeartbeats 700000 in
lemma earlyQ {X q : ℕ} {θ C : ℝ} (hx : 1 < X) (ht : 0.124 ≤ θ)
    (hs : 0 < W.scale X)
    (hf : ∀ t ∈ Set.Icc (9/239:ℝ) 0.0786,
      sieveF ((θ-t)*(239/9)) ≤ sieveF ((1/8-t)*(239/9)) + 0.00001)
    (he : ∀ D : ℝ, vssZ X ≤ D →
      ssAErr D C * sieveHPlus (Real.log D / Real.log (vssZ X)) ≤ 0.00001)
    (hq : q ∈ ssBlock X (9/239) 0.0786)
    (hl : ((seFiber X (W.rough X) q).card:ℝ) ≤
      W.scale X * ssG X q * (sieveF (Real.log ((X:ℝ)^θ/q) / Real.log (vssZ X)) +
      ssAErr ((X:ℝ)^θ/q) C * sieveHPlus (Real.log ((X:ℝ)^θ/q) / Real.log (vssZ X))) +
      W.errQ X q ((X:ℝ)^θ)) :
    vssWeight X q * (seFiber X (W.rough X) q).card ≤
      W.scale X * (ssG X q * (vssWeight X q *
      (sieveF ((1/8 - ssT X q)*(239/9)) + 0.00002))) + W.errQ X q ((X:ℝ)^θ) := by
  obtain ⟨h1,h2⟩ := vssWeight_mem hx hq (by norm_num) (by norm_num)
  have hh := ssT_range hx hq
  have hp := (ssBlock_mem.mp hq).1
  have he' := he _ (vssLevelQ hx ht hq)
  rw [vssLogRatioQ hx hp] at hl he'
  have hb := hf (ssT X q) ⟨hh.1,hh.2.le⟩
  have hm := mul_le_mul_of_nonneg_left hl h1
  rw [mul_add] at hm
  refine hm.trans (add_le_add ?_ (mul_le_of_le_one_left (W.errQ_nn _ _ _) h2))
  rw [← mul_assoc (W.scale X), ← mul_assoc (W.scale X * ssG X q)]
  rw [← mul_assoc, mul_comm (vssWeight X q)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hb,he'])
    (mul_nonneg (mul_nonneg hs.le (ssG_mem X hp).1) h1)

set_option maxHeartbeats 1000000 in
lemma early :
    ∀ᶠ X : ℕ in atTop, Even X →
      0.90276 * W.scale X ≤ ((W.rough X).card:ℝ) ∧
      vsePenalty X (W.rough X) (9/239) 0.0786 ≤ 1.15663 * W.scale X := by
  obtain ⟨θ,ht,hu,hf,hF⟩ := vssChoose
  obtain ⟨C,hC,hlin⟩ := W.linear
  have hθ : 0 ≤ θ := by linarith
  filter_upwards [eventually_gt_atTop 1,vssZ_top.eventually (eventually_ge_atTop 2),
    W.base_pos,W.scale_pos,vssLevelTiny C hC,
    W.tail_small hθ hu (by norm_num : (0:ℝ) < 0.00002),early_sum]
    with X hx hz hbase hs htiny herr hsum
  intro he
  specialize herr he
  have hd : vssZ X ≤ (X:ℝ)^θ := Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hx.le) (by linarith : (9/239:ℝ) ≤ θ)
  obtain ⟨hl,hr⟩ := hlin X _ he hz hbase hd
  constructor
  · have hL := (htiny _ hd).2
    rw [vssLogRatio hx] at hl hL
    unfold ssAErr at hl
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub hf hL) hs.le
    linarith only [hl,hh,herr,hs]
  · have hq (q) (hq : q ∈ ssBlock X (9/239) 0.0786) := W.earlyQ hx ht hs hF
      (fun D hD => (htiny D hD).1) hq
      (hr q (ssBlock_mem.mp hq).1 (ssBlock_mem.mp hq).2.1 (vssLevelQ hx ht hq))
    unfold vsePenalty
    refine le_trans (sum_le_sum hq) ?_
    rw [sum_add_distrib, ← mul_sum]
    have hE := (W.errQ_sum X ((X:ℝ)^θ) (ssBlock X (9/239) 0.0786)).trans herr
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum hs.le) hE) ?_
    linarith

-- SeOmit

def clean (X : ℕ) := W.rough X \ ssLow X

lemma clean_mem {X p : ℕ} (hp : p ∈ W.clean X) :
    p.Prime ∧ (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
    (X:ℝ)^(0.9999:ℝ)<p ∧ (W.lo X < p ∧ p ≤ W.hi X) := by
  obtain ⟨hr,hl⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hb,hpr,⟨u,v,hu,he⟩,_⟩ := seA_mem.mp (W.seq_mem (W.rough_mem.mp hr).1)
  refine ⟨hpr,⟨u,v,hu,?_,he⟩,?_,(mem_filter.mp (W.rough_mem.mp hr).1).2⟩
  · by_contra! hle
    have hv : (v:ℝ) ≤ Real.sqrt X :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast
        (show v^2 ≤ X by omega))
    exact hl (mem_union.mpr (Or.inr (mem_image.mpr
      ⟨(u,v),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv))⟩,he.symm⟩)))
  · by_contra! hle
    exact hl (mem_union.mpr (Or.inl (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)))))

lemma split (X : ℕ) :
    vsePenalty X (W.rough X) 0.0786 0.272 =
    vsePenalty X (W.clean X) 0.0786 0.272 +
      vsePenalty X (W.rough X ∩ ssLow X) 0.0786 0.272 := by
  simp only [vseSwap, clean]
  rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]

set_option maxHeartbeats 600000 in
lemma low_small :
    ∀ᶠ X : ℕ in atTop, vsePenalty X (W.rough X ∩ ssLow X) 0.0786 0.272 ≤
      0.00004 * W.scale X := by
  obtain ⟨C,hC,hh⟩ := divisor_count_le_rpow (show (0 : ℝ) < 0.00005 by norm_num)
  filter_upwards [eventually_gt_atTop 1,
    W.small (b:=0.99995) (by norm_num) (6*C*2^(0.00005:ℝ))
      (by norm_num : (0:ℝ) < 0.00004)] with X hx hs
  have hx0 : (0:ℝ) < X := by positivity
  rw [vseSwap]
  let B := W.rough X ∩ ssLow X
  calc
    _ ≤ ∑ _p ∈ B, C * (2*(X:ℝ))^(0.00005:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have ha := (W.rough_mem.mp (mem_inter.mp hp).1).1
      have hn := seN_pos (W.seq_mem ha)
      have ht : (seN X p:ℝ) ≤ 2*(X:ℝ) := by
        exact_mod_cast (show seN X p ≤ 2*X by have := seN_le (W.seq_mem ha); omega)
      have hsub : ((ssBlock X 0.0786 0.272).filter (fun q => q ∣ seN X p)) ⊆ (seN X p).divisors :=
        fun q hq => Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,hn.ne'⟩
      have h1 := hh (seN X p) hn
      calc
        _ ≤ ∑ _q ∈ (ssBlock X 0.0786 0.272).filter (fun q => q ∣ seN X p), (1:ℝ) :=
          sum_le_sum fun q hq => (vssWeight_mem hx (mem_filter.mp hq).1 (by norm_num) le_rfl).2
        _ ≤ ((seN X p).divisors.card : ℝ) := by
          rw [sum_const,nsmul_eq_mul,mul_one]
          exact Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ _ := h1.trans (by gcongr)
    _ ≤ (6*(X:ℝ)^(0.9999:ℝ)) * (C * (2*(X:ℝ))^(0.00005:ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans
        (ssLow_card hx.le)) (by positivity)
    _ ≤ _ := by
      rw [show (0.99995:ℝ) = 0.9999+0.00005 by norm_num,Real.rpow_add hx0] at hs
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0.le]
      exact le_trans (le_of_eq (by ring)) hs


-- SeALate

lemma clean_cond {X q : ℕ} :
    ∀ p ∈ seFiber X (W.clean X) q, p.Prime ∧
      (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
      (X:ℝ)^(0.9999:ℝ)<p ∧ (W.lo X < p ∧ p ≤ W.hi X) ∧ (q:ℤ) ∣ (p:ℤ)-X ∧
      ∀ r:ℕ, r.Prime → (r:ℝ)<vssZ X → ¬ (r:ℤ) ∣ (p:ℤ)-X := by
  intro p hp
  obtain ⟨h1,hd⟩ := mem_filter.mp hp
  obtain ⟨h2,h3,h4,h5⟩ := W.clean_mem h1
  have hr := (Finset.mem_sdiff.mp h1).1
  have he : (p:ℤ)-X = -(seN X p:ℤ) := by
    rw [seN_cast (W.seq_mem (W.rough_mem.mp hr).1), neg_sub]
  rw [he, Int.dvd_neg, Int.natCast_dvd_natCast]
  refine ⟨h2,h3,h4,h5,hd,?_⟩
  intro r hr' hl
  rw [Int.dvd_neg,Int.natCast_dvd_natCast]
  exact (mem_filter.mp hr).2 r (mem_ssPr.mpr ⟨hr',hl⟩)

lemma clean_empty {X q : ℕ} (hx : 1 < X) (hq : q.Prime)
    (hy : (q:ℝ) < (X:ℝ)^(0.272:ℝ)) (hd : q ∣ X) :
    seFiber X (W.clean X) q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpr,_,hl,_,hdp,_⟩ := W.clean_cond p hp
  have hdiv : q ∣ p := by
    have hdX : (q:ℤ) ∣ (X:ℤ) := by exact_mod_cast hd
    have he := dvd_add hdp hdX
    rw [sub_add_cancel] at he
    exact_mod_cast he
  have heq : p = q := (hpr.dvd_iff_eq hq.ne_one).mp hdiv
  have hlt := hy.trans_le (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hx.le) (by norm_num : (0.272:ℝ) ≤ 0.9999))
  exact (hlt.trans hl).ne (by rw [heq])

lemma late_single {X q : ℕ} (hx : 1 < X) (hm : q ∈ ssBlock X 0.0786 0.272)
    (hbound : ¬ q ∣ X → (↑(seFiber X (W.clean X) q).card : ℝ) ≤
      W.scale X * (ssG X q * (1.00030 / (0.42467-Real.log q/Real.log X))) +
      (X:ℝ)^(0.999995:ℝ)/q) :
    vssWeight X q * (seFiber X (W.clean X) q).card ≤
      W.scale X * (ssG X q * (vssWeight X q * (1.00030/(0.42467-ssT X q)))) +
      (X:ℝ)^(0.999995:ℝ) * (1/(q:ℝ)) := by
  by_cases hd : q ∣ X
  · obtain ⟨hp,_,hy⟩ := ssBlock_mem.mp hm
    have h0 : ssG X q = 0 :=
      seG_zero fun hc => (ssRes_coprime hp _).mp hc (by exact_mod_cast hd)
    rw [W.clean_empty hx hp hy hd,h0,card_empty,Nat.cast_zero,mul_zero,zero_mul,mul_zero,zero_add]
    positivity
  obtain ⟨h1,h2⟩ := vssWeight_mem hx hm (by norm_num) le_rfl
  refine (mul_le_mul_of_nonneg_left (hbound hd) h1).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold ssT
    ring
  · rw [← mul_div_assoc _ (1:ℝ),mul_one]
    exact mul_le_of_le_one_left (by positivity) h2

lemma late (hray : SsRay) :
    ∀ᶠ X : ℕ in atTop, Even X →
      vsePenalty X (W.rough X) 0.0786 0.272 ≤ 1.84229 * W.scale X := by
  filter_upwards [W.window_fixed hray,late_sum,vss_large_recip,
    W.low_small,W.scale_pos,eventually_gt_atTop 1,
    W.small (b := 0.999995) (by norm_num) 4 (by norm_num : (0:ℝ) < 0.00001)]
    with X hq hsum hrec hlow hs hx hsmall
  intro he
  have hb (q : ℕ) (hm : q ∈ ssBlock X 0.0786 0.272) :
      vssWeight X q * (seFiber X (W.clean X) q).card ≤
        W.scale X * (ssG X q * (vssWeight X q * (1.00030/(0.42467-ssT X q)))) +
        (X:ℝ)^(0.999995:ℝ) * (1/(q:ℝ)) := by
    obtain ⟨hp,hw,hy⟩ := ssBlock_mem.mp hm
    exact W.late_single hx hm fun hd =>
      hq he q hp hd hw hy (seFiber X (W.clean X) q) W.clean_cond
  rw [W.split]
  refine le_trans (add_le_add (sum_le_sum hb) hlow) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have ht := mul_le_mul_of_nonneg_left hsum hs.le
  have hu := mul_le_mul_of_nonneg_left hrec (show 0 ≤ (X:ℝ)^(0.999995:ℝ) by positivity)
  linarith only [hsmall,ht,hu,hs]

-- SeSquare

theorem nonsq :
    ∀ᶠ X : ℕ in atTop, (((W.rough X).filter (fun p => ¬ Squarefree (seN X p))).card:ℝ)
      ≤ 0.00005 * W.scale X := by
  let cost := fun q : ℕ => 2 * (q:ℝ)^(-(3/2:ℝ))
  have hs : Summable cost :=
    (Real.summable_nat_rpow.mpr (show -(3/2:ℝ) < -1 by norm_num)).mul_left 2
  filter_upwards [eventually_ge_atTop 1,
    W.small (b:=1-9/478) (by norm_num) (∑' q, cost q)
      (by norm_num : (0:ℝ) < 0.00005)] with X hx hbudget
  let B := (W.rough X).filter (fun p => ¬ Squarefree (seN X p))
  let Q : Finset ℕ := (Icc 1 (2*X)).filter (fun q : ℕ => vssZ X ≤ (q:ℝ))
  let T := fun q : ℕ => (range (2*X).succ).filter (fun k => k ≠ 0 ∧ q^2 ∣ k)
  have ht : B.image (seN X) ⊆ Q.biUnion T := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hrough⟩ := W.rough_mem.mp hp
    have hpos := seN_pos (W.seq_mem ha)
    have hle : seN X p ≤ 2*X := by have := seN_le (W.seq_mem ha); omega
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨q,hq,hd⟩ := hn
    have hd' : q ∣ seN X p := (dvd_mul_right q q).trans hd
    have hq' : q ∈ (seN X p).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd',hpos.ne'⟩
    refine mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hq.pos,(Nat.le_of_dvd hpos hd').trans hle⟩, hrough q hq'⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hpos.ne', by rwa [sq]⟩
  have hi : Set.InjOn (seN X) ↑B := by
    intro p hp q hq he
    exact seN_inj X (W.seq_mem (W.rough_mem.mp (mem_filter.mp hp).1).1)
      (W.seq_mem (W.rough_mem.mp (mem_filter.mp hq).1).1) he
  have ht' : B.card ≤ ∑ q ∈ Q, (T q).card := by
    rw [← card_image_of_injOn hi]
    exact (card_le_card ht).trans card_biUnion_le
  calc
    _ ≤ ((∑ q ∈ Q, (T q).card : ℕ):ℝ) := by exact_mod_cast ht'
    _ ≤ ∑ q ∈ Q, cost q * (X:ℝ)^(1-9/478:ℝ) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun q hq => ?_
      have hm := mem_filter.mp hq
      rw [show (T q).card = 2*X / q^2 from Nat.card_multiples' (2*X) (q^2)]
      exact vss_square_point hx (mem_Icc.mp hm.1).1 hm.2
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hs.sum_le_tsum Q
        (fun q _ => by dsimp [cost]; positivity)) (by positivity)).trans hbudget

-- SeFinish

lemma richert_one {X p : ℕ} (hx : 1 < X)
    (hl : 100000 * Real.log 2 ≤ Real.log X)
    (hp : p ∈ W.rough X) (hs : Squarefree (seN X p))
    (h7 : 6 < (seN X p).primeFactorsList.length) :
    (3.3234:ℝ) ≤ ∑ q ∈ ssBlock X (9/239) 0.272 with q ∣ seN X p, vssWeight X q := by
  let n := seN X p
  have hX : (1:ℝ) < X := Nat.one_lt_cast.mpr hx
  have hX0 : (0:ℝ) < X := by linarith only [hX]
  have ha := (W.rough_mem.mp hp).1
  have hn : n ≤ 2 * X := by
    have h1 := seN_le (W.seq_mem ha)
    have h2 := seA_mem.mp (W.seq_mem ha)
    unfold n
    omega
  have hlog : Real.log n / Real.log X / 0.272 ≤ 3.6766 := by
    have h1 := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast seN_pos (W.seq_mem ha))
      (show (n:ℝ) ≤ 2 * X by exact_mod_cast hn)
    rw [Real.log_mul (by norm_num) hX0.ne'] at h1
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.272), div_le_iff₀ (Real.log_pos hX)]
    linarith only [h1,hl,Real.log_pos hX]
  have hcard : n.primeFactorsList.length = n.primeFactors.card := by
    rw [← ArithmeticFunction.cardFactors_apply]
    exact ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
      hs.ne_zero).mpr hs).symm.trans ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors
  have hnum : 7 ≤ (n.primeFactors.card:ℝ) := by
    rw [← hcard]
    exact_mod_cast Nat.succ_le_of_lt h7
  have hsum : (∑ q ∈ n.primeFactors, Real.log (q:ℝ)) = Real.log n := by
    rw [← Real.log_prod (s := n.primeFactors) (f := fun q => (q : ℝ))
      (fun q hq => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  rw [W.block_rough hp, sum_filter]
  calc
    (3.3234:ℝ) ≤ (n.primeFactors.card:ℝ) - Real.log n / Real.log X / 0.272 := by
      linarith only [hnum,hlog]
    _ = ∑ q ∈ n.primeFactors, vssWeight X q := by
      unfold vssWeight ssT
      rw [sum_sub_distrib, ← sum_div, ← sum_div, hsum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun q _ => ?_
      split_ifs with hq
      · exact le_rfl
      · have hge : (X:ℝ)^(0.272:ℝ) ≤ q := le_of_not_gt hq
        have hh := Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hge
        rw [Real.log_rpow hX0] at hh
        exact sub_nonpos.mpr ((one_le_div (by norm_num : (0:ℝ)<0.272)).mpr
          ((le_div_iff₀ (Real.log_pos hX)).mpr hh))

def richBad (X : ℕ) :=
  (W.rough X).filter fun p => Squarefree (seN X p) ∧ 6 < (seN X p).primeFactorsList.length

lemma richert_total {X : ℕ} (hx : 1 < X)
    (hl : 100000 * Real.log 2 ≤ Real.log X) :
    3.3234 * ((W.richBad X).card:ℝ) ≤ vsePenalty X (W.rough X) (9/239) 0.272 := by
  rw [vseSwap]
  calc
    _ = ∑ _ ∈ W.richBad X, (3.3234:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ W.richBad X, ∑ q ∈ ssBlock X (9/239) 0.272 with q ∣ seN X p, vssWeight X q := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
      exact W.richert_one hx hl h1 h2 h3
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => ?_
      exact sum_nonneg fun q hq => (vssWeight_mem hx (mem_filter.mp hq).1 (by norm_num) le_rfl).1

lemma richert_count (X : ℕ) :
    ((W.rough X).card : ℝ) ≤
      (((W.rough X).filter fun p => Squarefree (seN X p) ∧
        (seN X p).primeFactorsList.length ≤ 6).card:ℝ) +
      ((((W.rough X).filter fun p => ¬ Squarefree (seN X p)).card:ℝ) + (W.richBad X).card) := by
  let good := (W.rough X).filter fun p => Squarefree (seN X p) ∧
    (seN X p).primeFactorsList.length ≤ 6
  let ns := (W.rough X).filter fun p => ¬ Squarefree (seN X p)
  have hu : W.rough X ⊆ good ∪ (ns ∪ W.richBad X) := by
    intro p hp
    rw [mem_union,mem_union]
    by_cases hs : Squarefree (seN X p)
    · rcases le_or_gt (seN X p).primeFactorsList.length 6 with h|h
      · exact .inl (mem_filter.mpr ⟨hp,hs,h⟩)
      · exact .inr (.inr (mem_filter.mpr ⟨hp,hs,h⟩))
    · exact .inr (.inl (mem_filter.mpr ⟨hp,hs⟩))
  have he := (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl good.card) (card_union_le ns (W.richBad X))))
  exact_mod_cast he

def wins (X : ℕ) := (W.rough X).filter (keep X)


theorem win_count :
    ∀ᶠ X : ℕ in atTop, Even X → 0.00030 * W.scale X ≤ ((W.wins X).card:ℝ) := by
  filter_upwards [W.early,W.late ss_ray,W.nonsq,
    W.scale_pos,eventually_gt_atTop 1,
    ssLog.eventually (eventually_ge_atTop (100000 * Real.log 2))]
    with X h1 h2 h3 hm hx hl
  intro he
  have hb := W.richert_total hx hl
  rw [vseWeight_split] at hb
  let good := (W.rough X).filter fun p => Squarefree (seN X p) ∧
    (seN X p).primeFactorsList.length ≤ 6
  have hsub : good ⊆ W.wins X := by
    intro p hp
    obtain ⟨hr,hs,hc⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hr,hs,hc,?_⟩
    intro q h
    have ht := pow_le_pow_left₀ (by unfold vssZ; positivity : 0 ≤ vssZ X)
      ((W.rough_mem.mp hr).2 q h) 239
    rw [vssZ,← Real.rpow_mul_natCast (by positivity),show (9/239:ℝ) * (239:ℕ) = ((9:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] at ht
    exact_mod_cast ht
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
  unfold good
  linarith only [hm,(h1 he).1,(h1 he).2,h2 he,h3,hb,W.richert_count X]


theorem plenty {b : ℝ} (hb : b < 1) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, Even X → C * (X:ℝ)^b ≤ ((W.wins X).card:ℝ) := by
  filter_upwards [W.win_count,W.small hb C (by norm_num : (0:ℝ) < 0.00030)]
    with X h h'
  exact fun he => h'.trans (h he)


end
end Rough239.Window
