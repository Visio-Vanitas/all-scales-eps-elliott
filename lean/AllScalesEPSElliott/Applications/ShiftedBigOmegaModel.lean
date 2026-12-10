import AllScalesEPSElliott.Applications.FixedBadPrimeSplit
import AllScalesEPSElliott.Applications.ShiftedOmegaModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Model-side ingredients for the all-scales shifted & AP local limit theorem for
`Ω(n + h) - Ω(n)`:
1. `bigOmega_shifted_split`: exact decomposition of `Ω(n + h) - Ω(n)` on profile `(a, c)`
   into the bad-prime shift `badProfileBigOmegaShift`, the `shiftedPrimes z l h` valuation sum,
   and the large-prime error `≤ log (3 N) / log z`.
2. `abs_badProfileBigOmegaShift_le`: logarithmic bound `|Δ_Q(a, c)| ≤ 4 * |Q| * log T` for
   all truncated profiles `(a, c) ∈ badProfiles l h T`.
3. `shifted_bigOmega_model_llt`: uniform `.total` independent-model LLT on `shiftedPrimes z l h`
   for fixed `l, h ≥ 1` with error `O_{l,h}(1 / U)`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical

noncomputable section

/-- Count of `n ∈ [1, X]` with `n ≡ b [ZMOD l]` and `Ω(n + h) - Ω(n) = m`. -/
def countDiffBigOmegaAPShift (X : ℝ) (h l : ℕ) (b : ℤ) (m : ℤ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ (bigOmega (n + h) : ℤ) - bigOmega n = m).card

/-- Deterministic `Ω` shift contributed by the fixed bad primes `Q = (l * h).primeFactors`
on profile `(a, c)`. -/
def badProfileBigOmegaShift {l h : ℕ} (a c : badPrimes l h → ℕ) : ℤ :=
  ∑ p : badPrimes l h, ((c p : ℤ) - a p)

/-- Logarithmic bound on `|badProfileBigOmegaShift a c|` for `(a, c) ∈ badProfiles l h T`. -/
theorem abs_badProfileBigOmegaShift_le {l h T : ℕ} (hT : 2 ≤ T)
    {a c : badPrimes l h → ℕ} (hac : (a, c) ∈ badProfiles l h T) :
    |(badProfileBigOmegaShift a c : ℝ)| ≤ 4 * ((badPrimes l h).card : ℝ) * log (T : ℝ) := by
  simp only [badProfiles, mem_product, badExps, Fintype.mem_piFinset, mem_Iic] at hac
  have hlog2 : (1 : ℝ) / 2 ≤ log 2 := by
    have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (exp (1 / 2 : ℝ)) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
      have hlt : exp 1 < 4 := exp_one_lt_three.trans (by norm_num)
      nlinarith [sq_nonneg (exp (1 / 2 : ℝ) - 2), exp_pos (1 / 2 : ℝ)]
    have := log_le_log (exp_pos _) h2; rwa [log_exp] at this
  have hTpos : (0 : ℝ) < T := by positivity
  have hpt (p : badPrimes l h) (e : ℕ) (he : e ≤ Nat.log (p : ℕ) T) : (e : ℝ) ≤ 2 * log (T : ℝ) := by
    have hpr := Nat.prime_of_mem_primeFactors p.2
    have hpow : 2 ^ e ≤ T := by
      calc 2 ^ e ≤ (p : ℕ) ^ e := Nat.pow_le_pow_left hpr.two_le e
        _ ≤ (p : ℕ) ^ Nat.log (p : ℕ) T := Nat.pow_le_pow_right hpr.pos he
        _ ≤ T := Nat.pow_log_le_self (p : ℕ) (by omega)
    have hlg := log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ e) (by exact_mod_cast hpow : (2 : ℝ) ^ e ≤ T)
    rw [log_pow] at hlg
    nlinarith [Nat.cast_nonneg (α := ℝ) e, hlog2]
  have hsum : |(badProfileBigOmegaShift a c : ℝ)| ≤ ∑ p : badPrimes l h, |((c p : ℝ) - a p)| := by
    unfold badProfileBigOmegaShift; push_cast
    exact Finset.abs_sum_le_sum_abs ..
  refine hsum.trans ?_
  calc ∑ p : badPrimes l h, |((c p : ℝ) - a p)|
      ≤ ∑ _p : badPrimes l h, (4 * log (T : ℝ)) := by
        apply Finset.sum_le_sum; intro p _
        have ha := hpt p (a p) (hac.1 p)
        have hc := hpt p (c p) (hac.2 p)
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (a p), Nat.cast_nonneg (α := ℝ) (c p)]
    _ = 4 * ((badPrimes l h).card : ℝ) * log (T : ℝ) := by simp; ring

/-- Exact identity `pairValuation (smoothPartOn P n) (smoothPartOn P (n + h)) p = v_p(n + h) - v_p(n)`
for every `p ∈ P = shiftedPrimes z l h` and `n > 0`. -/
theorem pairValuation_smoothPartOn_eq {z l h n : ℕ} (hn : 0 < n) {p : ℕ}
    (hp : p ∈ shiftedPrimes z l h) :
    pairValuation (smoothPartOn (shiftedPrimes z l h) n) (smoothPartOn (shiftedPrimes z l h) (n + h)) p =
      ((n + h).factorization p : ℤ) - (n.factorization p : ℤ) := by
  rw [pairValuation, smoothPartOn_factorization hn.ne' p, smoothPartOn_factorization (by omega) p,
    ite_eq_left hp, ite_eq_left hp]

/-- Pointwise decomposition of `Ω(n + h) - Ω(n)` on a fixed bad-prime profile `(a, c)` into
`badProfileBigOmegaShift a c`, the `shiftedPrimes z l h` valuation sum, and the large-prime error
bounded by `log (3 N) / log z`. -/
theorem bigOmega_shifted_split {N z l h n : ℕ} {a c : badPrimes l h → ℕ}
    (_hN : 1 ≤ N) (hz : 2 ≤ z) (hl : 1 ≤ l) (hh : 1 ≤ h) (hhN : h ≤ N)
    (hnlo : N ≤ n) (hnhi : n < 2 * N) (hprof : hasBadProfile l h a c n) :
    let P := shiftedPrimes z l h
    let S := ∑ p : P, pairValuation (smoothPartOn P n) (smoothPartOn P (n + h)) p
    |(((bigOmega (n + h) : ℤ) - bigOmega n - badProfileBigOmegaShift a c : ℤ) : ℝ) - (S : ℝ)| ≤
      log (3 * N) / log z := by
  intro P S
  have hn0 : 0 < n := by omega
  have hnh0 : 0 < n + h := by omega
  have hsplit (m : ℕ) (hm : 0 < m) :
      bigOmega m = (∑ p ∈ P, m.factorization p) + (∑ p : badPrimes l h, m.factorization (p : ℕ)) +
        ∑ p ∈ m.primeFactors.filter (fun p => z < p ∧ ¬ p ∣ l * h), m.factorization p := by
    have hbig : bigOmega m = ∑ p ∈ m.primeFactors, m.factorization p := by
      rw [bigOmega, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    have hu : m.primeFactors = (m.primeFactors ∩ P) ∪ (m.primeFactors ∩ badPrimes l h) ∪
        m.primeFactors.filter (fun p => z < p ∧ ¬ p ∣ l * h) := by
      ext p; simp only [mem_union, mem_inter, mem_filter, P, shiftedPrimes, Nat.mem_primesLE,
        badPrimes, Nat.mem_primeFactors]
      constructor
      · intro hp
        by_cases hd : p ∣ l * h
        · left; right; exact ⟨hp, hp.1, hd, by positivity⟩
        · by_cases hle : p ≤ z
          · left; left; exact ⟨hp, ⟨hle, hp.1⟩, hd⟩
          · right; exact ⟨hp, by omega, hd⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint (m.primeFactors ∩ P) (m.primeFactors ∩ badPrimes l h) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        (mem_filter.mp (mem_inter.mp h1).2).2 (Nat.dvd_of_mem_primeFactors (mem_inter.mp h2).2)
    have hd2 : Disjoint ((m.primeFactors ∩ P) ∪ (m.primeFactors ∩ badPrimes l h))
        (m.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h) := by
      rw [Finset.disjoint_union_left]; constructor
      · exact Finset.disjoint_left.mpr fun p h1 h2 => by
          have := (Nat.mem_primesLE.mp (mem_filter.mp (mem_inter.mp h1).2).1).1
          have := (mem_filter.mp h2).2.1; omega
      · exact Finset.disjoint_left.mpr fun p h1 h2 =>
          (mem_filter.mp h2).2.2 (Nat.dvd_of_mem_primeFactors (mem_inter.mp h1).2)
    have hP_eq : ∑ p ∈ m.primeFactors ∩ P, m.factorization p = ∑ p ∈ P, m.factorization p :=
      Finset.sum_subset inter_subset_right fun p hp hnot => by
        rw [mem_inter] at hnot
        have hnp : p ∉ m.primeFactors := fun h => hnot ⟨h, hp⟩
        exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    have hQ_eq : ∑ p ∈ m.primeFactors ∩ badPrimes l h, m.factorization p =
        ∑ p : badPrimes l h, m.factorization (p : ℕ) := by
      rw [Finset.sum_coe_sort (badPrimes l h) (fun p => m.factorization p)]
      exact Finset.sum_subset inter_subset_right fun p hp hnot => by
        rw [mem_inter] at hnot
        have hnp : p ∉ m.primeFactors := fun h => hnot ⟨h, hp⟩
        exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    conv_lhs => rw [hbig, hu]
    rw [sum_union hd2, sum_union hd1, hP_eq, hQ_eq]
  have hS_eq : S = (∑ p ∈ P, ((n + h).factorization p : ℤ)) - ∑ p ∈ P, (n.factorization p : ℤ) := by
    dsimp [S]
    rw [Finset.sum_attach P (fun p => pairValuation (smoothPartOn P n) (smoothPartOn P (n + h)) p),
      Finset.sum_congr rfl fun p hp => pairValuation_smoothPartOn_eq hn0 hp, Finset.sum_sub_distrib]
  have hQ_diff : (∑ p : badPrimes l h, ((n + h).factorization (p : ℕ) : ℤ)) -
      (∑ p : badPrimes l h, (n.factorization (p : ℕ) : ℤ)) = badProfileBigOmegaShift a c := by
    rw [← Finset.sum_sub_distrib]; unfold badProfileBigOmegaShift
    apply Finset.sum_congr rfl; intro p _; rw [(hprof p).1, (hprof p).2]
  have hD_le (m : ℕ) (hm : 0 < m) (hm3 : m ≤ 3 * N) :
      ((∑ p ∈ m.primeFactors.filter (fun p => z < p ∧ ¬ p ∣ l * h), m.factorization p : ℕ) : ℝ) ≤
        log (3 * N) / log z := by
    let Dm := m.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h
    have hpow : z ^ (∑ p ∈ Dm, m.factorization p) ≤ m := by
      calc z ^ (∑ p ∈ Dm, m.factorization p)
          = ∏ p ∈ Dm, z ^ m.factorization p := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ ∏ p ∈ Dm, p ^ m.factorization p :=
            Finset.prod_le_prod fun p hp => Nat.pow_le_pow_left (mem_filter.mp hp).2.1.le _
        _ ≤ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
            Nat.le_of_dvd (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
              (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset ..))
        _ = m := (Nat.prod_primeFactors_pow_factorization hm.ne').symm
    have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
    have hcast : ((z : ℝ) ^ (∑ p ∈ Dm, m.factorization p)) ≤ (3 * N : ℝ) := by
      exact_mod_cast (hpow.trans hm3)
    have hlg := log_le_log (by positivity) hcast
    rw [log_pow] at hlg; exact (le_div_iff₀ hlogz).mpr hlg
  have h1 := hsplit n hn0; have h2 := hsplit (n + h) hnh0
  have hdiff : ((bigOmega (n + h) : ℤ) - bigOmega n - badProfileBigOmegaShift a c) - S =
      ((∑ p ∈ (n + h).primeFactors.filter (fun p => z < p ∧ ¬ p ∣ l * h), (n + h).factorization p : ℕ) : ℤ) -
      ((∑ p ∈ n.primeFactors.filter (fun p => z < p ∧ ¬ p ∣ l * h), n.factorization p : ℕ) : ℤ) := by
    rw [hS_eq, ← hQ_diff, h1, h2]; push_cast; ring
  have hreal : (((bigOmega (n + h) : ℤ) - bigOmega n - badProfileBigOmegaShift a c : ℤ) : ℝ) - (S : ℝ) =
      ((∑ p ∈ (n + h).primeFactors.filter (fun p => z < p ∧ ¬ p ∣ l * h), (n + h).factorization p : ℕ) : ℝ) -
      ((∑ p ∈ n.primeFactors.filter (fun p => z < p ∧ ¬ p ∣ l * h), n.factorization p : ℕ) : ℝ) := by
    exact_mod_cast hdiff
  rw [hreal, abs_le]
  have hd1 := hD_le n hn0 (by omega); have hd2 := hD_le (n + h) hnh0 (by omega)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (∑ p ∈ (n + h).primeFactors.filter (fun p => z < p ∧ ¬ p ∣ l * h), (n + h).factorization p),
    Nat.cast_nonneg (α := ℝ) (∑ p ∈ n.primeFactors.filter (fun p => z < p ∧ ¬ p ∣ l * h), n.factorization p)]

/-- Uniform `.total` independent-model LLT on `shiftedPrimes z l h` for fixed `l, h ≥ 1`. -/
theorem shifted_bigOmega_model_llt (hM : MertensInput) (h l : ℕ) (hh : 1 ≤ h) (hl : 1 ≤ l) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N); let v := U ^ (1 / 16 : ℝ); let z := ⌊(N : ℝ) ^ (1 / v ^ 2 : ℝ)⌋₊
      let P := shiftedPrimes z l h
      ∀ m : ℤ, |(primeModelSum .total (fun p : P => (p : ℕ))).real {m} - latticeGaussianMass U m| ≤ B / U := by
  obtain ⟨Kllt, hKllt, hllt⟩ := prime_model_llt_all_primes
  obtain ⟨M₀, Bm, hBm, hmert⟩ := hM.estimate
  let Cgap : ℝ := |M₀| + Bm + 20 + log (log ((l * h : ℕ) : ℝ) + 2)
  have hCgap_nn : 0 ≤ Cgap := by
    have : 0 ≤ log (log ((l * h : ℕ) : ℝ) + 2) := log_nonneg (by
      have : 0 ≤ log ((l * h : ℕ) : ℝ) := log_nonneg (by exact_mod_cast Nat.mul_pos hl hh)
      linarith)
    dsimp [Cgap]; linarith [abs_nonneg M₀, hBm]
  refine ⟨4 * Kllt + 24 * (Cgap + 4) + 1, by positivity, ?_⟩
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hlogU_div : Tendsto (fun u : ℝ => u / (log u + Cgap + 4)) atTop atTop := by
    have ht : Tendsto (fun u : ℝ => u / log u) atTop atTop := by
      refine ((tendsto_exp_mul_div_rpow_atTop (1 : ℝ) 1 one_pos).comp tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      simp [exp_log (zero_lt_one.trans hu)]
    refine tendsto_atTop_mono' atTop ?_ (ht.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop (max 1 (Cgap + 4)), eventually_gt_atTop (1 : ℝ)] with u hu h1
    have hl1 : 1 ≤ log u := (le_max_left ..).trans hu
    have hl2 : Cgap + 4 ≤ log u := (le_max_right ..).trans hu
    rw [div_div]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hsqrt_div : Tendsto (fun u : ℝ => (log u + Cgap + 4) / sqrt u) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => log u / sqrt u) atTop (nhds 0) := by
      have ht := tendsto_inv_atTop_zero.comp ((tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (1 / 2) (by norm_num)).comp tendsto_log_atTop)
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      dsimp [Function.comp_def]; rw [rpow_one, inv_div, sqrt_eq_rpow, rpow_def_of_pos hu0, mul_comm (log u)]
    have h2 : Tendsto (fun u : ℝ => (Cgap + 4) / sqrt u) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    have hadd := h1.add h2; rw [add_zero] at hadd; exact hadd.congr fun u => by ring
  filter_upwards [lowPrimeZ_tendsto_atTop.eventually hmert,
    lowPrimeZ_tendsto_atTop.eventually_ge_atTop 2,
    hut.eventually_ge_atTop (max 16 (4 * (Cgap + 4))),
    (hlogU_div.comp hut).eventually_ge_atTop 4,
    (hsqrt_div.comp hut).eventually (Metric.ball_mem_nhds 0 one_pos),
    eventually_ge_atTop (16 : ℕ)] with N hmz hz2_r hU hUdiv hrt hN
  intro U v z P m
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hU16 : 16 ≤ U := (le_max_left ..).trans hU
  have hUpos : 0 < U := by linarith only [hU16]
  have hz2 : 2 ≤ z := by exact_mod_cast hz2_r
  have hzpos : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hz1 : 1 < (z : ℝ) := by exact_mod_cast (show 1 < z by omega)
  have hlogz_pos : 0 < log z := log_pos hz1
  have hZpos : 0 < (N : ℝ) ^ (1 / v ^ 2 : ℝ) := rpow_pos_of_pos hN0 _
  have hz_hi : (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) := Nat.floor_le hZpos.le
  have hz_lo : (N : ℝ) ^ (1 / v ^ 2 : ℝ) / 2 ≤ (z : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / v ^ 2 : ℝ))
    have hz2r : (2 : ℝ) ≤ z := by exact_mod_cast hz2
    linarith only [hfl, hz2r]
  have hlogz_hi : log z ≤ log N / v ^ 2 := by
    have := log_le_log hzpos hz_hi; rw [log_rpow hN0] at this; linarith only [this, show 1 / v ^ 2 * log N = log N / v ^ 2 by ring]
  have hlogz_lo : log N / v ^ 2 - log 2 ≤ log z := by
    have := log_le_log (by positivity) hz_lo; rw [log_div hZpos.ne' (by norm_num), log_rpow hN0] at this
    linarith only [this, show 1 / v ^ 2 * log N = log N / v ^ 2 by ring]
  have hvsq : v ^ 2 = U ^ (1 / 8 : ℝ) := by dsimp [v]; rw [← rpow_mul_natCast hUpos.le]; norm_num
  have hlogN : log N = exp U := (exp_log (log_pos hN1)).symm
  have hllz : |log (log z) - U| ≤ log U + 2 := by
    have hhi : log (log z) ≤ U := log_le_log hlogz_pos (hlogz_hi.trans (div_le_self (log_pos hN1).le (by rw [hvsq]; exact one_le_rpow (by linarith only [hU16]) (by norm_num))))
    have hhalf : log N / (2 * v ^ 2) ≤ log z := by
      have he : 4 ≤ log N / v ^ 2 := by
        rw [hlogN, hvsq, le_div_iff₀ (rpow_pos_of_pos hUpos _)]
        have h1 : U ^ (1 / 8 : ℝ) ≤ U := rpow_le_self_of_one_le (by linarith only [hU16]) (by norm_num)
        have hp4 : (U / 4) ^ 4 ≤ exp U := by
          have := pow_le_pow_left₀ (by positivity : 0 ≤ U / 4) (by linarith only [add_one_le_exp (U / 4)] : U / 4 ≤ exp (U / 4)) 4
          rwa [← exp_nat_mul, show (4 : ℕ) * (U / 4) = U by push_cast; ring] at this
        have hq4 : 4 ≤ U / 4 := by linarith only [hU16]
        have h4U : 4 * U ≤ (U / 4) ^ 4 := by
          calc 4 * U = 16 * (U / 4) := by ring
            _ ≤ 4 * 4 * 4 * (U / 4) := by linarith only [hq4]
            _ ≤ (U / 4) * (U / 4) * (U / 4) * (U / 4) := by gcongr
            _ = (U / 4) ^ 4 := by ring
        have h4U' : 4 * U ^ (1 / 8 : ℝ) ≤ 4 * U := by linarith only [h1]
        linarith only [h4U', h4U, hp4]
      linarith only [log_two_lt_d9, hlogz_lo, he, show log N / (2 * v ^ 2) = (log N / v ^ 2) / 2 by ring]
    have hlo : U - log U - 2 ≤ log (log z) := by
      have h1 := log_le_log (div_pos (log_pos hN1) (by positivity)) hhalf
      rw [log_div (log_pos hN1).ne' (by positivity), log_mul (by norm_num) (by positivity), hvsq, log_rpow hUpos] at h1
      have hlu : 0 ≤ log U := log_nonneg (by linarith only [hU16])
      linarith only [h1, hlu, log_two_lt_d9]
    rw [abs_le]; constructor <;> linarith only [hhi, hlo]
  have hPsub : goodModelPrimes P ⊆ Nat.primesLE z := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hV_diff : |primeMass (Nat.primesLE z) - ∑ p ∈ goodModelPrimes P, (p : ℝ)⁻¹| ≤
      7 + log (log ((l * h : ℕ) : ℝ) + 2) := by
    have hsplit : primeMass (Nat.primesLE z) - ∑ p ∈ goodModelPrimes P, (p : ℝ)⁻¹ =
        ∑ p ∈ Nat.primesLE z \ goodModelPrimes P, (p : ℝ)⁻¹ := by unfold primeMass; rw [← sum_sdiff hPsub]; ring
    rw [hsplit, abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
    have hsub : Nat.primesLE z \ goodModelPrimes P ⊆
        (Nat.primesLE z).filter (fun p => ¬ 3 < p) ∪ (l * h).primeFactors := by
      intro p hp; obtain ⟨hpz, hnp⟩ := mem_sdiff.mp hp; rw [mem_union]
      by_cases h3 : 3 < p
      · right; have hdiv : p ∣ l * h := by by_contra hnd; exact hnp (mem_filter.mpr ⟨mem_filter.mpr ⟨hpz, hnd⟩, h3⟩)
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hpz, hdiv, by positivity⟩
      · left; exact mem_filter.mpr ⟨hpz, h3⟩
    have hsm1 : (∑ p ∈ (Nat.primesLE z).filter (fun p => ¬ 3 < p), (p : ℝ)⁻¹) ≤ 4 := by
      have hs : (Nat.primesLE z).filter (fun p => ¬ 3 < p) ⊆ Finset.range 4 := fun p hp => by
        rw [mem_range]; have := (mem_filter.mp hp).2; omega
      exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity).trans (by norm_num [Finset.sum_range_succ])
    have hun : (∑ p ∈ (Nat.primesLE z).filter (fun p => ¬ 3 < p) ∪ (l * h).primeFactors, (p : ℝ)⁻¹) ≤
        (∑ p ∈ (Nat.primesLE z).filter (fun p => ¬ 3 < p), (p : ℝ)⁻¹) + ∑ p ∈ (l * h).primeFactors, (p : ℝ)⁻¹ := by
      have := Finset.sum_union_inter (s₁ := (Nat.primesLE z).filter (fun p => ¬ 3 < p))
        (s₂ := (l * h).primeFactors) (f := fun p : ℕ => (p : ℝ)⁻¹)
      have hnn : 0 ≤ ∑ p ∈ (Nat.primesLE z).filter (fun p => ¬ 3 < p) ∩ (l * h).primeFactors, (p : ℝ)⁻¹ :=
        sum_nonneg fun _ _ => by positivity
      linarith only [this, hnn]
    have hrec := reciprocal_primeFactors_sum_le (by nlinarith [hl, hh] : 1 ≤ l * h)
    have hfin := (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (hun.trans (add_le_add hsm1 hrec))
    linarith only [hfin]
  let V := ∑ p ∈ goodModelPrimes P, (p : ℝ)⁻¹
  have hVU : |V - U| ≤ log U + Cgap + 4 := by
    have hzlog1 : 1 ≤ log z := by
      have hlu : log U ≤ U / 2 := by
        have hlt := Real.log_le_sub_one_of_pos (show 0 < U / 2 by linarith only [hU16])
        rw [log_div hUpos.ne' (by norm_num)] at hlt; linarith only [hlt, log_two_lt_d9]
      have h1 : 1 ≤ log (log z) := by linarith only [hU16, hlu, (abs_le.mp hllz).1]
      have h2 := exp_le_exp.mpr h1; rw [exp_log hlogz_pos] at h2; linarith only [h2, add_one_le_exp (1 : ℝ)]
    have hm1 : |primeMass (Nat.primesLE z) - (log (log z) + M₀)| ≤ Bm := by
      have hm' : |primeMass (Nat.primesLE z) - log (log z) - M₀| ≤ Bm / log z := by
        rw [show Nat.primesLE z = primesTo (z : ℝ) by unfold primesTo; rw [Nat.floor_natCast]]; exact hmz
      rw [sub_sub] at hm'; exact hm'.trans (div_le_self hBm.le hzlog1)
    have ht1 : |primeMass (Nat.primesLE z) - U| ≤ |M₀| + Bm + log U + 2 := by
      have hadd : |log (log z) + M₀ - U| ≤ |log (log z) - U| + |M₀| := by
        rw [show log (log z) + M₀ - U = (log (log z) - U) + M₀ by ring]; exact abs_add_le ..
      linarith only [abs_sub_le (primeMass (Nat.primesLE z)) (log (log z) + M₀) U, hm1, hadd, hllz]
    have htri := abs_sub_le V (primeMass (Nat.primesLE z)) U
    rw [abs_sub_comm V (primeMass (Nat.primesLE z))] at htri
    dsimp only [Cgap]; linarith only [htri, ht1, hV_diff]
  have hVhalf : U / 2 ≤ V := by
    have hlu0 : 0 ≤ log U := log_nonneg (by linarith only [hU16])
    have hpos : 0 < log U + Cgap + 4 := by linarith only [hlu0, hCgap_nn]
    change 4 ≤ U / (log U + Cgap + 4) at hUdiv
    have h4 := (le_div_iff₀ hpos).mp hUdiv
    linarith only [h4, (abs_le.mp hVU).1, hlu0, hCgap_nn]
  have hVpos : 0 < V := by linarith only [hU16, hVhalf]
  have hsV : 0 < sqrt V := sqrt_pos.mpr hVpos
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hmod := hllt .total P hPprime hsV (sq_sqrt hVpos.le).symm m
  have hgV : 1 / (sqrt V * (2 * sqrt π)) * exp (-((m : ℝ) / sqrt V) ^ 2 / 4) = latticeGaussianMass V m := by
    rw [latticeGaussianMass, sqrt_mul pi_nonneg, div_pow, sq_sqrt hVpos.le,
      show -((m : ℝ) ^ 2 / V) / 4 = -((m : ℝ) ^ 2) / (4 * V) by ring]; ring
  rw [hgV] at hmod
  have hvar := gaussian_variance_error hUpos hVhalf m
  have hV3 : (sqrt U) ^ 3 / 4 ≤ (sqrt V) ^ 3 := by
    have h2 : (sqrt (U / 2)) ^ 3 ≤ (sqrt V) ^ 3 := pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hVhalf) 3
    have hsq2_eq : (sqrt (U / 2)) ^ 3 = (sqrt U) ^ 3 / (2 * sqrt 2) := by
      rw [sqrt_div hUpos.le, div_pow, show (sqrt 2) ^ 3 = 2 * sqrt 2 by rw [pow_succ, pow_two, mul_self_sqrt (by norm_num)]]
    have hsq2 : sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hsq2_eq] at h2
    exact (div_le_div_of_nonneg_left (pow_nonneg (sqrt_nonneg U) 3) (by positivity) (by linarith only [hsq2])).trans h2
  have h1 : Kllt / (sqrt V) ^ 3 ≤ 4 * Kllt / U := by
    have hUle3 : U ≤ (sqrt U) ^ 3 := by
      rw [show (sqrt U) ^ 3 = U * sqrt U by rw [pow_succ, pow_two, mul_self_sqrt hUpos.le]]
      exact le_mul_of_one_le_right hUpos.le (Real.one_le_sqrt.mpr (by linarith only [hU16]))
    calc Kllt / (sqrt V) ^ 3 ≤ Kllt / ((sqrt U) ^ 3 / 4) := div_le_div_of_nonneg_left hKllt (by positivity) hV3
      _ = 4 * Kllt / (sqrt U) ^ 3 := by ring
      _ ≤ 4 * Kllt / U := div_le_div_of_nonneg_left (by positivity) hUpos hUle3
  have h2 : 12 * |V - U| / (sqrt U) ^ 3 ≤ 24 * (Cgap + 4) / U := by
    change dist ((log U + Cgap + 4) / sqrt U) 0 < 1 at hrt
    have hball : |(log U + Cgap + 4) / sqrt U| < 1 := by rwa [Real.dist_eq, sub_zero] at hrt
    have hlu0 : 0 ≤ log U := log_nonneg (by linarith only [hU16])
    have hpos : 0 ≤ log U + Cgap + 4 := by linarith only [hlu0, hCgap_nn]
    have hle_rt : log U + Cgap + 4 ≤ sqrt U := (div_le_one (sqrt_pos.mpr hUpos)).mp
      ((abs_of_nonneg (div_nonneg hpos (sqrt_nonneg U))).symm ▸ hball.le)
    rw [show (sqrt U) ^ 3 = U * sqrt U by rw [pow_succ, pow_two, mul_self_sqrt hUpos.le]]
    calc 12 * |V - U| / (U * sqrt U)
        ≤ 12 * (2 * sqrt U) / (U * sqrt U) := by gcongr; linarith only [hVU, hle_rt, sqrt_nonneg U]
      _ = 24 / U := by field_simp [(sqrt_pos.mpr hUpos).ne']; norm_num
      _ ≤ 24 * (Cgap + 4) / U := by gcongr; linarith only [hCgap_nn]
  have htot := (abs_sub_le _ (latticeGaussianMass V m) _).trans (add_le_add hmod hvar)
  dsimp only [gaussianDensity] at htot
  have hadd : 4 * Kllt / U + 24 * (Cgap + 4) / U ≤ (4 * Kllt + 24 * (Cgap + 4) + 1) / U := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only []) hUpos.le
  linarith only [htot, h1, h2, hadd]

end
end AllScalesEPSElliott
