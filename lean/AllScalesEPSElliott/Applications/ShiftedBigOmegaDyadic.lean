import AllScalesEPSElliott.Applications.ShiftedBigOmegaProfileBound
import AllScalesEPSElliott.Stage2Elliott.IntervalPhaseDecay

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
All-scales shifted & arithmetic-progression local limit theorem for `Ω(n + h) - Ω(n)`:
For every fixed shift `h ≥ 1` and fixed arithmetic progression `n ≡ b (mod l)` (`l ≥ 1`),
there exists `K > 0` such that for all sufficiently large `X` and all `m ∈ ℤ`,
  `|(l / X) * #{1 ≤ n ≤ X : n ≡ b [ZMOD l] ∧ Ω(n + h) - Ω(n) = m} - G_U(m)| ≤ K / U^{5/8}`,
where `U = log (log X)` and `G_U(m) = exp(-m² / (4U)) / (2 √(π U))`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-- Dyadic version of the shifted & AP local limit theorem for `Ω(n + h) - Ω(n)`. -/
theorem shifted_bigOmega_dyadic_llt (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) (h l : ℕ) (hh : 1 ≤ h) (hl : 1 ≤ l) (b : ℤ) :
    ∃ Cdyad > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ m : ℤ,
      let U := log (log N)
      |(((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
          (bigOmega (n + h) : ℤ) - bigOmega n = m).card : ℝ) / N -
        (1 / (l : ℝ)) * gaussianDensity U m| ≤ (Cdyad / (l : ℝ)) / U ^ (5 / 8 : ℝ) := by
  have hF := proved_fundamental_sieve_input
  have hT := proved_smooth_number_tail_input
  have hM := proved_mertens_input
  obtain ⟨η, heven, hone, hoff, _⟩ := exists_eps_cutoff
  obtain ⟨Ktr, hKtr, ctr, hctr, htr⟩ := shiftedPair_dyadic_test_transfer hF hT
  obtain ⟨Kper, hKper, hper⟩ := smoothingKernel_perturb η
  obtain ⟨Ksm, hKsm, hsm⟩ := smoothed_lattice_gaussian_error η (hone 0 (by norm_num)) hoff
  obtain ⟨chigh, hchigh, ch₀, hch₀, Bhigh, hBhigh, hhigh⟩ := dyadic_high_frequency_symmetric hθ hV hMRT h007
  obtain ⟨Bmod, hBmod, hmod⟩ := shifted_bigOmega_model_llt hM h l hh hl
  let Bη := (SchwartzMap.seminorm ℝ 0 0) (𝓕 η)
  let Mη := 1 + SchwartzMap.seminorm ℝ 0 0 η
  have hBη : 0 ≤ Bη := apply_nonneg _ _
  have hMη : 0 ≤ Mη := add_nonneg zero_le_one (apply_nonneg _ _)
  let q := (badPrimes l h).card
  let Cprof : ℝ := (l : ℝ) * ((l * h : ℕ) : ℝ) * (6 : ℝ) ^ (3 * q)
  have hCprof : 0 < Cprof := by dsimp only [Cprof]; positivity
  let Cdyad : ℝ := (l : ℝ) * (Mη * Bhigh + 4 * Bη * (q : ℝ) + Cprof * (Bη * Ktr + 4 * Kper * Ktr) +
      16 * Kper * (Bmod + 1) + 4 * (q : ℝ)) + Ksm * (Bmod + 1) + 4 * (q : ℝ) + 1
  have hCdyad : 0 < Cdyad := by
    have h1 : 0 ≤ Mη * Bhigh := mul_nonneg hMη hBhigh.le
    have h2 : 0 ≤ 4 * Bη * (q : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hBη) (Nat.cast_nonneg q)
    have h3 : 0 ≤ Cprof * (Bη * Ktr + 4 * Kper * Ktr) :=
      mul_nonneg hCprof.le (add_nonneg (mul_nonneg hBη hKtr.le) (by positivity))
    have h4 : 0 ≤ 16 * Kper * (Bmod + 1) := by positivity
    have h5 : 0 ≤ Ksm * (Bmod + 1) := by positivity
    have h6 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    have h7 : 0 ≤ (l : ℝ) * (Mη * Bhigh + 4 * Bη * (q : ℝ) + Cprof * (Bη * Ktr + 4 * Kper * Ktr) +
        16 * Kper * (Bmod + 1) + 4 * (q : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg l) (by linarith only [h1, h2, h3, h4, h6])
    change 0 < (l : ℝ) * (Mη * Bhigh + 4 * Bη * (q : ℝ) + Cprof * (Bη * Ktr + 4 * Kper * Ktr) +
        16 * Kper * (Bmod + 1) + 4 * (q : ℝ)) + Ksm * (Bmod + 1) + 4 * (q : ℝ) + 1
    linarith only [h5, h6, h7]
  refine ⟨Cdyad, hCdyad, ?_⟩
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hvt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hut
  have hrt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hut
  have hst := tendsto_sqrt_atTop.comp hut
  have hexp1 := ((tendsto_exp_mul_div_rpow_atTop ((96 * q + 10 : ℕ) : ℝ) ctr hctr).comp hvt).eventually_ge_atTop 1
  have hexp2 := ((tendsto_exp_mul_div_rpow_atTop (5 / 4) chigh hchigh).comp hst).eventually_ge_atTop 1
  have hhh_exp : ∀ᶠ N : ℕ in atTop, (h : ℝ) ≤ exp (ch₀ * sqrt (log (log N))) :=
    ((tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hch₀).mpr tendsto_sqrt_atTop)).comp hut).eventually_ge_atTop (h : ℝ)
  have hM_N8 : ∀ᶠ N : ℕ in atTop, (l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * (log (log N)) ^ 2) ^ q ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have ht : Tendsto (fun x : ℝ => (x ^ (1 / 8 : ℝ)) / ((l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * (log (log x)) ^ 2) ^ q)) atTop atTop := by
      have hpow_log : Tendsto (fun x : ℝ => x ^ (1 / 8 : ℝ) / (log x) ^ (2 * q)) atTop atTop := by
        have ht0 := (tendsto_exp_mul_div_rpow_atTop ((2 * q : ℕ) : ℝ) (1 / 8) (by norm_num)).comp tendsto_log_atTop
        refine ht0.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        dsimp [Function.comp_def]; rw [rpow_natCast, mul_comm (1 / 8 : ℝ), ← rpow_def_of_pos (zero_lt_one.trans hx)]
      refine tendsto_atTop_mono' atTop ?_ (hpow_log.atTop_div_const (show 0 < (l : ℝ) * ((l * h : ℕ) : ℝ) * 2 ^ q by positivity))
      filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1] with x hx hll
      change 1 ≤ log (log x) at hll
      have hll_le : log (log x) ≤ log x := (log_le_sub_one_of_pos (log_pos hx)).trans (by linarith only [])
      have h1 : (2 * (log (log x)) ^ 2) ^ q ≤ 2 ^ q * (log x) ^ (2 * q) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 q]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by positivity)
      rw [div_div]
      refine div_le_div_of_nonneg_left (rpow_nonneg (zero_lt_one.trans hx).le _) (by positivity) ?_
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (l : ℝ) * ((l * h : ℕ) : ℝ) by positivity)
      linarith only [this, show (l : ℝ) * ((l * h : ℕ) : ℝ) * (2 ^ q * (log x) ^ (2 * q)) =
        (log x) ^ (2 * q) * ((l : ℝ) * ((l * h : ℕ) : ℝ) * 2 ^ q) by ring]
    filter_upwards [(ht.comp hnat).eventually_ge_atTop 1, hut.eventually_ge_atTop 1] with N h1 hU1
    have hden : 0 < (l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * (log (log N)) ^ 2) ^ q := by
      have : 0 < log (log N) := by change 1 ≤ log (log N) at hU1; linarith only [hU1]
      positivity
    exact (one_le_div hden).mp h1
  have hlogT_U : ∀ᶠ N : ℕ in atTop, log (2 * (log (log N)) ^ 2) ≤ (log (log N)) ^ (3 / 8 : ℝ) := by
    have ht : Tendsto (fun u : ℝ => u ^ (3 / 8 : ℝ) / log (2 * u ^ 2)) atTop atTop := by
      have h1 := (tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (3 / 8) (by norm_num)).comp tendsto_log_atTop
      refine tendsto_atTop_mono' atTop ?_ (h1.atTop_div_const (by norm_num : (0 : ℝ) < 3))
      filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)] with u hlu hu1
      have hlog2 : log 2 ≤ 1 := log_two_lt_d9.le.trans (by norm_num)
      have h2 : log (2 * u ^ 2) ≤ 3 * log u := by
        rw [log_mul (by norm_num) (pow_ne_zero 2 (zero_lt_one.trans hu1).ne'), log_pow]; push_cast; linarith only [hlu, hlog2]
      have hpos : 0 < log (2 * u ^ 2) := log_pos (by nlinarith [hu1])
      dsimp [Function.comp_def]; rw [rpow_one, mul_comm (3 / 8 : ℝ), ← rpow_def_of_pos (zero_lt_one.trans hu1), div_div]
      exact div_le_div_of_nonneg_left (rpow_nonneg (zero_lt_one.trans hu1).le _) hpos (by linarith only [h2])
    filter_upwards [(ht.comp hut).eventually_ge_atTop 1, hut.eventually_ge_atTop 2] with N h1 hU2
    change 2 ≤ log (log N) at hU2
    have hpos : 0 < log (2 * (log (log N)) ^ 2) := log_pos (by nlinarith [hU2])
    exact (one_le_div hpos).mp h1
  filter_upwards [hmod, hhigh, lowPrimeZ_tendsto_atTop.eventually_ge_atTop 2,
    hvt.eventually_ge_atTop 16, hrt.eventually_gt_atTop 4, hut.eventually_ge_atTop 16,
    hexp1, hexp2, hhh_exp, hM_N8, hlogT_U, eventually_ge_atTop (max 16 h)]
    with N hmodN hhighN hz2_r hv16 hR4 hU16 he1 he2 hhhN hMN8 hlogTU hNmax m
  intro U
  let v := U ^ (1 / 16 : ℝ); let R := U ^ (1 / 4 : ℝ); let z := ⌊(N : ℝ) ^ (1 / v ^ 2 : ℝ)⌋₊
  change 16 ≤ U at hU16; change 16 ≤ v at hv16; change 4 < R at hR4
  let T : ℕ := ⌊U ^ 2⌋₊ + 2
  let P := shiftedPrimes z l h
  let I := (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]
  have hN16 : 16 ≤ N := (le_max_left ..).trans hNmax
  have hhN : h ≤ N := (le_max_right ..).trans hNmax
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hUpos : 0 < U := by linarith only [hU16]
  have hv0 : 0 < v := rpow_pos_of_pos hUpos _
  have hR0 : 0 < R := by linarith only [hR4]
  have hz2 : 2 ≤ z := by exact_mod_cast hz2_r
  have hzle : (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) := Nat.floor_le (rpow_nonneg hN0.le _)
  have hT2 : 2 ≤ T := by omega
  have hTlo : U ^ 2 ≤ (T : ℝ) := by dsimp only [T]; push_cast; linarith only [Nat.lt_floor_add_one (U ^ 2)]
  have hThi : (T : ℝ) ≤ 2 * U ^ 2 := by
    have hfl : (⌊U ^ 2⌋₊ : ℝ) ≤ U ^ 2 := Nat.floor_le (sq_nonneg U)
    have h2U : 2 ≤ U ^ 2 := by nlinarith only [hU16]
    dsimp only [T]; push_cast; linarith only [hfl, h2U]
  have hvpow (k : ℕ) : v ^ k = U ^ ((1 / 16 : ℝ) * k) := by dsimp [v]; rw [← rpow_mul_natCast hUpos.le]
  have hU16p : U = v ^ 16 := by rw [hvpow]; norm_num
  have hR4p : R = v ^ 4 := by dsimp [R]; rw [hvpow]; norm_num
  have h58 : U ^ (5 / 8 : ℝ) = v ^ 10 := by rw [hvpow]; norm_num
  have h58pos : 0 < U ^ (5 / 8 : ℝ) := rpow_pos_of_pos hUpos _
  have hvN8 : v ≤ log N / 8 := by
    have h1 : v ≤ U := rpow_le_self_of_one_le (by linarith only [hU16]) (by norm_num)
    have hlogN : log N = exp U := (exp_log (log_pos hN1)).symm
    rw [hlogN]
    have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ U / 4) (by linarith only [add_one_le_exp (U / 4)] : U / 4 ≤ exp (U / 4)) 4
    rw [← exp_nat_mul, show (4 : ℕ) * (U / 4) = U by push_cast; ring] at h4
    have hq4 : 4 ≤ U / 4 := by linarith only [hU16]
    have h16 : 8 * U ≤ (U / 4) ^ 4 := by
      calc 8 * U = 32 * (U / 4) := by ring
        _ ≤ 4 * 4 * 4 * (U / 4) := by linarith only [hq4]
        _ ≤ (U / 4) * (U / 4) * (U / 4) * (U / 4) := by gcongr
        _ = (U / 4) ^ 4 := by ring
    linarith only [h1, h4, h16]
  have hε_le : log (3 * N) / (log z * R) ≤ 4 / v ^ 2 := by
    have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlogN_le : log N ≤ 2 * v ^ 2 * log z := by
      have hZ : (N : ℝ) ^ (1 / v ^ 2 : ℝ) / 2 ≤ z := by
        have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / v ^ 2 : ℝ))
        have hz2r : (2 : ℝ) ≤ z := by exact_mod_cast hz2
        linarith only [hfl, hz2r]
      have h1 := log_le_log (by positivity) hZ
      rw [log_div (rpow_pos_of_pos hN0 _).ne' (by norm_num), log_rpow hN0, one_div_mul_eq_div] at h1
      have h2 : log 2 ≤ log z := log_le_log (by norm_num) (by exact_mod_cast hz2)
      have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv0
      have hmul := mul_le_mul_of_nonneg_left (show log N / v ^ 2 ≤ 2 * log z by linarith only [h1, h2]) hv2.le
      rw [mul_div_cancel₀ _ hv2.ne'] at hmul; exact hmul.trans_eq (by ring)
    have h3le : log 3 ≤ log N := log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ N by omega))
    rw [log_mul (by norm_num) hN0.ne', hR4p, div_le_div_iff₀ (mul_pos hlogz (pow_pos hv0 4)) (sq_pos_of_pos hv0)]
    exact (mul_le_mul_of_nonneg_right (show log 3 + log N ≤ 4 * v ^ 2 * log z by linarith only [h3le, hlogN_le]) (sq_nonneg v)).trans_eq (by ring)
  have hε1 : 4 / v ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hv0)).mpr (by
    calc (4 : ℝ) ≤ 16 * 16 := by norm_num
      _ ≤ v * v := mul_le_mul hv16 hv16 (by norm_num) hv0.le
      _ = v ^ 2 := by ring)
  -- 1. Empirical measure and high-frequency unsmoothing on the whole AP `I`
  let μI : Measure ℤ := ∑ n ∈ I, Measure.dirac ((bigOmega (n + h) : ℤ) - bigOmega n)
  have hμI_fin : IsFiniteMeasure μI := by unfold μI; infer_instance
  have hintI {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : ℤ → F) :
      (∫ x, G x ∂μI) = ∑ n ∈ I, G ((bigOmega (n + h) : ℤ) - bigOmega n) := by
    rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]; simp only [integral_dirac]
  have hmassI : μI.real {m} =
      (((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
        (bigOmega (n + h) : ℤ) - bigOmega n = m).card : ℝ) := by
    rw [← integral_indicator_one (measurableSet_singleton m), hintI]
    simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply, sum_boole]
    congr 1; apply congrArg Finset.card; ext n; simp [I, and_assoc]
  have hsmI : smoothedPointMass μI η R m =
      ∑ n ∈ I, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m) := by
    rw [← integral_smoothingKernel_eq μI η (by linarith only [hR4]) m, hintI]
  have hcharI (a : ℝ) (ha : 1 / R ≤ |a|) (ha' : |a| ≤ 1 / 2) :
      ‖charFun (μI.map ((↑) : ℤ → ℝ)) (2 * π * a)‖ ≤ Bhigh * N * exp (-chigh * sqrt U) := by
    rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop), hintI]
    let f (n : ℕ) : ℂ := additiveChar (-a) (bigOmega n)
    let g (n : ℕ) : ℂ := additiveChar a (bigOmega n)
    have hfm : IsOneBoundedMultiplicative f := by
      refine ⟨by simp [f, bigOmega, additiveChar], fun n _ => (Complex.norm_exp_ofReal_mul_I _).le, fun x y hx hy _ => ?_⟩
      dsimp [f, bigOmega, additiveChar]
      rw [ArithmeticFunction.cardFactors_mul hx.ne' hy.ne', ← Complex.exp_add]; congr 1; push_cast; ring
    have hgm : IsOneBoundedMultiplicative g := by
      refine ⟨by simp [g, bigOmega, additiveChar], fun n _ => (Complex.norm_exp_ofReal_mul_I _).le, fun x y hx hy _ => ?_⟩
      dsimp [g, bigOmega, additiveChar]
      rw [ArithmeticFunction.cardFactors_mul hx.ne' hy.ne', ← Complex.exp_add]; congr 1; push_cast; ring
    have hgp : ∀ p : ℕ, p.Prime → ⌊U⌋₊ < p → g p = additiveChar a 1 := fun p hp _ => by
      simp [g, bigOmega, ArithmeticFunction.cardFactors_apply_prime hp]
    have hsum_eq : (∑ n ∈ I, Complex.exp (((2 * π * a : ℝ) : ℂ) * ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) : ℂ) * Complex.I)) =
        ∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then f n * g (n + h) else 0 := by
      rw [← sum_filter]; apply sum_congr rfl; intro n _
      dsimp [f, g, additiveChar]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsum_eq]; exact (hhighN h hh hhhN a ha ha' l b hl f g hfm hgm).2 hgp
  have hunsm := point_mass_unsmoothing μI η heven hone hoff hR4 (by positivity) hcharI m
  rw [hmassI, hsmI] at hunsm
  -- 2. Truncate `I` to `Q`-bounded profiles `B`
  let B := (badProfiles l h T).biUnion fun ac =>
    (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n
  have hBdisj : (badProfiles l h T : Set ((badPrimes l h → ℕ) × (badPrimes l h → ℕ))).PairwiseDisjoint
      fun ac => (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n := by
    intro ac₁ _ ac₂ _ hne; refine Finset.disjoint_left.mpr fun n hn1 hn2 => hne ?_
    have h1 := (mem_filter.mp hn1).2.2; have h2 := (mem_filter.mp hn2).2.2
    ext p
    · exact ((h1 p).1.symm.trans (h2 p).1)
    · exact ((h1 p).2.symm.trans (h2 p).2)
  have hBsub : B ⊆ I := fun n hn => by
    obtain ⟨_, _, hn'⟩ := mem_biUnion.mp hn; obtain ⟨hIco, hnb, _⟩ := mem_filter.mp hn'; exact mem_filter.mpr ⟨hIco, hnb⟩
  have hker_bdd (t : ℝ) : ‖smoothingKernel η R t‖ ≤ Bη := by
    dsimp only [smoothingKernel]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hR0).mpr (by linarith only [hR4]))).trans
      (SchwartzMap.norm_le_seminorm ℝ _ _)
  have htrunc_err : ‖(∑ n ∈ I, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m)) -
      ∑ n ∈ B, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m)‖ ≤
      4 * Bη * (q : ℝ) * N / U ^ (5 / 8 : ℝ) := by
    rw [← Finset.sum_sdiff hBsub, add_sub_cancel_right]
    refine (norm_sum_le ..).trans ((sum_le_sum fun n _ => hker_bdd _).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have hdiff_sub : I \ B ⊆ (Ico N (2 * N)).filter fun n : ℕ =>
        ¬ ∃ ac ∈ badProfiles l h T, hasBadProfile l h ac.1 ac.2 n := fun n hn => by
      obtain ⟨hnI, hnB⟩ := mem_sdiff.mp hn; obtain ⟨hIco, hnb⟩ := mem_filter.mp hnI
      exact mem_filter.mpr ⟨hIco, fun ⟨ac, hac, hprof⟩ => hnB (mem_biUnion.mpr ⟨ac, hac, mem_filter.mpr ⟨hIco, hnb, hprof⟩⟩)⟩
    have hcard : ((I \ B).card : ℝ) ≤ 2 * (q : ℝ) * ((N : ℝ) / T + 1) := by
      have h1 : (I \ B).card ≤ 2 * q * (N / T + 1) :=
        (card_le_card hdiff_sub).trans (card_unbounded_badProfile_Ico_le (by omega) (by omega))
      have h2 : ((I \ B).card : ℝ) ≤ (2 * q * (N / T + 1) : ℕ) := by exact_mod_cast h1
      have hdiv : ((N / T : ℕ) : ℝ) ≤ (N : ℝ) / (T : ℝ) := Nat.cast_div_le
      push_cast at h2; nlinarith only [h2, hdiv, Nat.cast_nonneg (α := ℝ) q]
    have hTN : (T : ℝ) ≤ (N : ℝ) := by
      have hlogN : log N = exp U := (exp_log (log_pos hN1)).symm
      have hU2 : 2 * U ^ 2 ≤ exp U := by
        have hsum := Real.sum_le_exp_of_nonneg hUpos.le 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        norm_num at hsum
        nlinarith only [hsum, hU16, sq_nonneg U]
      have h3 : log N ≤ (N : ℝ) := (log_le_sub_one_of_pos hN0).trans (by linarith only [])
      linarith only [hThi, hU2, hlogN, h3]
    have h1NT : (1 : ℝ) ≤ (N : ℝ) / (T : ℝ) := (one_le_div (by positivity)).mpr hTN
    have hU2_58 : U ^ (5 / 8 : ℝ) ≤ U ^ 2 := by
      rw [show U ^ 2 = U ^ (2 : ℝ) by norm_cast]
      exact rpow_le_rpow_of_exponent_le (by linarith only [hU16]) (by norm_num)
    have hnum_nn : 0 ≤ 4 * Bη * (q : ℝ) * (N : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBη) (Nat.cast_nonneg q)) hN0.le
    calc ((I \ B).card : ℝ) * Bη
        ≤ (2 * (q : ℝ) * ((N : ℝ) / T + (N : ℝ) / T)) * Bη :=
          mul_le_mul_of_nonneg_right
            (hcard.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1NT)
              (mul_nonneg (by norm_num) (Nat.cast_nonneg q)))) hBη
      _ = 4 * Bη * (q : ℝ) * N / T := by ring
      _ ≤ 4 * Bη * (q : ℝ) * N / U ^ (5 / 8 : ℝ) :=
          div_le_div_of_nonneg_left hnum_nn h58pos (hU2_58.trans hTlo)
  -- 3. Sum per-profile transfer bounds over `ac ∈ badProfiles l h T`
  let M := primeModelSum .total (fun p : P => (p : ℕ))
  have hsum_R_le : ∑ ac ∈ badProfiles l h T, ((badValidResidues l h b ac.1 ac.2).card : ℝ) ≤
      Cprof * v ^ (96 * q) := by
    have hpt (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) (hac : ac ∈ badProfiles l h T) :
        ((badValidResidues l h b ac.1 ac.2).card : ℝ) ≤ (l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * U ^ 2) ^ q := by
      have h1 : (badValidResidues l h b ac.1 ac.2).card ≤ badProfileMod l h ac.1 ac.2 :=
        (card_le_card (filter_subset _ Finset.univ)).trans (by simp)
      have h2 := h1.trans (badProfileMod_le hl hh hac)
      rw [max_eq_left (by omega : 1 ≤ T)] at h2
      have h3 : ((badValidResidues l h b ac.1 ac.2).card : ℝ) ≤ (l : ℝ) * ((l * h : ℕ) : ℝ) * (T : ℝ) ^ q := by exact_mod_cast h2
      exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg T) hThi q) (by positivity))
    have hcard_p : ((badProfiles l h T).card : ℝ) ≤ (3 * U ^ 2) ^ (2 * q) := by
      have h1 : ((badProfiles l h T).card : ℝ) ≤ ((T + 1 : ℕ) : ℝ) ^ (2 * q) := by exact_mod_cast card_badProfiles_le l h T
      have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 3 * U ^ 2 := by push_cast; nlinarith only [hThi, hU16]
      exact h1.trans (pow_le_pow_left₀ (by positivity) hT1 _)
    calc ∑ ac ∈ badProfiles l h T, ((badValidResidues l h b ac.1 ac.2).card : ℝ)
        ≤ ((badProfiles l h T).card : ℝ) * ((l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * U ^ 2) ^ q) :=
          (sum_le_sum hpt).trans (by rw [sum_const, nsmul_eq_mul])
      _ ≤ (3 * U ^ 2) ^ (2 * q) * ((l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * U ^ 2) ^ q) :=
          mul_le_mul_of_nonneg_right hcard_p (by positivity)
      _ ≤ Cprof * v ^ (96 * q) := by
          have hU2v : U ^ 2 = v ^ 32 := by rw [hU16p, ← pow_mul]
          have hpow1 : (3 * U ^ 2) ^ (2 * q) * (2 * U ^ 2) ^ q = 3 ^ (2 * q) * 2 ^ q * (v ^ 32) ^ (3 * q) := by
            rw [hU2v, mul_pow, mul_pow, show 3 * q = 2 * q + q by omega, pow_add]; ring
          have hbase : (3 : ℝ) ^ (2 * q) * 2 ^ q ≤ (6 : ℝ) ^ (3 * q) := by
            rw [pow_mul (3 : ℝ) 2 q, pow_mul (6 : ℝ) 3 q, ← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (by norm_num) q
          have hv96 : (v ^ 32) ^ (3 * q) = v ^ (96 * q) := by rw [← pow_mul]; congr 1; omega
          have heq : (3 * U ^ 2) ^ (2 * q) * ((l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * U ^ 2) ^ q) =
              (l : ℝ) * ((l * h : ℕ) : ℝ) * (3 ^ (2 * q) * 2 ^ q) * v ^ (96 * q) := by
            calc (3 * U ^ 2) ^ (2 * q) * ((l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * U ^ 2) ^ q)
                = (l : ℝ) * ((l * h : ℕ) : ℝ) * ((3 * U ^ 2) ^ (2 * q) * (2 * U ^ 2) ^ q) := by ring
              _ = (l : ℝ) * ((l * h : ℕ) : ℝ) * (3 ^ (2 * q) * 2 ^ q * (v ^ 32) ^ (3 * q)) := by rw [hpow1]
              _ = (l : ℝ) * ((l * h : ℕ) : ℝ) * (3 ^ (2 * q) * 2 ^ q) * v ^ (96 * q) := by rw [hv96]; ring
          rw [heq]; dsimp only [Cprof]; gcongr
  have hw_bounds := sum_badProfileWeight_bounds hl hh (by omega : 1 ≤ T) b
  have hw_le : ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2 ≤ 1 / (l : ℝ) := by linarith only [hw_bounds.1]
  have he1' : v ^ (96 * q) * exp (-ctr * v) ≤ 1 / U ^ (5 / 8 : ℝ) := by
    change 1 ≤ exp (ctr * v) / v ^ ((96 * q + 10 : ℕ) : ℝ) at he1
    rw [rpow_natCast, le_div_iff₀ (pow_pos hv0 _), one_mul, pow_add] at he1
    rw [h58, neg_mul, exp_neg, one_div, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
      inv_mul_eq_div, le_div_iff₀ (pow_pos hv0 10)]
    exact he1
  have he2' : exp (-chigh * sqrt U) ≤ 1 / U ^ (5 / 8 : ℝ) := by
    change 1 ≤ exp (chigh * sqrt U) / (sqrt U) ^ (5 / 4 : ℝ) at he2
    have hp : (sqrt U) ^ (5 / 4 : ℝ) = U ^ (5 / 8 : ℝ) := by rw [sqrt_eq_rpow, ← rpow_mul hUpos.le]; norm_num
    rw [hp, le_div_iff₀ h58pos, one_mul] at he2
    rw [neg_mul, exp_neg, one_div]; exact inv_anti₀ h58pos he2
  have hB_transfer : ‖(∑ n ∈ B, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m)) -
      ∑ ac ∈ badProfiles l h T, ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) *
        smoothedPointMass M η R (m - badProfileBigOmegaShift ac.1 ac.2)‖ ≤
      (Cprof * (Bη * Ktr + 4 * Kper * Ktr) + 16 * Kper * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) := by
    rw [show ∑ n ∈ B, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m) =
        ∑ ac ∈ badProfiles l h T, ∑ n ∈ (Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n),
          smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m) from sum_biUnion hBdisj,
      ← sum_sub_distrib]
    have hpt (ac) (hac : ac ∈ badProfiles l h T) :=
      shifted_bigOmega_profile_bound (b := b) (m := m) hKtr.le hKper hBmod hN1 hU16 hv16 hR4 hU16p h58
        hvN8 hz2 hzle hl hh hhN (by omega) hN16 hThi hMN8 hε_le hε1 hper htr hmodN hac
    refine (norm_sum_le ..).trans ((sum_le_sum hpt).trans ?_)
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
    have h1 : (∑ ac ∈ badProfiles l h T, ((badValidResidues l h b ac.1 ac.2).card : ℝ)) *
        (Bη * Ktr + 4 * Kper * Ktr) * N * exp (-ctr * v) ≤
        Cprof * (Bη * Ktr + 4 * Kper * Ktr) * N / U ^ (5 / 8 : ℝ) := by
      have hK_nn : 0 ≤ Bη * Ktr + 4 * Kper * Ktr := add_nonneg (mul_nonneg hBη hKtr.le) (by positivity)
      calc _ ≤ (Cprof * v ^ (96 * q)) * (Bη * Ktr + 4 * Kper * Ktr) * N * exp (-ctr * v) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_R_le hK_nn) hN0.le) (exp_pos _).le
        _ = Cprof * (Bη * Ktr + 4 * Kper * Ktr) * N * (v ^ (96 * q) * exp (-ctr * v)) := by ring
        _ ≤ Cprof * (Bη * Ktr + 4 * Kper * Ktr) * N * (1 / U ^ (5 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left he1' (mul_nonneg (mul_nonneg hCprof.le hK_nn) hN0.le)
        _ = _ := by ring
    have h2 : (∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2) * (16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ)) ≤
        16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ) :=
      mul_le_of_le_one_left (by positivity) (hw_le.trans (div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)))
    linarith only [h1, h2, show (Cprof * (Bη * Ktr + 4 * Kper * Ktr) + 16 * Kper * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) =
      Cprof * (Bη * Ktr + 4 * Kper * Ktr) * N / U ^ (5 / 8 : ℝ) + 16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ) by ring]
  -- 4. Compare main term to `(N / l) * G_U(m)`
  have hmain_err := shifted_bigOmega_main_err (η := η) (h := h) (l := l) (b := b) (m := m)
    hKsm hBmod hN0 hU16 hv16 hR4 hU16p hR4p h58 hl hh (by omega : 1 ≤ T) hT2 hTlo hThi hlogTU
    (fun M _ => hsm M) hmodN
  -- 5. Combine all bounds
  have htotal : ‖((((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
      (bigOmega (n + h) : ℤ) - bigOmega n = m).card : ℝ) : ℂ) - ((N : ℂ) / l) * (gaussianDensity U m : ℂ)‖ ≤
      (Cdyad / (l : ℝ)) * N / U ^ (5 / 8 : ℝ) := by
    have htri1 := norm_sub_le_norm_sub_add_norm_sub
      ((((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ (bigOmega (n + h) : ℤ) - bigOmega n = m).card : ℝ) : ℂ)
      (∑ n ∈ I, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m))
      (((N : ℂ) / l) * (gaussianDensity U m : ℂ))
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (∑ n ∈ I, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m))
      (∑ n ∈ B, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m))
      (((N : ℂ) / l) * (gaussianDensity U m : ℂ))
    have htri3 := norm_sub_le_norm_sub_add_norm_sub
      (∑ n ∈ B, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m))
      (∑ ac ∈ badProfiles l h T, ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) *
        smoothedPointMass M η R (m - badProfileBigOmegaShift ac.1 ac.2))
      (((N : ℂ) / l) * (gaussianDensity U m : ℂ))
    have h1 : Mη * (Bhigh * N * exp (-chigh * sqrt U)) ≤ Mη * Bhigh * N / U ^ (5 / 8 : ℝ) := by
      calc _ ≤ Mη * (Bhigh * N * (1 / U ^ (5 / 8 : ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2' (by positivity)) hMη
        _ = _ := by ring
    have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
    have heq : (Cdyad / (l : ℝ)) * N / U ^ (5 / 8 : ℝ) =
        Mη * Bhigh * N / U ^ (5 / 8 : ℝ) + 4 * Bη * (q : ℝ) * N / U ^ (5 / 8 : ℝ) +
        (Cprof * (Bη * Ktr + 4 * Kper * Ktr) + 16 * Kper * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) +
        (((N : ℝ) / l) * ((Ksm * (Bmod + 1) + 4 * (q : ℝ)) / U ^ (5 / 8 : ℝ)) + 4 * (q : ℝ) * N / U ^ (5 / 8 : ℝ)) +
        (N : ℝ) / ((l : ℝ) * U ^ (5 / 8 : ℝ)) := by dsimp only [Cdyad]; field_simp [hlpos.ne', h58pos.ne']; ring
    have hrem : 0 ≤ (N : ℝ) / ((l : ℝ) * U ^ (5 / 8 : ℝ)) := by positivity
    linarith only [htri1, htri2, htri3, hunsm, htrunc_err, hB_transfer, hmain_err, h1, heq, hrem]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htotal
  rw [show (((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
      (bigOmega (n + h) : ℤ) - bigOmega n = m).card : ℝ) / N - (1 / (l : ℝ)) * gaussianDensity U m =
      ((((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
      (bigOmega (n + h) : ℤ) - bigOmega n = m).card : ℝ) - ((N : ℝ) / l) * gaussianDensity U m) / N by
        field_simp [hN0.ne'], abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  exact htotal.trans_eq (by ring)


end
end AllScalesEPSElliott
