import AllScalesEPSElliott.Applications.ShiftedOmegaModel
import AllScalesEPSElliott.Stage2Elliott.IntervalPhaseDecay
import AllScalesEPSElliott.Assembly.FourierAssembly
import AllScalesEPSElliott.LowFrequency.DyadicSmoothing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
All-scales moving-shift & arithmetic-progression local limit theorem for `ω(n + h) - ω(n)`:
For every fixed arithmetic progression `n ≡ b (mod l)` (`l ≥ 1`), there exist `c_h > 0`
and `K > 0` such that for all sufficiently large `X`, uniformly over all moving shifts
`1 ≤ h ≤ exp (c_h * √(log log X))` and all `m ∈ ℤ`,
  `|(l / X) * #{1 ≤ n ≤ X : n ≡ b [ZMOD l] ∧ ω(n + h) - ω(n) = m} - G_U(m)| ≤ K / U^{5/8}`,
where `U = log (log X)` and `G_U(m) = exp(-m² / (4U)) / (2 √(π U))`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-- Dyadic version of the moving-shift & AP LLT for `ω(n + h) - ω(n)`. -/
theorem shifted_omega_dyadic_llt (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) (l : ℕ) (hl : 1 ≤ l) (b : ℤ) :
    ∃ ch > (0 : ℝ), ∃ Cdyad > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ i : ℕ × ℤ, (1 ≤ i.1 ∧ (i.1 : ℝ) ≤ exp (ch * sqrt (log (log N)))) →
        let U := log (log N)
        |(((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
            (omega (n + i.1) : ℤ) - omega n = i.2).card : ℝ) / N -
          (1 / (l : ℝ)) * gaussianDensity U i.2| ≤ (Cdyad / (l : ℝ)) / U ^ (5 / 8 : ℝ) := by
  have hF := proved_fundamental_sieve_input
  have hT := proved_smooth_number_tail_input
  have hM := proved_mertens_input
  obtain ⟨η, heven, hone, hoff, _⟩ := exists_eps_cutoff
  obtain ⟨Ktr, hKtr, ctr, hctr, htr⟩ := shiftedPair_dyadic_test_transfer hF hT
  obtain ⟨Kper, hKper, hper⟩ := smoothingKernel_perturb η
  obtain ⟨Ksm, hKsm, hsm⟩ := smoothed_lattice_gaussian_error η (hone 0 (by norm_num)) hoff
  obtain ⟨chigh, hchigh, ch₀, hch₀, Bhigh, hBhigh, hhigh⟩ := dyadic_high_frequency_symmetric hθ hV hMRT h007
  let ch : ℝ := min ch₀ 1
  have hch : 0 < ch := lt_min hch₀ one_pos
  obtain ⟨Bmod, hBmod, hmod⟩ := shifted_omega_model_llt hM l hl hch
  let Bη := (SchwartzMap.seminorm ℝ 0 0) (𝓕 η)
  let Mη := 1 + SchwartzMap.seminorm ℝ 0 0 η
  have hBη : 0 ≤ Bη := apply_nonneg _ _
  have hMη : 0 ≤ Mη := by dsimp [Mη]; positivity
  let Cdyad : ℝ := (l : ℝ) * (Mη * Bhigh + Bη * Ktr + 4 * Kper * (Ktr + 4 * (Bmod + 1))) +
      Ksm * (Bmod + 1) + (l.primeFactors.card : ℝ) + 1
  have hCdyad : 0 < Cdyad := by
    have h1 : 0 ≤ (l : ℝ) * (Mη * Bhigh + Bη * Ktr + 4 * Kper * (Ktr + 4 * (Bmod + 1))) := by positivity
    have h2 : 0 ≤ Ksm * (Bmod + 1) := by positivity
    have h3 : (0 : ℝ) ≤ (l.primeFactors.card : ℝ) := Nat.cast_nonneg _
    change 0 < (l : ℝ) * (Mη * Bhigh + Bη * Ktr + 4 * Kper * (Ktr + 4 * (Bmod + 1))) +
      Ksm * (Bmod + 1) + (l.primeFactors.card : ℝ) + 1
    linarith only [h1, h2, h3]
  refine ⟨ch, hch, Cdyad, hCdyad, ?_⟩
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hvt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hut
  have hrt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hut
  have hst := tendsto_sqrt_atTop.comp hut
  have hexp1 := ((tendsto_exp_mul_div_rpow_atTop 10 ctr hctr).comp hvt).eventually_ge_atTop 1
  have hexp2 := ((tendsto_exp_mul_div_rpow_atTop (5 / 4) chigh hchigh).comp hst).eventually_ge_atTop 1
  have hlpow : ∀ᶠ N : ℕ in atTop, (l : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hnat).eventually_ge_atTop (l : ℝ)
  filter_upwards [hmod, hhigh, lowPrimeZ_tendsto_atTop.eventually_ge_atTop 2,
    hvt.eventually_ge_atTop 16, hrt.eventually_gt_atTop 4, hut.eventually_ge_atTop 16,
    hexp1, hexp2, hlpow, eventually_ge_atTop (16 : ℕ)]
    with N hmodN hhighN hz2_r hv16 hR4 hU16 he1 he2 hlN hN16 ⟨h, m⟩ ⟨hh, hhB⟩
  intro U
  let v := U ^ (1 / 16 : ℝ); let R := U ^ (1 / 4 : ℝ); let z := ⌊(N : ℝ) ^ (1 / v ^ 2 : ℝ)⌋₊
  change 16 ≤ U at hU16; change 16 ≤ v at hv16; change 4 < R at hR4
  let P := shiftedPrimes z l h; let Δ := omegaAPShift l h b; let m' := m - Δ
  let I := (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hUpos : 0 < U := by linarith only [hU16]
  have hv0 : 0 < v := rpow_pos_of_pos hUpos _
  have hR0 : 0 < R := by linarith only [hR4]
  have hz2 : 2 ≤ z := by exact_mod_cast hz2_r
  have hzle : (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) := Nat.floor_le (rpow_nonneg hN0.le _)
  have hvpow (k : ℕ) : v ^ k = U ^ ((1 / 16 : ℝ) * k) := by dsimp [v]; rw [← rpow_mul_natCast hUpos.le]
  have hU16p : U = v ^ 16 := by rw [hvpow]; norm_num
  have hR4p : R = v ^ 4 := by dsimp [R]; rw [hvpow]; norm_num
  have hrt8 : sqrt U = v ^ 8 := by rw [hvpow, sqrt_eq_rpow]; norm_num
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
  have hhN : h ≤ N := by
    have h1 : ch * sqrt U ≤ U := by
      have hch1 : ch ≤ 1 := min_le_right ..
      have hrt1 : sqrt U ≤ U := sqrt_le_self_iff.mpr (Or.inr (by linarith only [hU16]))
      exact (mul_le_mul hch1 hrt1 (sqrt_nonneg U) zero_le_one).trans_eq (one_mul U)
    have h2 : exp (ch * sqrt U) ≤ log N := (exp_le_exp.mpr h1).trans_eq (exp_log (log_pos hN1))
    have h3 : log N ≤ (N : ℝ) := (log_le_sub_one_of_pos hN0).trans (by linarith only [])
    exact_mod_cast (hhB.trans (h2.trans h3))
  have hε_le : log (3 * N) / (log z * R) ≤ 4 / v ^ 2 := by
    have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlogN_le : log N ≤ 2 * v ^ 2 * log z := by
      have hZ : (N : ℝ) ^ (1 / v ^ 2 : ℝ) / 2 ≤ z := by
        have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / v ^ 2 : ℝ))
        have hz2r : (2 : ℝ) ≤ z := by exact_mod_cast hz2
        linarith only [hfl, hz2r]
      have h1 := log_le_log (by positivity) hZ
      rw [log_div (rpow_pos_of_pos hN0 _).ne' (by norm_num), log_rpow hN0] at h1
      have h2 : log 2 ≤ log z := log_le_log (by norm_num) (by exact_mod_cast hz2)
      have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv0
      rw [one_div_mul_eq_div] at h1
      have hmul := mul_le_mul_of_nonneg_left (show log N / v ^ 2 ≤ 2 * log z by linarith only [h1, h2]) hv2.le
      rw [mul_div_cancel₀ _ hv2.ne'] at hmul
      exact hmul.trans_eq (by ring)
    have h3le : log 3 ≤ log N := log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ N by omega))
    rw [log_mul (by norm_num) hN0.ne', hR4p, div_le_div_iff₀ (mul_pos hlogz (pow_pos hv0 4)) (sq_pos_of_pos hv0)]
    have hsum : log 3 + log N ≤ 4 * v ^ 2 * log z := by linarith only [h3le, hlogN_le]
    exact (mul_le_mul_of_nonneg_right hsum (sq_nonneg v)).trans_eq (by ring)
  have hε1 : 4 / v ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hv0)).mpr (by
    calc (4 : ℝ) ≤ 16 * 16 := by norm_num
      _ ≤ v * v := mul_le_mul hv16 hv16 (by norm_num) hv0.le
      _ = v ^ 2 := by ring)
  -- 1. Empirical measure and high-frequency unsmoothing
  let μI : Measure ℤ := ∑ n ∈ I, Measure.dirac ((omega (n + h) : ℤ) - omega n)
  have hμI_fin : IsFiniteMeasure μI := by unfold μI; infer_instance
  have hintI {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : ℤ → F) :
      (∫ x, G x ∂μI) = ∑ n ∈ I, G ((omega (n + h) : ℤ) - omega n) := by
    rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]; simp only [integral_dirac]
  have hmassI : μI.real {m} =
      (((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
        (omega (n + h) : ℤ) - omega n = m).card : ℝ) := by
    rw [← integral_indicator_one (measurableSet_singleton m), hintI]
    simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply, sum_boole]
    congr 1; apply congrArg Finset.card; ext n; simp [I, and_assoc]
  have hsmI : smoothedPointMass μI η R m =
      ∑ n ∈ I, smoothingKernel η R ((((omega (n + h) : ℤ) - omega n : ℤ) : ℝ) - m) := by
    rw [← integral_smoothingKernel_eq μI η (by linarith) m, hintI]
  have hcharI (a : ℝ) (ha : 1 / R ≤ |a|) (ha' : |a| ≤ 1 / 2) :
      ‖charFun (μI.map ((↑) : ℤ → ℝ)) (2 * π * a)‖ ≤ Bhigh * N * exp (-chigh * sqrt U) := by
    rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop), hintI]
    let f (n : ℕ) : ℂ := additiveChar (-a) (omega n)
    let g (n : ℕ) : ℂ := additiveChar a (omega n)
    have hfm : IsOneBoundedMultiplicative f := by
      refine ⟨by simp [f, omega, additiveChar], fun n _ => (Complex.norm_exp_ofReal_mul_I _).le, fun x y hx hy hco => ?_⟩
      dsimp [f, omega, additiveChar]; rw [Nat.primeFactors_mul hx.ne' hy.ne',
        card_union_of_disjoint hco.disjoint_primeFactors, ← Complex.exp_add]; congr 1; push_cast; ring
    have hgm : IsOneBoundedMultiplicative g := by
      refine ⟨by simp [g, omega, additiveChar], fun n _ => (Complex.norm_exp_ofReal_mul_I _).le, fun x y hx hy hco => ?_⟩
      dsimp [g, omega, additiveChar]; rw [Nat.primeFactors_mul hx.ne' hy.ne',
        card_union_of_disjoint hco.disjoint_primeFactors, ← Complex.exp_add]; congr 1; push_cast; ring
    have hgp : ∀ p : ℕ, p.Prime → ⌊U⌋₊ < p → g p = additiveChar a 1 := fun p hp _ => by
      simp [g, omega, hp.primeFactors]
    have hsum_eq : (∑ n ∈ I, Complex.exp (((2 * π * a : ℝ) : ℂ) * ((((omega (n + h) : ℤ) - omega n : ℤ) : ℝ) : ℂ) * Complex.I)) =
        ∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then f n * g (n + h) else 0 := by
      rw [← sum_filter]; apply sum_congr rfl; intro n _
      dsimp [f, g, additiveChar]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsum_eq]
    have hhB0 : (h : ℝ) ≤ exp (ch₀ * sqrt U) := hhB.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left ..) (sqrt_nonneg U)))
    exact (hhighN h hh hhB0 a ha ha' l b hl f g hfm hgm).2 hgp
  have hunsm := point_mass_unsmoothing μI η heven hone hoff hR4 (by positivity) hcharI m
  rw [hmassI, hsmI] at hunsm
  -- 2. Transfer smoothed sum to `M := primeModelSum .distinct (fun p : P => p)`
  let M := primeModelSum .distinct (fun p : P => (p : ℕ))
  have hPprime : ∀ p : P, ((p : ℕ)).Prime := fun p => Nat.prime_of_mem_primesLE (mem_filter.mp p.2).1
  have hMmap := independentJumpLaw_map_sign_sum (fun p : P => (p : ℕ)) hPprime
  let μJ := independentJumpLaw .total (fun p : P => (p : ℕ))
  let probs (p : P) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hPprime p).two_le))
  have hμJ : IsProbabilityMeasure μJ := by unfold μJ independentJumpLaw; infer_instance
  have hMprob : IsProbabilityMeasure M := by
    dsimp [M]; rw [← hMmap]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr hμJ
  let Fker (x : P → ℤ) : ℂ := smoothingKernel η R (((∑ p : P, intSign (x p) : ℤ) : ℝ) - m')
  let Fenv (x : P → ℤ) : ℂ := (latticeEnvelope R ((∑ p : P, intSign (x p)) - m') : ℂ)
  have hFker_bdd (x : P → ℤ) : ‖Fker x‖ ≤ Bη := by
    dsimp [Fker, smoothingKernel]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hR0).mpr (by linarith))).trans
      (SchwartzMap.norm_le_seminorm ℝ _ _)
  have hFenv_bdd (x : P → ℤ) : ‖Fenv x‖ ≤ 1 := by
    dsimp [Fenv]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by dsimp [latticeEnvelope]; positivity)]
    rw [latticeEnvelope, div_le_one (by positivity)]
    have h1 : R ≤ R + |(((∑ p : P, intSign (x p)) - m' : ℤ) : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
    calc R = R * 1 := (mul_one R).symm
      _ ≤ (R + |(((∑ p : P, intSign (x p)) - m' : ℤ) : ℝ)|) * (R + |(((∑ p : P, intSign (x p)) - m' : ℤ) : ℝ)|) :=
          mul_le_mul h1 (by linarith only [hR4, h1]) zero_le_one (by linarith only [hR4, h1])
      _ = (R + |(((∑ p : P, intSign (x p)) - m' : ℤ) : ℝ)|) ^ 2 := (sq _).symm
  have htr_ker := htr (b := b) hN1 hv16 hvN8 hz2 hzle hl hlN hh hhN Fker hBη hFker_bdd
  have htr_env := htr (b := b) hN1 hv16 hvN8 hz2 hzle hl hlN hh hhN Fenv zero_le_one hFenv_bdd
  have hint_ker : (∫ x, Fker x ∂μJ) = smoothedPointMass M η R m' := by
    rw [← integral_smoothingKernel_eq M η (by linarith only [hR4]) m']
    dsimp [M]; rw [← hMmap,
      integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have hMcap (k : ℤ) : M.real {k} ≤ (Bmod + 1) / v ^ 8 := by
    have hm := hmodN h hh hhB k
    have hE : exp (-((k : ℝ) ^ 2) / (4 * U)) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hpi : 1 ≤ 2 * sqrt π := by have := Real.one_le_sqrt.mpr (by linarith only [pi_gt_three] : (1 : ℝ) ≤ π); linarith only [this]
    have hg : latticeGaussianMass U k ≤ 1 / v ^ 8 := by
      rw [latticeGaussianMass, sqrt_mul pi_nonneg, hrt8, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc exp (-((k : ℝ) ^ 2) / (4 * U)) * v ^ 8 ≤ 1 * v ^ 8 := mul_le_mul_of_nonneg_right hE (pow_nonneg hv0.le 8)
        _ ≤ (2 * sqrt π) * v ^ 8 := mul_le_mul_of_nonneg_right hpi (pow_nonneg hv0.le 8)
        _ = 2 * (sqrt π * v ^ 8) := by ring
    have hBm : Bmod / U ≤ Bmod / v ^ 8 := by
      rw [hU16p]; exact div_le_div_of_nonneg_left hBmod.le (pow_pos hv0 8) (pow_le_pow_right₀ (by linarith only [hv16]) (by decide))
    linarith only [(abs_le.mp hm).2, hg, hBm, show (Bmod + 1) / v ^ 8 = Bmod / v ^ 8 + 1 / v ^ 8 by ring]
  have hint_env : ‖∫ x, Fenv x ∂μJ‖ ≤ 4 * (Bmod + 1) / v ^ 8 := by
    have heq : (∫ x, Fenv x ∂μJ) = ((∫ k : ℤ, latticeEnvelope R (k - m') ∂M : ℝ) : ℂ) := by
      dsimp only [M, Fenv, μJ]
      rw [← hMmap, integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      exact integral_ofReal
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => by dsimp [latticeEnvelope]; positivity)]
    obtain ⟨hsE, hsumE⟩ := latticeEnvelope_bound (by linarith only [hR4] : 1 ≤ R)
    have hintM : Integrable (fun k : ℤ => latticeEnvelope R (k - m')) M :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [latticeEnvelope]; positivity), latticeEnvelope, div_le_one (by positivity)]
        have h1 : R ≤ R + |(((k - m' : ℤ) : ℝ))| := le_add_of_nonneg_right (abs_nonneg _)
        calc R = R * 1 := (mul_one R).symm
          _ ≤ (R + |(((k - m' : ℤ) : ℝ))|) * (R + |(((k - m' : ℤ) : ℝ))|) :=
              mul_le_mul h1 (by linarith only [hR4, h1]) zero_le_one (by linarith only [hR4, h1])
          _ = (R + |(((k - m' : ℤ) : ℝ))|) ^ 2 := (sq _).symm)
    rw [integral_countable hintM]
    have H := (Equiv.addLeft m').tsum_eq (fun k : ℤ => M.real {k} • latticeEnvelope R (k - m'))
    simp only [Equiv.coe_addLeft, add_sub_cancel_left, smul_eq_mul] at H ⊢; rw [← H]
    have hpt (k : ℤ) : M.real {m' + k} * latticeEnvelope R k ≤ ((Bmod + 1) / v ^ 8) * latticeEnvelope R k :=
      mul_le_mul_of_nonneg_right (hMcap _) (by dsimp [latticeEnvelope]; positivity)
    have hss := (hsE.mul_left ((Bmod + 1) / v ^ 8)).of_nonneg_of_le (fun k => mul_nonneg measureReal_nonneg (by dsimp [latticeEnvelope]; positivity)) hpt
    refine (hss.tsum_le_tsum hpt (hsE.mul_left _)).trans ?_
    rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left hsumE (by positivity)).trans_eq (by ring)
  have hpert_sum : ‖(∑ n ∈ I, smoothingKernel η R ((((omega (n + h) : ℤ) - omega n : ℤ) : ℝ) - m)) -
      ∑ n ∈ I, Fker (shiftedSmoothState z l h (shiftedSmoothPair z l h n))‖ ≤
      Kper * (4 / v ^ 2) * ((N : ℝ) * (4 * (Bmod + 1) / v ^ 8) + Ktr * N * exp (-ctr * v)) := by
    rw [← sum_sub_distrib]; refine (norm_sum_le ..).trans ?_
    have hpt (n : ℕ) (hn : n ∈ I) :
        ‖smoothingKernel η R ((((omega (n + h) : ℤ) - omega n : ℤ) : ℝ) - m) -
          Fker (shiftedSmoothState z l h (shiftedSmoothPair z l h n))‖ ≤
        Kper * (4 / v ^ 2) * latticeEnvelope R ((∑ p : P, intSign (shiftedSmoothState z l h (shiftedSmoothPair z l h n) p)) - m') := by
      obtain ⟨hIco, hnb⟩ := mem_filter.mp hn; obtain ⟨hnlo, hnhi⟩ := mem_Ico.mp hIco
      let j : ℤ := (∑ p : P, intSign (shiftedSmoothState z l h (shiftedSmoothPair z l h n) p)) - m'
      let err : ℝ := ((((omega (n + h) : ℤ) - omega n - Δ : ℤ) : ℝ) -
        ((∑ p : P, intSign (shiftedSmoothState z l h (shiftedSmoothPair z l h n) p) : ℤ) : ℝ))
      have harg : ((((omega (n + h) : ℤ) - omega n : ℤ) : ℝ) - m) = (j : ℝ) + err := by
        dsimp only [j, err, m']; push_cast; ring
      have hj : ((∑ p : P, intSign (shiftedSmoothState z l h (shiftedSmoothPair z l h n) p) : ℤ) : ℝ) - m' = (j : ℝ) := by
        dsimp only [j]; push_cast; rfl
      have herr_le : |err / R| ≤ 4 / v ^ 2 := by
        rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
        have hsp : |err| ≤ log (3 * N) / log z :=
          omega_shifted_split (by omega) hz2 hl hh hhN hnlo hnhi hnb
        calc |err| ≤ log (3 * N) / log z := hsp
          _ = (log (3 * N) / (log z * R)) * R := by field_simp [hR0.ne']
          _ ≤ (4 / v ^ 2) * R := mul_le_mul_of_nonneg_right hε_le hR0.le
      dsimp only [Fker]
      rw [harg, hj]
      have hp := hper hR0 j err (herr_le.trans hε1)
      have hLnn : 0 ≤ latticeEnvelope R j := by dsimp only [latticeEnvelope]; positivity
      exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herr_le hKper) hLnn)
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hreal_env : (∑ n ∈ I, latticeEnvelope R ((∑ p : P, intSign (shiftedSmoothState z l h (shiftedSmoothPair z l h n) p)) - m')) =
        ‖∑ n ∈ I, Fenv (shiftedSmoothState z l h (shiftedSmoothPair z l h n))‖ := by
      dsimp only [Fenv]; rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sum_nonneg fun _ _ => by dsimp only [latticeEnvelope]; positivity)]
    rw [hreal_env]
    have htr2 := (norm_sub_norm_le _ _).trans htr_env
    have hNl : ‖((N : ℂ) / l) * ∫ x, Fenv x ∂μJ‖ ≤ (N : ℝ) * (4 * (Bmod + 1) / v ^ 8) := by
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      calc (N : ℝ) / l * ‖∫ x, Fenv x ∂μJ‖ ≤ (N : ℝ) * ‖∫ x, Fenv x ∂μJ‖ :=
            mul_le_mul_of_nonneg_right (div_le_self hN0.le (by exact_mod_cast hl)) (norm_nonneg _)
        _ ≤ (N : ℝ) * (4 * (Bmod + 1) / v ^ 8) := mul_le_mul_of_nonneg_left hint_env hN0.le
    linarith only [htr2, hNl]
  -- 3. Compare smoothed model `smoothedPointMass M η R m'` with `gaussianDensity U m`
  have hsm_err : ‖smoothedPointMass M η R m' - (gaussianDensity U m : ℂ)‖ ≤
      (Ksm * (Bmod + 1) + (l.primeFactors.card : ℝ)) / U ^ (5 / 8 : ℝ) := by
    have h1 := hsm M hUpos (by linarith only [hR4] : 2 < R) (by positivity : 0 ≤ Bmod / U) (hmodN h hh hhB) m'
    have h2 : |latticeGaussianMass U m' - latticeGaussianMass U m| ≤ |(Δ : ℝ)| / U := by
      dsimp only [m']; push_cast; exact latticeGaussianMass_shift_lipschitz hUpos m Δ
    have hΔ : |(Δ : ℝ)| ≤ (l.primeFactors.card : ℝ) := by
      dsimp only [Δ, omegaAPShift]
      push_cast
      have h1' : ((l.primeFactors.filter fun p : ℕ => (p : ℤ) ∣ b + h).card : ℝ) ≤ l.primeFactors.card := by
        exact_mod_cast card_le_card (filter_subset ..)
      have h2' : ((l.primeFactors.filter fun p : ℕ => (p : ℤ) ∣ b).card : ℝ) ≤ l.primeFactors.card := by
        exact_mod_cast card_le_card (filter_subset ..)
      rw [abs_le]; constructor <;> linarith only [h1', h2',
        Nat.cast_nonneg (α := ℝ) (l.primeFactors.filter fun p : ℕ => (p : ℤ) ∣ b + h).card,
        Nat.cast_nonneg (α := ℝ) (l.primeFactors.filter fun p : ℕ => (p : ℤ) ∣ b).card]
    have htri := norm_sub_le_norm_sub_add_norm_sub (smoothedPointMass M η R m') (latticeGaussianMass U m' : ℂ) (latticeGaussianMass U m : ℂ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
    have hRU : R / U ≤ 1 / U ^ (5 / 8 : ℝ) := by
      rw [h58, hU16p, hR4p, div_le_div_iff₀ (pow_pos hv0 16) (pow_pos hv0 10)]
      have h14 : v ^ 14 ≤ v ^ 16 := pow_le_pow_right₀ (by linarith only [hv16]) (by decide)
      linarith only [h14, show v ^ 4 * v ^ 10 = v ^ 14 by ring, show 1 * v ^ 16 = v ^ 16 by ring]
    have hB1 : Bmod / U + R / U ≤ (Bmod + 1) / U ^ (5 / 8 : ℝ) := by
      have hBU : Bmod / U ≤ Bmod / U ^ (5 / 8 : ℝ) := by
        rw [h58, hU16p]; exact div_le_div_of_nonneg_left hBmod.le (pow_pos hv0 10) (pow_le_pow_right₀ (by linarith only [hv16]) (by decide))
      linarith only [hBU, hRU, show (Bmod + 1) / U ^ (5 / 8 : ℝ) = Bmod / U ^ (5 / 8 : ℝ) + 1 / U ^ (5 / 8 : ℝ) by ring]
    have hΔU : |(Δ : ℝ)| / U ≤ (l.primeFactors.card : ℝ) / U ^ (5 / 8 : ℝ) := by
      calc |(Δ : ℝ)| / U ≤ (l.primeFactors.card : ℝ) / U := div_le_div_of_nonneg_right hΔ hUpos.le
        _ ≤ (l.primeFactors.card : ℝ) / U ^ (5 / 8 : ℝ) := by
            rw [h58, hU16p]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hv0 10) (pow_le_pow_right₀ (by linarith only [hv16]) (by decide))
    refine htri.trans ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left hB1 hKsm)) (h2.trans hΔU)).trans_eq ?_)
    ring
  -- 4. Combine all four error terms
  have he1' : exp (-ctr * v) ≤ 1 / U ^ (5 / 8 : ℝ) := by
    change 1 ≤ exp (ctr * v) / v ^ (10 : ℝ) at he1
    rw [rpow_ofNat, le_div_iff₀ (pow_pos hv0 10), one_mul] at he1
    rw [h58, neg_mul, exp_neg, one_div]; exact inv_anti₀ (pow_pos hv0 10) he1
  have he2' : exp (-chigh * sqrt U) ≤ 1 / U ^ (5 / 8 : ℝ) := by
    change 1 ≤ exp (chigh * sqrt U) / (sqrt U) ^ (5 / 4 : ℝ) at he2
    have hp : (sqrt U) ^ (5 / 4 : ℝ) = U ^ (5 / 8 : ℝ) := by rw [sqrt_eq_rpow, ← rpow_mul hUpos.le]; norm_num
    rw [hp, le_div_iff₀ h58pos, one_mul] at he2
    rw [neg_mul, exp_neg, one_div]; exact inv_anti₀ h58pos he2
  rw [hint_ker] at htr_ker
  have hlow_N : ‖((N : ℂ) / l) * smoothedPointMass M η R m' - ((N : ℂ) / l) * (gaussianDensity U m : ℂ)‖ ≤
      ((N : ℝ) / l) * ((Ksm * (Bmod + 1) + (l.primeFactors.card : ℝ)) / U ^ (5 / 8 : ℝ)) := by
    rw [← mul_sub, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hsm_err (by positivity)
  have htotal : ‖((((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
      (omega (n + h) : ℤ) - omega n = m).card : ℝ) : ℂ) - ((N : ℂ) / l) * (gaussianDensity U m : ℂ)‖ ≤
      (Cdyad / (l : ℝ)) * N / U ^ (5 / 8 : ℝ) := by
    have htri1 := norm_sub_le_norm_sub_add_norm_sub
      ((((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ (omega (n + h) : ℤ) - omega n = m).card : ℝ) : ℂ)
      (∑ n ∈ I, smoothingKernel η R ((((omega (n + h) : ℤ) - omega n : ℤ) : ℝ) - m))
      (((N : ℂ) / l) * (gaussianDensity U m : ℂ))
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (∑ n ∈ I, smoothingKernel η R ((((omega (n + h) : ℤ) - omega n : ℤ) : ℝ) - m))
      (∑ n ∈ I, Fker (shiftedSmoothState z l h (shiftedSmoothPair z l h n)))
      (((N : ℂ) / l) * (gaussianDensity U m : ℂ))
    have htri3 := norm_sub_le_norm_sub_add_norm_sub
      (∑ n ∈ I, Fker (shiftedSmoothState z l h (shiftedSmoothPair z l h n)))
      (((N : ℂ) / l) * smoothedPointMass M η R m')
      (((N : ℂ) / l) * (gaussianDensity U m : ℂ))
    have h1 : Mη * (Bhigh * N * exp (-chigh * sqrt U)) ≤ Mη * Bhigh * N / U ^ (5 / 8 : ℝ) := by
      calc _ ≤ Mη * (Bhigh * N * (1 / U ^ (5 / 8 : ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2' (by positivity)) hMη
        _ = _ := by ring
    have h2 : Bη * Ktr * N * exp (-ctr * v) ≤ Bη * Ktr * N / U ^ (5 / 8 : ℝ) := by
      calc _ ≤ Bη * Ktr * N * (1 / U ^ (5 / 8 : ℝ)) := mul_le_mul_of_nonneg_left he1' (by positivity)
        _ = _ := by ring
    have h3 : Kper * (4 / v ^ 2) * ((N : ℝ) * (4 * (Bmod + 1) / v ^ 8) + Ktr * N * exp (-ctr * v)) ≤
        4 * Kper * (Ktr + 4 * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) := by
      have hv2le : 1 / v ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hv0)).mpr (one_le_pow₀ (by linarith only [hv16]))
      have htr_e : Ktr * N * exp (-ctr * v) ≤ Ktr * N / U ^ (5 / 8 : ℝ) := by
        calc _ ≤ Ktr * N * (1 / U ^ (5 / 8 : ℝ)) := mul_le_mul_of_nonneg_left he1' (by positivity)
          _ = _ := by ring
      have hmul1 : Kper * (4 / v ^ 2) * ((N : ℝ) * (4 * (Bmod + 1) / v ^ 8)) =
          4 * Kper * (4 * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) := by rw [h58]; field_simp [hv0.ne']
      have hmul2 : Kper * (4 / v ^ 2) * (Ktr * N * exp (-ctr * v)) ≤
          4 * Kper * Ktr * N / U ^ (5 / 8 : ℝ) := by
        calc _ ≤ Kper * 4 * (Ktr * N / U ^ (5 / 8 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hv2le, show (4 : ℝ) / v ^ 2 = 4 * (1 / v ^ 2) by ring]) hKper)
                htr_e (by positivity) (by positivity)
          _ = _ := by ring
      rw [mul_add]; linarith only [hmul1, hmul2, show 4 * Kper * (Ktr + 4 * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) =
        4 * Kper * (4 * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) + 4 * Kper * Ktr * N / U ^ (5 / 8 : ℝ) by ring]
    have hcomb : Mη * Bhigh * N / U ^ (5 / 8 : ℝ) +
        4 * Kper * (Ktr + 4 * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) +
        Bη * Ktr * N / U ^ (5 / 8 : ℝ) +
        ((N : ℝ) / l) * ((Ksm * (Bmod + 1) + (l.primeFactors.card : ℝ)) / U ^ (5 / 8 : ℝ)) ≤
        (Cdyad / (l : ℝ)) * N / U ^ (5 / 8 : ℝ) := by
      have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
      have heq : (Cdyad / (l : ℝ)) * N / U ^ (5 / 8 : ℝ) =
          Mη * Bhigh * N / U ^ (5 / 8 : ℝ) + Bη * Ktr * N / U ^ (5 / 8 : ℝ) +
          4 * Kper * (Ktr + 4 * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) +
          ((N : ℝ) / l) * ((Ksm * (Bmod + 1) + (l.primeFactors.card : ℝ)) / U ^ (5 / 8 : ℝ)) +
          (N : ℝ) / ((l : ℝ) * U ^ (5 / 8 : ℝ)) := by dsimp only [Cdyad]; field_simp [hlpos.ne', h58pos.ne']; ring
      have hpos_rem : 0 ≤ (N : ℝ) / ((l : ℝ) * U ^ (5 / 8 : ℝ)) := by positivity
      linarith only [heq, hpos_rem]
    linarith only [htri1, htri2, htri3, hunsm, hpert_sum, htr_ker, hlow_N, h1, h2, h3, hcomb]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htotal
  rw [show (((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
      (omega (n + h) : ℤ) - omega n = m).card : ℝ) / N - (1 / (l : ℝ)) * gaussianDensity U m =
      ((((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
      (omega (n + h) : ℤ) - omega n = m).card : ℝ) - ((N : ℝ) / l) * gaussianDensity U m) / N by
        field_simp [hN0.ne'], abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  exact htotal.trans_eq (by ring)


end
end AllScalesEPSElliott
