import AllScalesEPSElliott.Applications.Joint2DDyadicHelpers
import AllScalesEPSElliott.Community.DischargedInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
All-Scales 2D Joint Erdős–Kac Local Limit Theorem (upgrading Andreevski Oct 2026 `arXiv:2610.28328`
from logarithmic-density-1 exceptional scales to ALL scales with explicit rate `O(U^{-9/8})`):

For every pair of prime-counting modes `(m₁, m₂) ∈ {(Ω, Ω), (ω, ω), (Ω, ω), (ω, Ω)}`,
there exists `K > 0` such that for all sufficiently large `X`, uniformly over all `(k₁, k₂) ∈ ℤ²`,
  `|#{1 ≤ n ≤ X : f_{m₁}(n) = k₁ ∧ f_{m₂}(n + 1) = k₂} / X - gaussian2D U k₁ k₂| ≤ K / U^{9/8}`,
where `U = log (log X)` and `gaussian2D U k₁ k₂ = exp(-((k₁ - U)² + (k₂ - U)²) / (2U)) / (2 π U)`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-- Dyadic 2D Joint Erdős–Kac LLT with explicit uniform error `O(U^{-9/8})`. -/
private theorem dyadic_2d_joint_llt (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) (m₁ m₂ : PrimeCountMode) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N)
      ∀ k₁ k₂ : ℤ,
        |(((Ico N (2 * N)).filter fun n =>
            (primeCountVal m₁ n : ℤ) = k₁ ∧ (primeCountVal m₂ (n + 1) : ℤ) = k₂).card : ℝ) / N -
          gaussian2D U k₁ k₂| ≤ C / U ^ (9 / 8 : ℝ) := by
  have hF := proved_fundamental_sieve_input
  have hT := proved_smooth_number_tail_input
  have hM := proved_mertens_input
  obtain ⟨η, heven, hone, hoff, _⟩ := exists_eps_cutoff
  have hη0 : η 0 = 1 := hone 0 (by norm_num)
  obtain ⟨Ktr, hKtr, ctr, hctr, htr⟩ := joint2D_arithmetic_test hF hT
  obtain ⟨Kper, hKper, hper⟩ := smoothingKernel2D_perturb η
  obtain ⟨Ksm, hKsm, hsm⟩ := smoothed2D_gaussian_error η hη0 hoff
  obtain ⟨Kmod, hKmod, hmod⟩ := primeModel2D_allPrimes_llt
  obtain ⟨chf, hchf, ch, hch, Bhf, hBhf, hHF⟩ := dyadic_high_frequency_symmetric hθ hV hMRT h007
  let Bη : ℝ := (SchwartzMap.seminorm ℝ 0 0) (𝓕 η)
  let Bη0 : ℝ := (SchwartzMap.seminorm ℝ 0 0) η
  have hBη : 0 ≤ Bη := apply_nonneg _ _
  have hBη0 : 0 ≤ Bη0 := apply_nonneg _ _
  let δC : ℝ := 4 * Kmod + 12
  let Pcap : ℝ := δC + 1
  have hδC_nn : 0 ≤ δC := by dsimp [δC]; positivity
  have hPcap_nn : 0 ≤ Pcap := by dsimp [Pcap]; linarith only [hδC_nn]
  let C : ℝ := (1 + Bη0 ^ 2) * Bhf + (Bη ^ 2 + 8 * Kper) * Ktr + 128 * Kper * Pcap + Ksm * (δC + 1) + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hvt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hut
  have hex_tr := ((tendsto_exp_mul_div_rpow_atTop 18 ctr hctr).comp hvt).eventually_ge_atTop 1
  have hex_hf := ((tendsto_exp_mul_div_rpow_atTop (9 / 4 : ℝ) chf hchf).comp
    (Real.tendsto_sqrt_atTop.comp hut)).eventually_ge_atTop 1
  filter_upwards [hHF, ge5_primeMass_close_to_U hM, hut.eventually smoothPair_stage_scales,
    hut.eventually_ge_atTop 256, eventually_ge_atTop (3 : ℕ), hex_tr, hex_hf] with
    N hHFN hVM hsc hU256 hN3 hExTr hExHf
  intro U k₁ k₂
  change 256 ≤ U at hU256
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hN1 : 1 < (N : ℝ) := by linarith only [hN2]
  have hN0 : 0 < (N : ℝ) := by linarith only [hN1]
  have hU1 : 1 ≤ U := by linarith only [hU256]
  have hU0 : 0 < U := by linarith only [hU256]
  let v : ℝ := U ^ (1 / 16 : ℝ)
  let R : ℝ := U ^ (1 / 4 : ℝ)
  let Z : ℝ := lowPrimeCutoff N U
  let z : ℕ := ⌊Z⌋₊
  let M : Measure (ℤ × ℤ) := primeModel2D m₁ m₂ z.primesLE
  have hv0 : 0 < v := rpow_pos_of_pos hU0 _
  obtain ⟨hv8, hvN, hz2, hZ, _⟩ := hsc N hN1 (by simp)
  change 8 ≤ v at hv8
  change 2 ≤ z at hz2
  change Z = (N : ℝ) ^ (1 / v ^ 2 : ℝ) at hZ
  have hv1 : 1 ≤ v := by linarith only [hv8]
  have hvpow (n : ℕ) : v ^ n = U ^ ((1 / 16 : ℝ) * n) := (rpow_mul_natCast hU0.le _ _).symm
  have hU16 : U = v ^ 16 := by simpa using (hvpow 16).symm
  have hR4 : R = v ^ 4 := by dsimp [R]; rw [hvpow]; norm_num
  have hU98 : U ^ (9 / 8 : ℝ) = v ^ 18 := by convert (hvpow 18).symm using 2; norm_num
  have hU54 : U ^ (5 / 4 : ℝ) = v ^ 20 := by convert (hvpow 20).symm using 2; norm_num
  have hU32 : U ^ (3 / 2 : ℝ) = v ^ 24 := by convert (hvpow 24).symm using 2; norm_num
  have hR_gt4 : 4 < R := by
    have hvsq : 4 ≤ v ^ 2 := by nlinarith only [hv8]
    have hv4 : 4 < v ^ 4 := by nlinarith only [hvsq, show v ^ 4 = (v ^ 2) ^ 2 by ring]
    rwa [← hR4] at hv4
  have hR1 : 1 ≤ R := by linarith only [hR_gt4]
  have hR0 : 0 < R := by linarith only [hR_gt4]
  have hExTr' : exp (-ctr * v) ≤ 1 / U ^ (9 / 8 : ℝ) := by
    change 1 ≤ exp (ctr * v) / v ^ (18 : ℝ) at hExTr
    rw [rpow_ofNat, le_div_iff₀ (pow_pos hv0 _), one_mul] at hExTr
    rw [hU98, neg_mul, exp_neg, one_div]; exact inv_anti₀ (pow_pos hv0 _) hExTr
  have hExHf' : exp (-chf * sqrt U) ≤ 1 / U ^ (9 / 8 : ℝ) := by
    change 1 ≤ exp (chf * sqrt U) / (sqrt U) ^ (9 / 4 : ℝ) at hExHf
    have hs94 : (sqrt U) ^ (9 / 4 : ℝ) = U ^ (9 / 8 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_mul hU0.le]; norm_num
    rw [hs94, le_div_iff₀ (rpow_pos_of_pos hU0 _), one_mul] at hExHf
    rw [neg_mul, exp_neg, one_div]; exact inv_anti₀ (rpow_pos_of_pos hU0 _) hExHf
  -- 1. Model LLT + variance shift `V -> U`: `|M.real {(j₁, j₂)} - gaussian2D U j₁ j₂| ≤ δC / U^{5/4}`
  obtain ⟨hVhalf, hVU⟩ := hVM
  let V : ℝ := ∑ p ∈ z.primesLE.filter (5 ≤ ·), ((p : ℝ))⁻¹
  have hV1 : 1 ≤ V := by linarith only [hVhalf, hU256]
  have hV0 : 0 < V := by linarith only [hV1]
  have hM_loc (j₁ j₂ : ℤ) : |M.real {(j₁, j₂)} - gaussian2D U j₁ j₂| ≤ δC / U ^ (5 / 4 : ℝ) := by
    have h1 := hmod m₁ m₂ z.primesLE (fun p hp => Nat.prime_of_mem_primesLE hp) hV1 j₁ j₂
    have h2 := gaussian2D_var_V hU1 hVhalf j₁ j₂
    have hV32 : Kmod / V ^ (3 / 2 : ℝ) ≤ 4 * Kmod / U ^ (5 / 4 : ℝ) := by
      have hpow1 : (U / 2) ^ (3 / 2 : ℝ) ≤ V ^ (3 / 2 : ℝ) := rpow_le_rpow (by positivity) hVhalf (by norm_num)
      have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      have hdiv : (U / 2) ^ (3 / 2 : ℝ) = U ^ (3 / 2 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) :=
        div_rpow hU0.le (by norm_num) _
      have h32_54 : U ^ (5 / 4 : ℝ) ≤ U ^ (3 / 2 : ℝ) := rpow_le_rpow_of_exponent_le hU1 (by norm_num)
      calc Kmod / V ^ (3 / 2 : ℝ) ≤ Kmod / (U / 2) ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_left hKmod.le (by positivity) hpow1
        _ = Kmod * (2 : ℝ) ^ (3 / 2 : ℝ) / U ^ (3 / 2 : ℝ) := by rw [hdiv, div_div_eq_mul_div]
        _ ≤ (4 * Kmod) / U ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_right (by nlinarith only [hKmod, h232]) (by positivity)
        _ ≤ 4 * Kmod / U ^ (5 / 4 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) h32_54
    have hUvar : 12 * |V - U| / U ^ (3 / 2 : ℝ) ≤ 12 / U ^ (5 / 4 : ℝ) := by
      calc 12 * |V - U| / U ^ (3 / 2 : ℝ) ≤ 12 * U ^ (1 / 4 : ℝ) / U ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hVU (by norm_num)) (by positivity)
        _ = 12 / U ^ (5 / 4 : ℝ) := by
            rw [show U ^ (3 / 2 : ℝ) = U ^ (1 / 4 : ℝ) * U ^ (5 / 4 : ℝ) by rw [← rpow_add hU0]; norm_num]
            field_simp [(rpow_pos_of_pos hU0 _).ne']
    exact ((abs_sub_le _ (gaussian2D V j₁ j₂) _).trans (add_le_add h1 h2)).trans
      (by dsimp [δC]; linarith only [hV32, hUvar, show (4 * Kmod + 12) / U ^ (5 / 4 : ℝ) = 4 * Kmod / U ^ (5 / 4 : ℝ) + 12 / U ^ (5 / 4 : ℝ) by ring])
  have hM_cap (x : ℤ × ℤ) : M.real {x} ≤ Pcap / U := by
    have hloc := (abs_le.mp (hM_loc x.1 x.2)).2
    have hG : gaussian2D U x.1 x.2 ≤ 1 / U := by
      rw [gaussian2D_eq_exp_div hU0]
      have hexp : exp (-(((x.1 : ℝ) - U) ^ 2 + ((x.2 : ℝ) - U) ^ 2) / (2 * U)) ≤ 1 :=
        exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
      exact (div_le_div_of_nonneg_right hexp (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one hU0 (by nlinarith only [hU0, pi_gt_three]))
    have hU54_ge : U ≤ U ^ (5 / 4 : ℝ) := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hU1 (by norm_num : (1 : ℝ) ≤ 5 / 4)
    have hδ : δC / U ^ (5 / 4 : ℝ) ≤ δC / U := div_le_div_of_nonneg_left hδC_nn hU0 hU54_ge
    dsimp [Pcap]; linarith only [hloc, hG, hδ, show (δC + 1) / U = δC / U + 1 / U by ring]
  -- 2. Smoothed model vs `gaussian2D U k₁ k₂`
  have hsm_err : ‖smoothed2D M η R k₁ k₂ - (gaussian2D U k₁ k₂ : ℂ)‖ ≤ Ksm * (δC + 1) / U ^ (9 / 8 : ℝ) := by
    have h1 := hsm M hU0 (by linarith only [hR_gt4]) (by positivity) hM_loc k₁ k₂
    have hRU : R / U ^ (3 / 2 : ℝ) = 1 / U ^ (5 / 4 : ℝ) := by
      dsimp only [R]; rw [show U ^ (3 / 2 : ℝ) = U ^ (1 / 4 : ℝ) * U ^ (5 / 4 : ℝ) by rw [← rpow_add hU0]; norm_num]
      field_simp [(rpow_pos_of_pos hU0 _).ne']
    have h54_98 : U ^ (9 / 8 : ℝ) ≤ U ^ (5 / 4 : ℝ) := rpow_le_rpow_of_exponent_le hU1 (by norm_num)
    rw [hRU, ← add_div] at h1
    exact h1.trans (by rw [mul_div_assoc']; exact div_le_div_of_nonneg_left (by positivity) (by positivity) h54_98)
  -- 3. Dyadic smoothed arithmetic sum vs `N * smoothed2D M η R k₁ k₂`
  have hMprob : IsProbabilityMeasure M := by
    have : ∀ p : z.primesLE, IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) := fun p =>
      jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
    unfold M primeModel2D independentJumpLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  let I := Ico N (2 * N)
  let Ktest (x : ℤ × ℤ) : ℂ := smoothingKernel η R ((x.1 : ℝ) - k₁) * smoothingKernel η R ((x.2 : ℝ) - k₂)
  let Etest (x : ℤ × ℤ) : ℝ := latticeEnvelope R (x.1 - k₁) * latticeEnvelope R (x.2 - k₂)
  have hKbdd (x : ℤ × ℤ) : ‖Ktest x‖ ≤ Bη ^ 2 := by
    have h1 (t : ℝ) : ‖smoothingKernel η R t‖ ≤ Bη := by
      rw [smoothingKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hR0).mpr hR1)).trans (SchwartzMap.norm_le_seminorm ℝ _ _)
    dsimp [Ktest]; rw [norm_mul, pow_two]; exact mul_le_mul (h1 _) (h1 _) (norm_nonneg _) hBη
  have hzle : (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) :=
    (Nat.floor_le (hZ.symm ▸ rpow_nonneg hN0.le _)).trans_eq hZ
  have htrK := htr hN1 hv8 hvN hz2 hzle m₁ m₂ Ktest (sq_nonneg Bη) hKbdd
  rw [integral_smoothingKernel2D_eq M η hR1 k₁ k₂] at htrK
  have htrE := htr hN1 hv8 hvN hz2 hzle m₁ m₂ (fun x => (Etest x : ℂ)) zero_le_one (fun x => by
    have h1 := latticeEnvelope_range hR1 (x.1 - k₁); have h2 := latticeEnvelope_range hR1 (x.2 - k₂)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1))
  have henv : (∑ n ∈ I, Etest ((primeBandCount m₁ z.primesLE n : ℤ), (primeBandCount m₂ z.primesLE (n + 1) : ℤ))) ≤
      (N : ℝ) * (16 * (Pcap / U) + Ktr * exp (-ctr * v)) := by
    have heq : (∑ n ∈ I, (Etest ((primeBandCount m₁ z.primesLE n : ℤ), (primeBandCount m₂ z.primesLE (n + 1) : ℤ)) : ℂ)) -
        (N : ℂ) * ∫ x, (Etest x : ℂ) ∂M =
        (((∑ n ∈ I, Etest ((primeBandCount m₁ z.primesLE n : ℤ), (primeBandCount m₂ z.primesLE (n + 1) : ℤ))) -
          (N : ℝ) * ∫ x, Etest x ∂M : ℝ) : ℂ) := by
      push_cast; rw [integral_complex_ofReal]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, one_mul] at htrE
    have hEM := integral_latticeEnvelope2D_le M hR1 (by positivity) hM_cap k₁ k₂
    linarith only [(abs_le.mp htrE).2, mul_le_mul_of_nonneg_left hEM hN0.le]
  have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogN_le : log N ≤ 2 * v ^ 2 * log z := by
    have hzz : (N : ℝ) ^ (1 / v ^ 2 : ℝ) ≤ (z : ℝ) ^ 2 := by
      have hlt : Z < (z : ℝ) + 1 := Nat.lt_floor_add_one Z
      have hz' : (2 : ℝ) ≤ z := by exact_mod_cast hz2
      rw [hZ] at hlt; nlinarith only [hlt, hz', sq_nonneg ((z : ℝ) - 2)]
    have hl := log_le_log (rpow_pos_of_pos hN0 _) hzz
    rw [log_pow, log_rpow hN0] at hl; norm_num only [Nat.cast_ofNat] at hl
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hv0)] at hl; linarith only [hl]
  have hratio : log (2 * N) / (log z * R) ≤ 4 / v ^ 2 := by
    have h2 := log_le_log (by norm_num : (0 : ℝ) < 2) hN2
    rw [log_mul (by norm_num) hN0.ne', hR4, div_le_div_iff₀ (mul_pos hlogz (pow_pos hv0 _)) (sq_pos_of_pos hv0)]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg v), mul_le_mul_of_nonneg_right hlogN_le (sq_nonneg v)]
  have hε1 : 4 / v ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hv0)).mpr (by nlinarith only [hv8])
  have hpert : ‖(∑ n ∈ I, Ktest ((primeCountVal m₁ n : ℤ), (primeCountVal m₂ (n + 1) : ℤ))) -
      ∑ n ∈ I, Ktest ((primeBandCount m₁ z.primesLE n : ℤ), (primeBandCount m₂ z.primesLE (n + 1) : ℤ))‖ ≤
      8 * Kper / v ^ 2 * ((N : ℝ) * (16 * (Pcap / U) + Ktr * exp (-ctr * v))) := by
    rw [← sum_sub_distrib]; refine (norm_sum_le ..).trans ?_
    have hpt (n : ℕ) (hn : n ∈ I) :
        ‖Ktest ((primeCountVal m₁ n : ℤ), (primeCountVal m₂ (n + 1) : ℤ)) -
          Ktest ((primeBandCount m₁ z.primesLE n : ℤ), (primeBandCount m₂ z.primesLE (n + 1) : ℤ))‖ ≤
        8 * Kper / v ^ 2 * Etest ((primeBandCount m₁ z.primesLE n : ℤ), (primeBandCount m₂ z.primesLE (n + 1) : ℤ)) := by
      have hn0 : 0 < n := (show 0 < N by omega).trans_le (mem_Ico.mp hn).1
      have hle1 : (n : ℝ) ≤ 2 * N := by exact_mod_cast (mem_Ico.mp hn).2.le
      have hle2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast (mem_Ico.mp hn).2
      have hb1 := modeCount_truncation hn0 (by omega : 1 < z) m₁
      have hb2 := modeCount_truncation (Nat.succ_pos n) (by omega : 1 < z) m₂
      let e₁ : ℝ := (primeCountVal m₁ n : ℝ) - (primeBandCount m₁ z.primesLE n : ℝ)
      let e₂ : ℝ := (primeCountVal m₂ (n + 1) : ℝ) - (primeBandCount m₂ z.primesLE (n + 1) : ℝ)
      have he1 : |e₁ / R| ≤ 4 / v ^ 2 := by
        rw [abs_div, abs_of_pos hR0]
        have hnn : 0 ≤ e₁ := sub_nonneg.mpr (by exact_mod_cast hb1.1)
        rw [abs_of_nonneg hnn]
        calc e₁ / R ≤ (log n / log z) / R := div_le_div_of_nonneg_right hb1.2 hR0.le
          _ = log n / (log z * R) := by rw [div_div]
          _ ≤ log (2 * N) / (log z * R) := div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hn0) hle1) (by positivity)
          _ ≤ 4 / v ^ 2 := hratio
      have he2 : |e₂ / R| ≤ 4 / v ^ 2 := by
        rw [abs_div, abs_of_pos hR0]
        have hnn : 0 ≤ e₂ := sub_nonneg.mpr (by exact_mod_cast hb2.1)
        rw [abs_of_nonneg hnn]
        calc e₂ / R ≤ (log (n + 1 : ℕ) / log z) / R := div_le_div_of_nonneg_right hb2.2 hR0.le
          _ = log (n + 1 : ℕ) / (log z * R) := by rw [div_div]
          _ ≤ log (2 * N) / (log z * R) := div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast Nat.succ_pos n) hle2) (by positivity)
          _ ≤ 4 / v ^ 2 := hratio
      have hp2 := hper hR0 ((primeBandCount m₁ z.primesLE n : ℤ) - k₁) ((primeBandCount m₂ z.primesLE (n + 1) : ℤ) - k₂)
        e₁ e₂ (he1.trans hε1) (he2.trans hε1)
      have ha1 : (((primeBandCount m₁ z.primesLE n : ℤ) - k₁ : ℤ) : ℝ) + e₁ = (primeCountVal m₁ n : ℝ) - k₁ := by
        dsimp [e₁]; push_cast; ring
      have ha2 : (((primeBandCount m₂ z.primesLE (n + 1) : ℤ) - k₂ : ℤ) : ℝ) + e₂ = (primeCountVal m₂ (n + 1) : ℝ) - k₂ := by
        dsimp [e₂]; push_cast; ring
      rw [ha1, ha2, Int.cast_sub, Int.cast_sub] at hp2
      refine hp2.trans ?_
      have hE_nn : 0 ≤ Etest ((primeBandCount m₁ z.primesLE n : ℤ), (primeBandCount m₂ z.primesLE (n + 1) : ℤ)) :=
        mul_nonneg (latticeEnvelope_range hR1 _).1 (latticeEnvelope_range hR1 _).1
      exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left (add_le_add he1 he2) hKper,
        show Kper * (4 / v ^ 2 + 4 / v ^ 2) = 8 * Kper / v ^ 2 by ring]) hE_nn
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left henv (by positivity)
  -- 4. High-frequency unsmoothing on the empirical dyadic measure `μN`
  let μN : Measure (ℤ × ℤ) := ∑ n ∈ I, Measure.dirac ((primeCountVal m₁ n : ℤ), (primeCountVal m₂ (n + 1) : ℤ))
  have : IsFiniteMeasure μN := by unfold μN; infer_instance
  have hμint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : ℤ × ℤ → F) :
      (∫ x, G x ∂μN) = ∑ n ∈ I, G ((primeCountVal m₁ n : ℤ), (primeCountVal m₂ (n + 1) : ℤ)) := by
    rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]; simp only [integral_dirac]
  have hμmass : μN.real {(k₁, k₂)} =
      ((I.filter fun n => (primeCountVal m₁ n : ℤ) = k₁ ∧ (primeCountVal m₂ (n + 1) : ℤ) = k₂).card : ℝ) := by
    rw [← integral_indicator_one (measurableSet_singleton (k₁, k₂)), hμint]
    simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply, Prod.ext_iff, sum_boole]
  have hμsm : smoothed2D μN η R k₁ k₂ = ∑ n ∈ I, Ktest ((primeCountVal m₁ n : ℤ), (primeCountVal m₂ (n + 1) : ℤ)) := by
    rw [← integral_smoothingKernel2D_eq μN η hR1 k₁ k₂, hμint]
  have hμchar (a₁ a₂ : ℝ) (ha1 : |a₁| ≤ 1 / 2) (ha2 : |a₂| ≤ 1 / 2) (hhi : 1 / R ≤ |a₁| ∨ 1 / R ≤ |a₂|) :
      ‖charFun2D μN a₁ a₂‖ ≤ Bhf * N * exp (-chf * sqrt U) := by
    unfold charFun2D; rw [hμint]
    let f (n : ℕ) := additiveChar a₁ (primeCountVal m₁ n)
    let g (n : ℕ) := additiveChar a₂ (primeCountVal m₂ n)
    have h1le : (1 : ℝ) ≤ exp (ch * sqrt U) := one_le_exp (by positivity)
    have hmod1 : (∑ n ∈ I, f n * g (n + 1)) =
        ∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ (0 : ℤ) [ZMOD ((1 : ℕ) : ℤ)] then f n * g (n + 1) else 0 := by
      apply sum_congr rfl; intro n _; simp [Int.modEq_one]
    rw [show (∑ n ∈ I, additiveChar a₁ (primeCountVal m₁ n) * additiveChar a₂ (primeCountVal m₂ (n + 1))) =
      ∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ (0 : ℤ) [ZMOD ((1 : ℕ) : ℤ)] then f n * g (n + 1) else 0 from hmod1]
    rcases hhi with h1 | h2
    · exact (hHFN 1 le_rfl h1le a₁ h1 ha1 1 0 le_rfl f g
        (primeCountVal_phase_mult m₁ a₁) (primeCountVal_phase_mult m₂ a₂)).1
        (fun p hp _ => primeCountVal_phase_prime m₁ a₁ hp)
    · exact (hHFN 1 le_rfl h1le a₂ h2 ha2 1 0 le_rfl f g
        (primeCountVal_phase_mult m₁ a₁) (primeCountVal_phase_mult m₂ a₂)).2
        (fun p hp _ => primeCountVal_phase_prime m₂ a₂ hp)
  have huns := point_mass_unsmoothing_2D μN η heven hone hoff hR_gt4 (by positivity) hμchar k₁ k₂
  rw [hμmass, hμsm] at huns
  -- 5. Combine all four bounds and divide by `N`
  have htotal : ‖(((I.filter fun n => (primeCountVal m₁ n : ℤ) = k₁ ∧ (primeCountVal m₂ (n + 1) : ℤ) = k₂).card : ℝ) : ℂ) -
      (N : ℂ) * (gaussian2D U k₁ k₂ : ℂ)‖ ≤ C * N / U ^ (9 / 8 : ℝ) := by
    have hsmN : ‖(N : ℂ) * smoothed2D M η R k₁ k₂ - (N : ℂ) * (gaussian2D U k₁ k₂ : ℂ)‖ ≤
        N * (Ksm * (δC + 1) / U ^ (9 / 8 : ℝ)) := by
      rw [← mul_sub, norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left hsm_err hN0.le
    have htri := (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ I, Ktest ((primeCountVal m₁ n : ℤ), (primeCountVal m₂ (n + 1) : ℤ))) _).trans
      (add_le_add huns ((norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ I, Ktest ((primeBandCount m₁ z.primesLE n : ℤ), (primeBandCount m₂ z.primesLE (n + 1) : ℤ))) _).trans
        (add_le_add hpert ((norm_sub_le_norm_sub_add_norm_sub _ ((N : ℂ) * smoothed2D M η R k₁ k₂) _).trans (add_le_add htrK hsmN)))))
    have hb1 : (1 + Bη0 ^ 2) * (Bhf * N * exp (-chf * sqrt U)) ≤ ((1 + Bη0 ^ 2) * Bhf) * N / U ^ (9 / 8 : ℝ) := by
      calc _ = ((1 + Bη0 ^ 2) * Bhf * N) * exp (-chf * sqrt U) := by ring
        _ ≤ ((1 + Bη0 ^ 2) * Bhf * N) * (1 / U ^ (9 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hExHf' (by positivity)
        _ = _ := by ring
    have hb2 : Bη ^ 2 * Ktr * N * exp (-ctr * v) ≤ (Bη ^ 2 * Ktr) * N / U ^ (9 / 8 : ℝ) := by
      calc _ = (Bη ^ 2 * Ktr * N) * exp (-ctr * v) := by ring
        _ ≤ (Bη ^ 2 * Ktr * N) * (1 / U ^ (9 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hExTr' (by positivity)
        _ = _ := by ring
    have hb3 : 8 * Kper / v ^ 2 * ((N : ℝ) * (16 * (Pcap / U) + Ktr * exp (-ctr * v))) ≤
        (128 * Kper * Pcap + 8 * Kper * Ktr) * N / U ^ (9 / 8 : ℝ) := by
      have hv2le : 1 / v ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hv0)).mpr (one_le_pow₀ hv1)
      have hp1 : 8 * Kper / v ^ 2 * ((N : ℝ) * (16 * (Pcap / U))) = (128 * Kper * Pcap) * N / U ^ (9 / 8 : ℝ) := by
        rw [hU98, hU16]; field_simp [hv0.ne']; ring
      have hp2 : 8 * Kper / v ^ 2 * ((N : ℝ) * (Ktr * exp (-ctr * v))) ≤ (8 * Kper * Ktr) * N / U ^ (9 / 8 : ℝ) := by
        calc _ = (8 * Kper * Ktr * N) * (1 / v ^ 2) * exp (-ctr * v) := by ring
          _ ≤ (8 * Kper * Ktr * N) * 1 * (1 / U ^ (9 / 8 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hv2le (by positivity)) hExTr' (exp_pos _).le (by positivity)
          _ = _ := by ring
      rw [mul_add, mul_add]
      linarith only [hp1, hp2, show (128 * Kper * Pcap + 8 * Kper * Ktr) * N / U ^ (9 / 8 : ℝ) =
        (128 * Kper * Pcap) * N / U ^ (9 / 8 : ℝ) + (8 * Kper * Ktr) * N / U ^ (9 / 8 : ℝ) by ring]
    have h1n : (0 : ℝ) ≤ N / U ^ (9 / 8 : ℝ) := by positivity
    refine htri.trans ?_
    dsimp only [C]
    linarith only [hb1, hb2, hb3, h1n,
      show N * (Ksm * (δC + 1) / U ^ (9 / 8 : ℝ)) = (Ksm * (δC + 1)) * N / U ^ (9 / 8 : ℝ) by ring,
      show ((1 + Bη0 ^ 2) * Bhf + (Bη ^ 2 + 8 * Kper) * Ktr + 128 * Kper * Pcap + Ksm * (δC + 1) + 1) * N / U ^ (9 / 8 : ℝ) =
        ((1 + Bη0 ^ 2) * Bhf) * N / U ^ (9 / 8 : ℝ) + (Bη ^ 2 * Ktr) * N / U ^ (9 / 8 : ℝ) +
        (128 * Kper * Pcap + 8 * Kper * Ktr) * N / U ^ (9 / 8 : ℝ) +
        (Ksm * (δC + 1)) * N / U ^ (9 / 8 : ℝ) + N / U ^ (9 / 8 : ℝ) by ring]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htotal
  rw [show ((I.filter fun n => (primeCountVal m₁ n : ℤ) = k₁ ∧ (primeCountVal m₂ (n + 1) : ℤ) = k₂).card : ℝ) / N -
      gaussian2D U k₁ k₂ =
      (((I.filter fun n => (primeCountVal m₁ n : ℤ) = k₁ ∧ (primeCountVal m₂ (n + 1) : ℤ) = k₂).card : ℝ) -
        N * gaussian2D U k₁ k₂) / N by field_simp [hN0.ne'],
    abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  exact htotal.trans_eq (by ring)

/-- **All-Scales 2D Joint Erdős–Kac Local Limit Theorem**:
for EVERY pair `(m₁, m₂) ∈ {(Ω, Ω), (ω, ω), (Ω, ω), (ω, Ω)}`, uniformly over ALL `(k₁, k₂) ∈ ℤ²`
and ALL sufficiently large `X` (no exceptional scales!),
  `|#{1 ≤ n ≤ X : f_{m₁}(n) = k₁ ∧ f_{m₂}(n + 1) = k₂} / X - gaussian2D U k₁ k₂| ≤ K / U^{9/8}`. -/
theorem all_scales_2d_joint_llt (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) (m₁ m₂ : PrimeCountMode) :
    ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, let U := log (log X)
      ∀ k₁ k₂ : ℤ,
        |(countJointPrimeCount m₁ m₂ X k₁ k₂ : ℝ) / X - gaussian2D U k₁ k₂| ≤
          K / U ^ (9 / 8 : ℝ) := by
  obtain ⟨C, hC, hdyad⟩ := dyadic_2d_joint_llt hθ hV hMRT h007 m₁ m₂
  have hDbdd : ∀ᶠ U : ℝ in atTop, ∀ i : ℤ × ℤ, |gaussian2D U i.1 i.2| ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU i
    have hU0 : 0 < U := by linarith
    rw [abs_of_nonneg (gaussian2D_nonneg U i.1 i.2), gaussian2D_eq_exp_div hU0]
    have hexp : exp (-(((i.1 : ℝ) - U) ^ 2 + ((i.2 : ℝ) - U) ^ 2) / (2 * U)) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
    exact (div_le_div_of_nonneg_right hexp (by positivity)).trans
      ((div_le_one (by positivity)).mpr (by nlinarith [pi_gt_three]))
  have hDvar : ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, sqrt X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ X → ∀ i : ℤ × ℤ,
      |gaussian2D (log (log N)) i.1 i.2 - gaussian2D (log (log X)) i.1 i.2| ≤
        (12 * log 4) / (log (log X)) ^ (9 / 8 : ℝ) := by
    have hut := tendsto_log_atTop.comp tendsto_log_atTop
    filter_upwards [hut.eventually_ge_atTop (2 * log 4 + 2), eventually_ge_atTop (16 : ℝ)] with X hU hX N hNlo hNhi i
    change 2 * log 4 + 2 ≤ log (log X) at hU
    have hX1 : 1 < X := by linarith
    have hN2 : 2 ≤ (N : ℝ) := by
      have hs : 4 ≤ sqrt X := by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; exact hX
      linarith
    have hN1 : 1 < (N : ℝ) := by linarith
    have hU1 : 1 ≤ log (log X) := by linarith [log_pos (by norm_num : (1 : ℝ) < 4)]
    have hdiff : |log (log N) - log (log X)| ≤ log 4 := by
      have hlogN_le : log N ≤ log X := log_le_log (by linarith) hNhi
      have hlogN_ge : log X / 4 ≤ log N := by
        have h1 : sqrt X / 2 ≥ X ^ (1 / 4 : ℝ) := by
          have hX4 : 2 ≤ X ^ (1 / 4 : ℝ) := by
            have : (2 : ℝ) = 16 ^ (1 / 4 : ℝ) := by
              rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
            rw [this]; exact rpow_le_rpow (by norm_num) hX (by norm_num)
          have hsq : sqrt X = X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
            rw [sqrt_eq_rpow, ← rpow_add (by linarith)]; norm_num
          nlinarith
        have h2 := log_le_log (rpow_pos_of_pos (by linarith) _) (h1.trans hNlo)
        rw [log_rpow (by linarith)] at h2; linarith
      have hll_le : log (log N) ≤ log (log X) := log_le_log (log_pos hN1) hlogN_le
      have hll_ge : log (log X) - log 4 ≤ log (log N) := by
        have h1 := log_le_log (div_pos (log_pos hX1) (by norm_num)) hlogN_ge
        rw [log_div (log_pos hX1).ne' (by norm_num)] at h1; linarith
      rw [abs_le]; constructor <;> linarith
    have hVhalf : log (log X) / 2 ≤ log (log N) := by linarith [(abs_le.mp hdiff).1, hU]
    have hv := gaussian2D_var_V hU1 hVhalf i.1 i.2
    have hpow : (log (log X)) ^ (9 / 8 : ℝ) ≤ (log (log X)) ^ (3 / 2 : ℝ) :=
      rpow_le_rpow_of_exponent_le hU1 (by norm_num)
    exact hv.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by norm_num)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow))
  obtain ⟨K, hK, hmain⟩ := pred_prefix_of_dyadic_generic
    (ι := ℤ × ℤ) (P := fun i n => (primeCountVal m₁ n : ℤ) = i.1 ∧ (primeCountVal m₂ (n + 1) : ℤ) = i.2)
    (D := fun i U => gaussian2D U i.1 i.2) (AllowOuter := fun _ _ => True) (AllowInner := fun _ _ => True)
    (α := 9 / 8) (L := 12 * log 4) (C := C) (by norm_num) (by positivity) hC
    (Filter.Eventually.of_forall fun _ _ _ _ _ _ => trivial) hDbdd hDvar
    (hdyad.mono fun N hN i _ => by
      have heq : (@Finset.filter ℕ (fun n => (primeCountVal m₁ n : ℤ) = i.1 ∧ (primeCountVal m₂ (n + 1) : ℤ) = i.2)
          (fun a => Classical.propDecidable _) (Ico N (2 * N))).card =
          ((Ico N (2 * N)).filter fun n => (primeCountVal m₁ n : ℤ) = i.1 ∧ (primeCountVal m₂ (n + 1) : ℤ) = i.2).card := by
        congr 1; ext n; simp
      rw [heq]; exact hN i.1 i.2)
  exact ⟨K, hK, hmain.mono fun X hX k₁ k₂ => by
    have h := hX (k₁, k₂) trivial
    have heq : (@Finset.filter ℕ (fun n => (primeCountVal m₁ n : ℤ) = k₁ ∧ (primeCountVal m₂ (n + 1) : ℤ) = k₂)
        (fun a => Classical.propDecidable _) (Icc 1 ⌊X⌋₊)).card = countJointPrimeCount m₁ m₂ X k₁ k₂ := by
      unfold countJointPrimeCount; congr 1; ext n; simp
    dsimp only at h; rwa [heq] at h⟩

end
end AllScalesEPSElliott
