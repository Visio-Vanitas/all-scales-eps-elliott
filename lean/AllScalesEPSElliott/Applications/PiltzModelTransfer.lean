import AllScalesEPSElliott.Applications.PiltzConstant
import AllScalesEPSElliott.LowFrequency.TauArithmeticDyadic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Generalized smooth-class low-frequency transfer and model-mass matching for the `k`-fold
Piltz divisor equation `d_k(n) = d_k(n + 1)` (`k ≥ 2`).
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-- Retained smooth pairs `(d, e) ∈ tauRetainedPairs w T H` whose `d_k` values share the same `k`-core. -/
def piltzRetained (k w : ℕ) (T H : ℝ) : Finset (ℕ × ℕ) :=
  (tauRetainedPairs w T H).filter (piltzCoreMatch k)

/-- Generalized arithmetic-to-model smoothing reduction for ANY shift map `shift : ℕ × ℕ → ℤ`. -/
theorem gen_class_smoothing_reduction (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput)
    (η : 𝓢(ℝ, ℂ)) (shift : ℕ × ℕ → ℤ) :
    ∃ K > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {N z w : ℕ} {v R : ℝ}, 1 < (N : ℝ) →
    8 ≤ v → v ≤ log N / 4 → 2 ≤ z → (z : ℝ) ≤ N ^ (1 / v ^ 2 : ℝ) → w ≤ z → 1 ≤ R →
    ∀ {ε P : ℝ}, 0 ≤ ε → ε ≤ 1 → log (2 * N) / (log z * R) ≤ ε → 0 ≤ P →
    ∀ (S : Finset (ℕ × ℕ)), (∀ j ∈ S, admissibleSmoothPair w j) →
    let M := primeModelSum .total (fun p : ↥(z.primesLE \ w.primesLE) => (p : ℕ))
    (∀ m, M.real {m} ≤ P) →
    ‖(∑ n ∈ Ico N (2 * N), tauClassTest w S
      (fun j m => smoothingKernel η R ((m : ℝ) - shift j)) n (tauRoughDifference w n)) -
      (N : ℂ) * (∑ j ∈ S, (smoothPairModelMass w j : ℂ) * smoothedPointMass M η R (shift j))‖ ≤
        K * N * (exp (-c * v) + ε * P) := by
  obtain ⟨A, hA, c, hc, H⟩ := tau_joint_band_test hF hT
  obtain ⟨D, hD, hpert⟩ := smoothingKernel_perturb η
  let B := SchwartzMap.seminorm ℝ 0 0 (𝓕 η)
  have hB : 0 ≤ B := apply_nonneg _ _
  let K := A * B + D * (4 + A) + 1
  refine ⟨K, by dsimp [K]; positivity, c, hc, ?_⟩
  intro N z w v R hN hv hvN hz hzc hwz hR ε P hε hε1 hs hP S hS M hcap
  let band := z.primesLE \ w.primesLE
  let b := primeBandDifference .total band
  let φ (j : ℕ × ℕ) (m : ℤ) := smoothingKernel η R ((m : ℝ) - shift j)
  let E (j : ℕ × ℕ) (m : ℤ) := latticeEnvelope R (m - shift j)
  let I := Ico N (2 * N)
  have hprob (p : band) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE (mem_sdiff.mp p.2).1))
  have : IsProbabilityMeasure M := by
    unfold M primeModelSum independentJumpLaw; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hk (j m) : ‖φ j m‖ ≤ B := by
    dsimp [φ, smoothingKernel]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hp).mpr hR)).trans (SchwartzMap.norm_le_seminorm ℝ _ _)
  have HT := H hN hv hvN hz hzc hwz S hS φ hB (fun j _ => hk j)
  simp only [sum_ite_eq] at HT
  change ‖(∑ n ∈ I, tauClassTest w S φ n (b n)) -
    (N : ℂ) * (∑ j ∈ S, (smoothPairModelMass w j : ℂ) * ∫ m, φ j m ∂M)‖ ≤ _ at HT
  simp only [φ, integral_smoothingKernel_eq M η hR] at HT
  have HE := H hN hv hvN hz hzc hwz S hS (fun j m => (E j m : ℂ)) (by norm_num : (0 : ℝ) ≤ 1)
    (fun j _ m => by
      change ‖((latticeEnvelope R (m - shift j) : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (latticeEnvelope_range hR _).1]
      exact (latticeEnvelope_range hR _).2)
  have hecast (n) : tauClassTest w S (fun j m => (E j m : ℂ)) n (b n) =
      (tauClassTest w S E n (b n) : ℝ) := by unfold tauClassTest; split <;> simp
  simp only [one_mul, sum_ite_eq] at HE
  change ‖(∑ n ∈ I, tauClassTest w S (fun j m => (E j m : ℂ)) n (b n)) -
    (N : ℂ) * (∑ j ∈ S, (smoothPairModelMass w j : ℂ) * ∫ m, (E j m : ℂ) ∂M)‖ ≤ _ at HE
  simp only [hecast, integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at HE
  have heM : (∑ j ∈ S, smoothPairModelMass w j * ∫ m, E j m ∂M) ≤ 4 * P := by
    calc _ ≤ ∑ j ∈ S, smoothPairModelMass w j * (4 * P) := sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (integral_latticeEnvelope_le M hR hP hcap _) measureReal_nonneg
         _ = _ := (sum_mul ..).symm
         _ ≤ _ := mul_le_of_le_one_left (by positivity) (smoothPairModelMass_sum_le_one S hS)
  have henv : (∑ n ∈ I, tauClassTest w S E n (b n)) ≤ N * (4 * P + A * exp (-c * v)) := by
    linarith only [(abs_le.mp HE).2, mul_le_mul_of_nonneg_left heM (Nat.cast_nonneg N)]
  have hbc (n : ℕ) : primeBandCount .total band n = bigOmegaBand w z n := by
    let S' := n.primeFactors.filter fun p => w < p ∧ p ≤ z
    have hsub : S' ⊆ band := fun p hp => by
      obtain ⟨hp, hw', hz'⟩ := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hz', Nat.prime_of_mem_primeFactors hp⟩,
        fun h => hw'.not_ge (Nat.mem_primesLE.mp h).1⟩
    apply (sum_subset hsub fun p hp hnot => ?_).symm
    apply Finsupp.notMem_support_iff.mp; intro h; obtain ⟨hz', hw'⟩ := mem_sdiff.mp hp
    exact hnot (mem_filter.mpr ⟨h, lt_of_not_ge (fun hle => hw' (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primeFactors h⟩)),
      (Nat.mem_primesLE.mp hz').1⟩)
  have pt (n : ℕ) (hn : n ∈ I) :
      ‖tauClassTest w S φ n (tauRoughDifference w n) - tauClassTest w S φ n (b n)‖ ≤
      D * ε * tauClassTest w S E n (b n) := by
    unfold tauClassTest
    split_ifs with hkeep
    · let j := dyadicSmoothPair w n
      let t := (tauRoughDifference w n : ℝ) - b n
      have hn0 := (show 0 < N by exact_mod_cast zero_lt_one.trans hN).trans_le (mem_Ico.mp hn).1
      have hzlog : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
      have hdiff_err : |t| ≤ log ((n : ℝ) + 1) / log z := by
        have h₀ := bigOmegaAbove_log_bound (by omega : 1 < z) hn0.ne'
        have h₁ := bigOmegaAbove_log_bound (by omega : 1 < z) (Nat.succ_ne_zero n)
        have hlt := log_le_log (by exact_mod_cast hn0 : (0 : ℝ) < n) (by linarith : (n : ℝ) ≤ n + 1)
        have h₂ := h₀.trans (div_le_div_of_nonneg_right hlt hzlog.le)
        dsimp only [t, b]; rw [tauRoughDifference, primeBandDifference, hbc, hbc,
          bigOmegaAbove_band_add hwz (Nat.succ_ne_zero n), bigOmegaAbove_band_add hwz hn0.ne']
        push_cast at h₁ ⊢; rw [abs_le]
        constructor <;> linarith only [h₁, h₂, Nat.cast_nonneg (α := ℝ) (bigOmegaAbove z n),
          Nat.cast_nonneg (α := ℝ) (bigOmegaAbove z (n + 1))]
      have hlog := log_le_log (show 0 < (n : ℝ) + 1 by positivity) (show (n : ℝ) + 1 ≤ 2 * N by exact_mod_cast (mem_Ico.mp hn).2)
      have hh : |t / R| ≤ ε := by
        rw [abs_div, abs_of_pos hp]; refine (div_le_div_of_nonneg_right hdiff_err hp.le).trans ?_
        rw [div_div]; exact (div_le_div_of_nonneg_right hlog (mul_pos hzlog hp).le).trans hs
      have hshift := hpert hp (b n - shift j) t (hh.trans hε1)
      have he : ((b n - shift j : ℤ) : ℝ) + t = tauRoughDifference w n - (shift j : ℝ) := by dsimp [t]; push_cast; ring
      rw [he, Int.cast_sub] at hshift
      exact hshift.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hD) (latticeEnvelope_range hR _).1)
    · simp
  have herr := (norm_sum_le ..).trans (sum_le_sum pt)
  rw [sum_sub_distrib, ← mul_sum] at herr
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (herr.trans (mul_le_mul_of_nonneg_left henv (mul_nonneg hD hε))) HT) |>.trans
  have hsmall := mul_le_mul_of_nonneg_right hε1 (show 0 ≤ D * (N : ℝ) * A * exp (-c * v) by positivity)
  have hmain : A * B + D * A ≤ K := by dsimp [K]; linarith
  have hextra : 4 * D ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hA.le hB, mul_nonneg hD hA.le]
  nlinarith only [hsmall, mul_le_mul_of_nonneg_right hmain (show 0 ≤ (N : ℝ) * exp (-c * v) by positivity),
    mul_le_mul_of_nonneg_right hextra (show 0 ≤ (N : ℝ) * ε * P by positivity)]

/-- Dyadic smoothed transfer at Stage 1 scales for ANY shift map `shift : ℕ × ℕ → ℤ`. -/
theorem gen_dyadic_smoothed_transfer (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput)
    (hM : MertensInput) (η : 𝓢(ℝ, ℂ)) (shift : ℕ × ℕ → ℤ) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N); let R := U ^ (1 / 4 : ℝ)
      ∀ (w : ℕ), (w : ℝ) ≤ U → ∀ S : Finset (ℕ × ℕ), (∀ j ∈ S, admissibleSmoothPair w j) →
      let band := modelPrimeBand w (lowPrimeCutoff N U)
      let M := primeModelSum .total (fun p : band => (p : ℕ))
      ‖(∑ n ∈ Ico N (2 * N), tauClassTest w S
        (fun j m => smoothingKernel η R ((m : ℝ) - shift j)) n (tauRoughDifference w n)) -
        (N : ℂ) * ∑ j ∈ S, (smoothPairModelMass w j : ℂ) * smoothedPointMass M η R (shift j)‖ ≤
        C * N / U ^ (5 / 8 : ℝ) := by
  obtain ⟨K, hK, c, hc, H⟩ := gen_class_smoothing_reduction hF hT η shift
  obtain ⟨B, hB, HB⟩ := independent_band_local_limit hM
  refine ⟨K * (1 + 4 * (B + 1)), by positivity, ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hvt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hut
  have hex := ((tendsto_exp_mul_div_rpow_atTop 10 c hc).comp hvt).eventually_ge_atTop 1
  filter_upwards [hnat.eventually HB, hut.eventually smoothPair_stage_scales,
    hut.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 : ℕ), hex,
    hut.eventually ((tendsto_exp_mul_div_rpow_atTop 2 1 one_pos).eventually_ge_atTop 1)]
    with N hband hsc hu hN hExp heU
  intro U R w hw S hS
  let v := U ^ (1 / 16 : ℝ); let Z := lowPrimeCutoff N U; let z := ⌊Z⌋₊
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : 1 < (N : ℝ) := by linarith
  change 1 ≤ U at hu
  have hU : 0 < U := by linarith
  have hv0 : 0 < v := rpow_pos_of_pos hU _
  obtain ⟨hv8, hvN, hz, hZ, _⟩ := hsc N hN' (by simp)
  change 8 ≤ v at hv8; change 2 ≤ z at hz; change Z = (N : ℝ) ^ (1 / v ^ 2 : ℝ) at hZ
  have hv1 : 1 ≤ v := by linarith
  have hvpow (n : ℕ) : v ^ n = U ^ ((1 / 16 : ℝ) * n) := (rpow_mul_natCast hU.le _ _).symm
  have hU16 : U = v ^ 16 := by simpa using (hvpow 16).symm
  have hR4 : R = v ^ 4 := by dsimp [R]; rw [hvpow]; norm_num
  have hroot : sqrt U = v ^ 8 := by rw [sqrt_eq_rpow, hvpow]; norm_num
  have hden : U ^ (5 / 8 : ℝ) = v ^ 10 := by convert (hvpow 10).symm using 2; norm_num
  have hExp' : exp (-c * v) ≤ 1 / v ^ 10 := by
    change 1 ≤ exp (c * v) / v ^ (10 : ℝ) at hExp
    rw [rpow_ofNat, le_div_iff₀ (pow_pos hv0 _), one_mul] at hExp
    rw [neg_mul, exp_neg, one_div]; exact inv_anti₀ (pow_pos hv0 _) hExp
  have hR : 1 ≤ R := hR4 ▸ one_le_pow₀ hv1
  have hZpos : 0 < Z := rpow_pos_of_pos (by linarith : 0 < (N : ℝ)) _
  have hzle : (z : ℝ) ≤ Z := Nat.floor_le hZpos.le
  have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogN : log N ≤ 2 * v ^ 2 * log z := by
    have hzz : Z ≤ (z : ℝ) ^ 2 := by
      have h' := Nat.lt_floor_add_one Z; change Z < (z : ℝ) + 1 at h'
      have hz' : (2 : ℝ) ≤ z := by exact_mod_cast hz
      nlinarith only [h', hz', sq_nonneg ((z : ℝ) - 2)]
    have hl := log_le_log hZpos hzz
    rw [log_pow, hZ, log_rpow (by linarith : 0 < (N : ℝ))] at hl; norm_num only [Nat.cast_ofNat] at hl
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hv0)] at hl; linarith only [hl]
  have hratio : log (2 * N) / (log z * R) ≤ 4 / v ^ 2 := by
    have h2 := log_le_log (by norm_num : (0 : ℝ) < 2) hN2
    rw [log_mul (by norm_num) (by linarith : (N : ℝ) ≠ 0), hR4,
      div_le_div_iff₀ (mul_pos hlogz (pow_pos hv0 _)) (sq_pos_of_pos hv0)]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg v), mul_le_mul_of_nonneg_right hlogN (sq_nonneg v)]
  have hε1 : 4 / v ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hv0)).mpr (by nlinarith only [hv8, sq_nonneg (v - 2)])
  have hx : sqrt (N : ℝ) / 2 ≤ N := by
    have H' := sq_sqrt (by linarith : 0 ≤ (N : ℝ)); nlinarith only [hN2, H', sq_nonneg (sqrt (N : ℝ) - 1)]
  have hwz : w ≤ z := by
    apply Nat.le_floor; apply hw.trans
    have hLOG : log (N : ℝ) = exp U := (exp_log (log_pos hN')).symm
    change 1 ≤ exp (1 * U) / U ^ (2 : ℝ) at heU
    rw [one_mul, rpow_ofNat, le_div_iff₀ (sq_pos_of_pos hU), one_mul] at heU
    have hv2 : v ^ 2 ≤ U := by
      rw [hvpow]
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hu (by norm_num : (1 / 16 * (2 : ℕ) : ℝ) ≤ 1)
    rw [hZ, ← log_le_log_iff hU (rpow_pos_of_pos (zero_lt_one.trans hN') _),
      log_rpow (zero_lt_one.trans hN'), one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hv0), hLOG]
    exact (mul_le_mul (log_le_self hU.le) hv2 (sq_nonneg _) hU.le).trans (by simpa only [pow_two] using heU)
  let band := z.primesLE \ w.primesLE
  have hbandEq : modelPrimeBand w Z = band := by simp [modelPrimeBand, primesTo, band, z]
  let M := primeModelSum .total (fun p : band => (p : ℕ))
  have hP (m : ℤ) : M.real {m} ≤ (B + 1) / v ^ 8 := by
    have HH := hband N hx le_rfl w hw .total m
    change |(primeModelSum .total (fun p : modelPrimeBand w Z ↦ (p : ℕ))).real {m} - _| ≤ B / U at HH
    rw [hbandEq] at HH
    have hE : exp (-((m : ℝ) ^ 2) / (4 * U)) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hπ : 1 ≤ 2 * sqrt π := by nlinarith [sq_sqrt pi_nonneg, sqrt_nonneg π, pi_gt_three]
    have hg : exp (-((m : ℝ) ^ 2) / (4 * U)) / (2 * sqrt (π * U)) ≤ 1 / v ^ 8 := by
      rw [sqrt_mul pi_nonneg, hroot, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hE (pow_nonneg hv0.le 8), mul_le_mul_of_nonneg_right hπ (pow_nonneg hv0.le 8)]
    have hB' : B / U ≤ B / v ^ 8 := by
      rw [hU16]; exact div_le_div_of_nonneg_left hB.le (pow_pos hv0 _) (pow_le_pow_right₀ hv1 (by decide))
    change |M.real {m} - _| ≤ B / U at HH
    linarith only [(abs_le.mp HH).2, hg, hB', show (B + 1) / v ^ 8 = B / v ^ 8 + 1 / v ^ 8 by ring]
  have hr := H hN' hv8 hvN hz (hzle.trans_eq hZ) hwz hR (by positivity) hε1 hratio (show 0 ≤ (B + 1) / v ^ 8 by positivity) S hS hP
  intro band' M'
  change ‖_ - (N : ℂ) * ∑ j ∈ S, (smoothPairModelMass w j : ℂ) * smoothedPointMass
    (primeModelSum .total (fun p : modelPrimeBand w Z => (p : ℕ))) η R (shift j)‖ ≤ _
  rw [hbandEq, hden]
  refine hr.trans ?_
  calc _ ≤ K * N * (1 / v ^ 10 + 4 / v ^ 2 * ((B + 1) / v ^ 8)) := by gcongr
       _ = _ := by field_simp [hv0.ne']

theorem piltz_smooth_mass_error {k w : ℕ} (hk : 2 ≤ k) (hw : 0 < w) (S : Finset (ℕ × ℕ))
    (hS : ∀ j ∈ S, admissibleSmoothPair w j) :
    |(∑ j ∈ S, if piltzCoreMatch k j then smoothPairModelMass w j else 0) - cPiltz k| ≤
      (1 - ∑ j ∈ S, smoothPairModelMass w j) + 2 / (w : ℝ) := by
  let μ := independentJumpLaw .total (fun p : Nat.primesLE w => (p : ℕ))
  let probs (p : Nat.primesLE w) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
  let _ : IsProbabilityMeasure μ := by unfold μ independentJumpLaw; infer_instance
  let st (j : ℕ × ℕ) : Nat.primesLE w → ℤ := fun p => pairValuation j.1 j.2 p
  have hp_prod {d : ℕ} (hd : d ≠ 0) (hs : ∀ p ∈ d.primeFactors, p ≤ w) :
      piltzDivisor k d = ∏ p ∈ Nat.primesLE w, Nat.choose (d.factorization p + k - 1) (k - 1) := by
    rw [piltzDivisor, ite_eq_right hd]
    apply Finset.prod_subset (fun p hp => Nat.mem_primesLE.mpr ⟨hs p hp, Nat.prime_of_mem_primeFactors hp⟩)
    intro p _ hp; rw [Finsupp.notMem_support_iff.mp hp, zero_add, Nat.choose_self]
  have hiff (j : ℕ × ℕ) (hj : admissibleSmoothPair w j) : st j ∈ piltzCoreEvent k w ↔ piltzCoreMatch k j := by
    obtain ⟨h1, h2, hc, hs, ht⟩ := hj
    have hv (p : Nat.primesLE w) : (-(pairValuation j.1 j.2 p)).toNat = j.1.factorization p ∧
        (pairValuation j.1 j.2 p).toNat = j.2.factorization p := by
      by_cases hpd : (p : ℕ) ∣ j.1
      · have hz := Nat.factorization_eq_zero_of_not_dvd (show ¬(p : ℕ) ∣ j.2 from
          fun he => Nat.not_coprime_of_dvd_of_dvd (Nat.one_lt_of_mem_primesLE p.2) hpd he hc)
        simp [pairValuation, hz]
      · simp [pairValuation, Nat.factorization_eq_zero_of_not_dvd hpd]
    change kCore k (∏ p : Nat.primesLE w, ((-pairValuation j.1 j.2 p).toNat + k - 1).choose (k - 1)) =
        kCore k (∏ p : Nat.primesLE w, ((pairValuation j.1 j.2 p).toNat + k - 1).choose (k - 1)) ↔ _
    simp only [fun p => (hv p).1, fun p => (hv p).2]
    rw [Finset.prod_coe_sort (Nat.primesLE w) (fun p => (j.1.factorization p + k - 1).choose (k - 1)),
        Finset.prod_coe_sort (Nat.primesLE w) (fun p => (j.2.factorization p + k - 1).choose (k - 1)),
        ← hp_prod h1 hs, ← hp_prod h2 ht]
    rfl
  let T := S.image st; let A := piltzCoreEvent k w
  have inj : Set.InjOn st S := fun i hi j hj hh => admissible_pairValuation_injective (hS i hi) (hS j hj) hh
  have hT : μ.real (T : Set (Nat.primesLE w → ℤ)) = ∑ j ∈ S, smoothPairModelMass w j := by
    rw [← sum_measureReal_singleton, Finset.sum_image inj]; rfl
  have hA : μ.real A = cPiltzCut k w := (cPiltzCut_eq_jumpLaw k w).symm
  have hAT : μ.real (A ∩ (T : Set _)) = ∑ j ∈ S, if piltzCoreMatch k j then smoothPairModelMass w j else 0 := by
    have hs : A ∩ (T : Set _) = ((T.filter (· ∈ A)) : Set _) := by ext x; simp [and_comm]
    rw [hs, ← sum_measureReal_singleton, Finset.sum_filter, Finset.sum_image inj]
    apply sum_congr rfl; intro j hj
    change (if st j ∈ piltzCoreEvent k w then μ.real {st j} else 0) = _
    simp only [hiff j (hS j hj)]; rfl
  rw [← hAT, ← hT]
  refine (abs_sub_le _ (μ.real A) _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono Set.inter_subset_left)), neg_sub]
    have hh := measureReal_sdiff (μ := μ) (show A ∩ (T : Set _) ⊆ A from Set.inter_subset_left)
      (Set.to_countable _ |>.measurableSet)
    rw [← hh, ← probReal_univ (μ := μ), ← measureReal_compl (μ := μ) T.measurableSet]
    exact measureReal_mono fun x hx hmem => hx.2 ⟨hx.1, hmem⟩
  · rw [hA, abs_sub_comm]; exact cPiltz_truncation_error hk hw

end
end AllScalesEPSElliott
