import AllScalesEPSElliott.Applications.ShiftedBigOmegaModel
import AllScalesEPSElliott.Assembly.FourierAssembly
import AllScalesEPSElliott.LowFrequency.DyadicSmoothing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Per-profile smoothed transfer bound for `Ω(n + h) - Ω(n)` on each fixed bad-prime
profile `(a, c) ∈ badProfiles l h T`, separated from `ShiftedBigOmegaLLT.lean`
to keep elaboration fast and modular (`≤ 250` lines).
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap FourierTransform

noncomputable section

private theorem integral_sum_jumpLaw_congr {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (G : ℤ → ℂ) :
    (∫ x : S₁ → ℤ, G (∑ p : S₁, x p) ∂independentJumpLaw .total (fun p : S₁ => (p : ℕ))) =
    (∫ x : S₂ → ℤ, G (∑ p : S₂, x p) ∂independentJumpLaw .total (fun p : S₂ => (p : ℕ))) := by
  subst hS; rfl

private theorem smoothState_sum_congr {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (n h : ℕ) :
    (∑ p : S₁, pairValuation (smoothPartOn S₁ n) (smoothPartOn S₁ (n + h)) (p : ℕ)) =
    (∑ p : S₂, pairValuation (smoothPartOn S₂ n) (smoothPartOn S₂ (n + h)) (p : ℕ)) := by
  subst hS; rfl

/-- Per-profile smoothed transfer bound for `Ω(n + h) - Ω(n)` at a fixed scale `N`
and bad-prime profile `ac ∈ badProfiles l h T`. -/
theorem shifted_bigOmega_profile_bound
    {η : 𝓢(ℝ, ℂ)} {Ktr ctr Kper Bmod U v R : ℝ} {N z h l T : ℕ} {b m : ℤ}
    {ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)}
    (hKtr : 0 ≤ Ktr) (hKper : 0 ≤ Kper) (hBmod : 0 < Bmod) (hN1 : 1 < (N : ℝ)) (hU16 : 16 ≤ U)
    (hv16 : 16 ≤ v) (hR4 : 4 < R) (hU16p : U = v ^ 16) (h58 : U ^ (5 / 8 : ℝ) = v ^ 10)
    (hvN8 : v ≤ log N / 8) (hz2 : 2 ≤ z) (hzle : (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ))
    (hl : 1 ≤ l) (hh : 1 ≤ h) (hhN : h ≤ N) (hT1 : 1 ≤ T) (hN16 : 16 ≤ N)
    (hThi : (T : ℝ) ≤ 2 * U ^ 2)
    (hMN8 : (l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * U ^ 2) ^ (badPrimes l h).card ≤ (N : ℝ) ^ (1 / 8 : ℝ))
    (hε_le : log (3 * N) / (log z * R) ≤ 4 / v ^ 2)
    (hε1 : 4 / v ^ 2 ≤ 1)
    (hper : ∀ {R : ℝ}, 0 < R → ∀ (j : ℤ) (e : ℝ), |e / R| ≤ 1 →
      ‖smoothingKernel η R ((j : ℝ) + e) - smoothingKernel η R (j : ℝ)‖ ≤
        Kper * |e / R| * latticeEnvelope R j)
    (htr : ∀ {N z M h : ℕ} {b : ℤ} {v : ℝ},
      1 < (N : ℝ) → 16 ≤ v → v ≤ log N / 8 → 2 ≤ z → (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) →
      1 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) → 1 ≤ h → h ≤ N →
      ∀ (F : (shiftedPrimes z M h → ℤ) → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖F x‖ ≤ B) →
        ‖(∑ n ∈ (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (M : ℤ)],
            F (shiftedSmoothState z M h (shiftedSmoothPair z M h n))) -
          ((N : ℂ) / (M : ℂ)) *
            (∫ x, F x ∂independentJumpLaw .total (fun p : shiftedPrimes z M h => (p : ℕ)))‖ ≤
          B * Ktr * N * exp (-ctr * v))
    (hmodN : ∀ k : ℤ,
      |(primeModelSum .total (fun p : shiftedPrimes z l h => (p : ℕ))).real {k} -
        latticeGaussianMass U k| ≤ Bmod / U)
    (hac : ac ∈ badProfiles l h T) :
    let P := shiftedPrimes z l h
    let M := primeModelSum .total (fun p : P => (p : ℕ))
    let Bη := (SchwartzMap.seminorm ℝ 0 0) (𝓕 η)
    let m' := m - badProfileBigOmegaShift ac.1 ac.2
    let Bac := (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n
    ‖(∑ n ∈ Bac, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m)) -
        ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) * smoothedPointMass M η R m'‖ ≤
      (badValidResidues l h b ac.1 ac.2).card * (Bη * Ktr + 4 * Kper * Ktr) * N * exp (-ctr * v) +
      (badProfileWeight l h b ac.1 ac.2) * (16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ)) := by
  intro P M Bη m' Bac
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hUpos : 0 < U := by linarith only [hU16]
  have hv0 : 0 < v := by linarith only [hv16]
  have hR0 : 0 < R := by linarith only [hR4]
  have hBη : 0 ≤ Bη := apply_nonneg _ _
  have hrt8 : sqrt U = v ^ 8 := by
    rw [hU16p, show v ^ 16 = (v ^ 8) ^ 2 by ring, sqrt_sq (pow_nonneg hv0.le 8)]
  have hker_bdd (t : ℝ) : ‖smoothingKernel η R t‖ ≤ Bη := by
    dsimp only [smoothingKernel]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hR0).mpr (by linarith only [hR4]))).trans
      (SchwartzMap.norm_le_seminorm ℝ _ _)
  have hPprime : ∀ p : P, ((p : ℕ)).Prime := fun p => Nat.prime_of_mem_primesLE (mem_filter.mp p.2).1
  let μJ := independentJumpLaw .total (fun p : P => (p : ℕ))
  let probs (p : P) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hPprime p).two_le))
  have hμJ : IsProbabilityMeasure μJ := by unfold μJ independentJumpLaw; infer_instance
  have hMprob : IsProbabilityMeasure M := by
    dsimp only [M]; unfold primeModelSum
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr hμJ
  have hMcap (k : ℤ) : M.real {k} ≤ (Bmod + 1) / v ^ 8 := by
    have hm := hmodN k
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
  have hint_env : ‖∫ x : P → ℤ, (latticeEnvelope R ((∑ p : P, x p) - m') : ℂ) ∂μJ‖ ≤ 4 * (Bmod + 1) / v ^ 8 := by
    have heq : (∫ x : P → ℤ, (latticeEnvelope R ((∑ p : P, x p) - m') : ℂ) ∂μJ) =
        ((∫ k : ℤ, latticeEnvelope R (k - m') ∂M : ℝ) : ℂ) := by
      dsimp only [M, primeModelSum, μJ]
      rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      exact integral_ofReal
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => by dsimp only [latticeEnvelope]; positivity)]
    obtain ⟨hsE, hsumE⟩ := latticeEnvelope_bound (by linarith only [hR4] : 1 ≤ R)
    have hintM : Integrable (fun k : ℤ => latticeEnvelope R (k - m')) M :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [latticeEnvelope]; positivity), latticeEnvelope, div_le_one (by positivity)]
        have h1 : R ≤ R + |(((k - m' : ℤ) : ℝ))| := le_add_of_nonneg_right (abs_nonneg _)
        calc R = R * 1 := (mul_one R).symm
          _ ≤ (R + |(((k - m' : ℤ) : ℝ))|) * (R + |(((k - m' : ℤ) : ℝ))|) :=
              mul_le_mul h1 (by linarith only [hR4, h1]) zero_le_one (by linarith only [hR4, h1])
          _ = (R + |(((k - m' : ℤ) : ℝ))|) ^ 2 := (sq _).symm)
    rw [integral_countable hintM]
    have H := (Equiv.addLeft m').tsum_eq (fun k : ℤ => M.real {k} • latticeEnvelope R (k - m'))
    simp only [Equiv.coe_addLeft, add_sub_cancel_left, smul_eq_mul] at H ⊢; rw [← H]
    have hpt (k : ℤ) : M.real {m' + k} * latticeEnvelope R k ≤ ((Bmod + 1) / v ^ 8) * latticeEnvelope R k :=
      mul_le_mul_of_nonneg_right (hMcap _) (by dsimp only [latticeEnvelope]; positivity)
    have hss := (hsE.mul_left ((Bmod + 1) / v ^ 8)).of_nonneg_of_le (fun k => mul_nonneg measureReal_nonneg (by dsimp only [latticeEnvelope]; positivity)) hpt
    refine (hss.tsum_le_tsum hpt (hsE.mul_left _)).trans ?_
    rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left hsumE (by positivity)).trans_eq (by ring)
  let Mac := badProfileMod l h ac.1 ac.2
  have hMac1 : 1 ≤ Mac := badProfileMod_pos hl ac.1 ac.2
  have hMac_le : (Mac : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := badProfileMod_le hl hh hac
    rw [max_eq_left hT1] at h1
    have h2 : (Mac : ℝ) ≤ (l : ℝ) * ((l * h : ℕ) : ℝ) * (T : ℝ) ^ (badPrimes l h).card := by exact_mod_cast h1
    have h3 : (T : ℝ) ^ (badPrimes l h).card ≤ (2 * U ^ 2) ^ (badPrimes l h).card :=
      pow_le_pow_left₀ (Nat.cast_nonneg T) hThi _
    exact (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans hMN8
  have hPeq : shiftedPrimes z Mac h = P := shiftedPrimes_badProfileMod_eq z hl hh ac.1 ac.2
  let Fker_ac (x : shiftedPrimes z Mac h → ℤ) : ℂ :=
    smoothingKernel η R (((∑ p : shiftedPrimes z Mac h, x p : ℤ) : ℝ) - m')
  let Fenv_ac (x : shiftedPrimes z Mac h → ℤ) : ℂ :=
    (latticeEnvelope R ((∑ p : shiftedPrimes z Mac h, x p) - m') : ℂ)
  have hFker_b (x) : ‖Fker_ac x‖ ≤ Bη := hker_bdd _
  have hFenv_b (x) : ‖Fenv_ac x‖ ≤ 1 := by
    dsimp only [Fenv_ac]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by dsimp only [latticeEnvelope]; positivity)]
    rw [latticeEnvelope, div_le_one (by positivity)]
    have h1 : R ≤ R + |(((∑ p : shiftedPrimes z Mac h, x p) - m' : ℤ) : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
    calc R = R * 1 := (mul_one R).symm
      _ ≤ (R + |(((∑ p : shiftedPrimes z Mac h, x p) - m' : ℤ) : ℝ)|) * (R + |(((∑ p : shiftedPrimes z Mac h, x p) - m' : ℤ) : ℝ)|) :=
          mul_le_mul h1 (by linarith only [hR4, h1]) zero_le_one (by linarith only [hR4, h1])
      _ = (R + |(((∑ p : shiftedPrimes z Mac h, x p) - m' : ℤ) : ℝ)|) ^ 2 := (sq _).symm
  have hint_ker_ac : (∫ x : shiftedPrimes z Mac h → ℤ, Fker_ac x ∂independentJumpLaw .total (fun p : shiftedPrimes z Mac h => (p : ℕ))) =
      smoothedPointMass M η R m' := by
    have h1 := integral_sum_jumpLaw_congr hPeq (fun k : ℤ => smoothingKernel η R ((k : ℝ) - m'))
    rw [h1, ← integral_smoothingKernel_eq M η (by linarith only [hR4]) m']
    dsimp only [M, primeModelSum]
    rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have hint_env_ac : ‖∫ x : shiftedPrimes z Mac h → ℤ, Fenv_ac x ∂independentJumpLaw .total (fun p : shiftedPrimes z Mac h => (p : ℕ))‖ ≤
      4 * (Bmod + 1) / v ^ 8 := by
    rw [integral_sum_jumpLaw_congr hPeq (fun k : ℤ => (latticeEnvelope R (k - m') : ℂ))]
    exact hint_env
  have hBac_eq : Bac = (badValidResidues l h b ac.1 ac.2).biUnion fun r =>
      (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (Mac : ℤ)] :=
    filter_hasBadProfile_eq_biUnion (fun n hn => by have := (mem_Ico.mp hn).1; omega) hl ac.1 ac.2
  rw [hBac_eq, sum_biUnion (pairwiseDisjoint_badValidResidues ..)]
  have hmain_eq : ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) * smoothedPointMass M η R m' =
      ∑ _r ∈ badValidResidues l h b ac.1 ac.2, ((N : ℂ) / (Mac : ℂ)) * smoothedPointMass M η R m' := by
    rw [sum_const, nsmul_eq_mul]; unfold badProfileWeight; push_cast; ring
  rw [hmain_eq, ← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have hper_r (r : Fin Mac) (hr : r ∈ badValidResidues l h b ac.1 ac.2) :
      let Ir := (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (Mac : ℤ)]
      ‖(∑ n ∈ Ir, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m)) -
          ((N : ℂ) / (Mac : ℂ)) * smoothedPointMass M η R m'‖ ≤
        (Bη * Ktr + 4 * Kper * Ktr) * N * exp (-ctr * v) +
        (1 / (Mac : ℝ)) * (16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ)) := by
    intro Ir
    have htrK := htr (b := (r.1 : ℤ)) hN1 hv16 hvN8 hz2 hzle hMac1 hMac_le hh hhN Fker_ac hBη hFker_b
    have htrE := htr (b := (r.1 : ℤ)) hN1 hv16 hvN8 hz2 hzle hMac1 hMac_le hh hhN Fenv_ac zero_le_one hFenv_b
    rw [hint_ker_ac] at htrK
    have hpert_r : ‖(∑ n ∈ Ir, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m)) -
        ∑ n ∈ Ir, Fker_ac (shiftedSmoothState z Mac h (shiftedSmoothPair z Mac h n))‖ ≤
        Kper * (4 / v ^ 2) * (((N : ℝ) / Mac) * (4 * (Bmod + 1) / v ^ 8) + Ktr * N * exp (-ctr * v)) := by
      rw [← sum_sub_distrib]; refine (norm_sum_le ..).trans ?_
      have hpt (n : ℕ) (hn : n ∈ Ir) :
          ‖smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m) -
            Fker_ac (shiftedSmoothState z Mac h (shiftedSmoothPair z Mac h n))‖ ≤
          Kper * (4 / v ^ 2) * latticeEnvelope R ((∑ p : shiftedPrimes z Mac h, shiftedSmoothState z Mac h (shiftedSmoothPair z Mac h n) p) - m') := by
        obtain ⟨hIco, hnr⟩ := mem_filter.mp hn; obtain ⟨hnlo, hnhi⟩ := mem_Ico.mp hIco
        have hprof_n : hasBadProfile l h ac.1 ac.2 n :=
          ((hasBadProfile_iff_exists_residue hl (by omega) ac.1 ac.2).mpr ⟨r, hr, hnr⟩).2
        let j : ℤ := (∑ p : shiftedPrimes z Mac h, shiftedSmoothState z Mac h (shiftedSmoothPair z Mac h n) p) - m'
        let err : ℝ := ((((bigOmega (n + h) : ℤ) - bigOmega n - badProfileBigOmegaShift ac.1 ac.2 : ℤ) : ℝ) -
          ((∑ p : shiftedPrimes z Mac h, shiftedSmoothState z Mac h (shiftedSmoothPair z Mac h n) p : ℤ) : ℝ))
        have harg : ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m) = (j : ℝ) + err := by
          dsimp only [j, err, m']; push_cast; ring
        have hj : ((∑ p : shiftedPrimes z Mac h, shiftedSmoothState z Mac h (shiftedSmoothPair z Mac h n) p : ℤ) : ℝ) - m' = (j : ℝ) := by
          dsimp only [j]; push_cast; rfl
        have herr_le : |err / R| ≤ 4 / v ^ 2 := by
          rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
          have hsp : |err| ≤ log (3 * N) / log z := by
            dsimp only [err, shiftedSmoothState, shiftedSmoothPair]
            rw [smoothState_sum_congr hPeq n h]
            exact bigOmega_shifted_split (by omega) hz2 hl hh hhN hnlo hnhi hprof_n
          calc |err| ≤ log (3 * N) / log z := hsp
            _ = (log (3 * N) / (log z * R)) * R := by field_simp [hR0.ne']
            _ ≤ (4 / v ^ 2) * R := mul_le_mul_of_nonneg_right hε_le hR0.le
        dsimp only [Fker_ac]; rw [harg, hj]
        have hp := hper hR0 j err (herr_le.trans hε1)
        have hLnn : 0 ≤ latticeEnvelope R j := by dsimp only [latticeEnvelope]; positivity
        exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herr_le hKper) hLnn)
      refine (sum_le_sum hpt).trans ?_
      rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hreal_env : (∑ n ∈ Ir, latticeEnvelope R ((∑ p : shiftedPrimes z Mac h, shiftedSmoothState z Mac h (shiftedSmoothPair z Mac h n) p) - m')) =
          ‖∑ n ∈ Ir, Fenv_ac (shiftedSmoothState z Mac h (shiftedSmoothPair z Mac h n))‖ := by
        dsimp only [Fenv_ac]; rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sum_nonneg fun _ _ => by dsimp only [latticeEnvelope]; positivity)]
      rw [hreal_env]
      have htr2 := (norm_sub_norm_le _ _).trans htrE
      have hNMac : ‖((N : ℂ) / (Mac : ℂ)) * ∫ x : shiftedPrimes z Mac h → ℤ, Fenv_ac x ∂independentJumpLaw .total (fun p : shiftedPrimes z Mac h => (p : ℕ))‖ ≤
          ((N : ℝ) / Mac) * (4 * (Bmod + 1) / v ^ 8) := by
        rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left hint_env_ac (by positivity)
      linarith only [htr2, hNMac]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (∑ n ∈ Ir, smoothingKernel η R ((((bigOmega (n + h) : ℤ) - bigOmega n : ℤ) : ℝ) - m))
      (∑ n ∈ Ir, Fker_ac (shiftedSmoothState z Mac h (shiftedSmoothPair z Mac h n)))
      (((N : ℂ) / (Mac : ℂ)) * smoothedPointMass M η R m')
    have hv2le : 1 / v ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hv0)).mpr (one_le_pow₀ (by linarith only [hv16]))
    have hmul1 : Kper * (4 / v ^ 2) * (((N : ℝ) / Mac) * (4 * (Bmod + 1) / v ^ 8)) =
        (1 / (Mac : ℝ)) * (16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ)) := by
      rw [h58]; field_simp [hv0.ne', (show (Mac : ℝ) ≠ 0 by positivity)]; ring
    have hmul2 : Kper * (4 / v ^ 2) * (Ktr * N * exp (-ctr * v)) ≤ 4 * Kper * Ktr * N * exp (-ctr * v) := by
      have h4 : Kper * (4 / v ^ 2) ≤ 4 * Kper := by
        have := mul_le_mul_of_nonneg_left hv2le hKper
        linarith only [this, show Kper * (4 / v ^ 2) = 4 * (Kper * (1 / v ^ 2)) by ring]
      exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by ring)
    rw [mul_add] at hpert_r
    linarith only [htri, hpert_r, htrK, hmul1, hmul2,
      show (Bη * Ktr + 4 * Kper * Ktr) * N * exp (-ctr * v) =
        Bη * Ktr * N * exp (-ctr * v) + 4 * Kper * Ktr * N * exp (-ctr * v) by ring]
  refine (sum_le_sum hper_r).trans ?_
  rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  dsimp only [Mac]; unfold badProfileWeight; ring_nf; exact le_rfl

/-- Main-term comparison between the profile-weighted smoothed model and `(N / l) * G_U(m)`. -/
theorem shifted_bigOmega_main_err
    {η : 𝓢(ℝ, ℂ)} {Ksm Bmod U v R : ℝ} {N z h l T : ℕ} {b m : ℤ}
    (hKsm : 0 ≤ Ksm) (hBmod : 0 < Bmod) (hN0 : 0 < (N : ℝ)) (hU16 : 16 ≤ U)
    (hv16 : 16 ≤ v) (hR4 : 4 < R) (hU16p : U = v ^ 16) (hR4p : R = v ^ 4)
    (h58 : U ^ (5 / 8 : ℝ) = v ^ 10) (hl : 1 ≤ l) (hh : 1 ≤ h) (hT1 : 1 ≤ T) (hT2 : 2 ≤ T)
    (hTlo : U ^ 2 ≤ (T : ℝ)) (hThi : (T : ℝ) ≤ 2 * U ^ 2) (hlogTU : log (2 * U ^ 2) ≤ U ^ (3 / 8 : ℝ))
    (hsm : ∀ (M : Measure ℤ) [IsProbabilityMeasure M] {U R δ : ℝ},
      0 < U → 2 < R → 0 ≤ δ → (∀ k : ℤ, |M.real {k} - latticeGaussianMass U k| ≤ δ) →
      ∀ m : ℤ, ‖smoothedPointMass M η R m - (latticeGaussianMass U m : ℂ)‖ ≤ Ksm * (δ + R / U))
    (hmodN : ∀ k : ℤ,
      |(primeModelSum .total (fun p : shiftedPrimes z l h => (p : ℕ))).real {k} -
        latticeGaussianMass U k| ≤ Bmod / U) :
    let P := shiftedPrimes z l h
    let M := primeModelSum .total (fun p : P => (p : ℕ))
    let q := (badPrimes l h).card
    ‖(∑ ac ∈ badProfiles l h T, ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) *
        smoothedPointMass M η R (m - badProfileBigOmegaShift ac.1 ac.2)) -
      ((N : ℂ) / l) * (gaussianDensity U m : ℂ)‖ ≤
      ((N : ℝ) / l) * ((Ksm * (Bmod + 1) + 4 * (q : ℝ)) / U ^ (5 / 8 : ℝ)) + 4 * (q : ℝ) * N / U ^ (5 / 8 : ℝ) := by
  intro P M q
  have hUpos : 0 < U := by linarith only [hU16]
  have hv0 : 0 < v := by linarith only [hv16]
  have h58pos : 0 < U ^ (5 / 8 : ℝ) := rpow_pos_of_pos hUpos _
  have hPprime : ∀ p : P, ((p : ℕ)).Prime := fun p => Nat.prime_of_mem_primesLE (mem_filter.mp p.2).1
  let probs (p : P) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hPprime p).two_le))
  have hMprob : IsProbabilityMeasure M := by
    dsimp only [M]; unfold primeModelSum independentJumpLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  have hw_bounds := sum_badProfileWeight_bounds hl hh hT1 b
  have hw_le : ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2 ≤ 1 / (l : ℝ) := by
    linarith only [hw_bounds.1]
  let Smain : ℂ := ∑ ac ∈ badProfiles l h T, ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) * (gaussianDensity U m : ℂ)
  let Smod : ℂ := ∑ ac ∈ badProfiles l h T, ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) *
    smoothedPointMass M η R (m - badProfileBigOmegaShift ac.1 ac.2)
  have htri := norm_sub_le_norm_sub_add_norm_sub Smod Smain (((N : ℂ) / l) * (gaussianDensity U m : ℂ))
  have hpart1 : ‖Smod - Smain‖ ≤ ((N : ℝ) / l) * ((Ksm * (Bmod + 1) + 4 * (q : ℝ)) / U ^ (5 / 8 : ℝ)) := by
    dsimp only [Smod, Smain]; rw [← sum_sub_distrib]; refine (norm_sum_le ..).trans ?_
    have hpt (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) (hac : ac ∈ badProfiles l h T) :
        ‖((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) * smoothedPointMass M η R (m - badProfileBigOmegaShift ac.1 ac.2) -
          ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) * (gaussianDensity U m : ℂ)‖ ≤
        (N : ℝ) * badProfileWeight l h b ac.1 ac.2 * ((Ksm * (Bmod + 1) + 4 * (q : ℝ)) / U ^ (5 / 8 : ℝ)) := by
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (badProfileWeight_nonneg ..)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hN0.le (badProfileWeight_nonneg ..))
      let Δ := badProfileBigOmegaShift ac.1 ac.2
      have h1 := hsm M hUpos (by linarith only [hR4] : 2 < R) (div_nonneg hBmod.le hUpos.le) hmodN (m - Δ)
      have h2 : |latticeGaussianMass U (m - Δ : ℤ) - latticeGaussianMass U m| ≤ |(Δ : ℝ)| / U := by
        simpa only [Int.cast_sub] using latticeGaussianMass_shift_lipschitz hUpos m Δ
      have hΔ := abs_badProfileBigOmegaShift_le hT2 hac
      have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      have hlogT : log (T : ℝ) ≤ U ^ (3 / 8 : ℝ) := (log_le_log hTpos hThi).trans hlogTU
      have h4q : (0 : ℝ) ≤ 4 * (q : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg q)
      have hΔU : |(Δ : ℝ)| / U ≤ 4 * (q : ℝ) / U ^ (5 / 8 : ℝ) := by
        have hU38 : U = U ^ (3 / 8 : ℝ) * U ^ (5 / 8 : ℝ) := by rw [← rpow_add hUpos]; norm_num
        calc |(Δ : ℝ)| / U ≤ (4 * (q : ℝ) * log (T : ℝ)) / U := div_le_div_of_nonneg_right hΔ hUpos.le
          _ ≤ (4 * (q : ℝ) * U ^ (3 / 8 : ℝ)) / (U ^ (3 / 8 : ℝ) * U ^ (5 / 8 : ℝ)) := by
              rw [← hU38]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogT h4q) hUpos.le
          _ = 4 * (q : ℝ) / U ^ (5 / 8 : ℝ) := by field_simp [(rpow_pos_of_pos hUpos (3 / 8 : ℝ)).ne']
      have hRU : R / U ≤ 1 / U ^ (5 / 8 : ℝ) := by
        rw [h58, hU16p, hR4p, div_le_div_iff₀ (pow_pos hv0 16) (pow_pos hv0 10)]
        have h14 : v ^ 14 ≤ v ^ 16 := pow_le_pow_right₀ (by linarith only [hv16]) (by decide)
        linarith only [h14, show v ^ 4 * v ^ 10 = v ^ 14 by ring, show 1 * v ^ 16 = v ^ 16 by ring]
      have hBU : Bmod / U ≤ Bmod / U ^ (5 / 8 : ℝ) := by
        rw [h58, hU16p]; exact div_le_div_of_nonneg_left hBmod.le (pow_pos hv0 10) (pow_le_pow_right₀ (by linarith only [hv16]) (by decide))
      have htri' := norm_sub_le_norm_sub_add_norm_sub (smoothedPointMass M η R (m - Δ))
        (latticeGaussianMass U (m - Δ : ℤ) : ℂ) (latticeGaussianMass U m : ℂ)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri'
      have hB1 : Bmod / U + R / U ≤ (Bmod + 1) / U ^ (5 / 8 : ℝ) := by
        linarith only [hBU, hRU, show (Bmod + 1) / U ^ (5 / 8 : ℝ) = Bmod / U ^ (5 / 8 : ℝ) + 1 / U ^ (5 / 8 : ℝ) by ring]
      have h1' : ‖smoothedPointMass M η R (m - Δ) - (latticeGaussianMass U (m - Δ : ℤ) : ℂ)‖ ≤
          Ksm * ((Bmod + 1) / U ^ (5 / 8 : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left hB1 hKsm)
      have h2' : |latticeGaussianMass U (m - Δ : ℤ) - latticeGaussianMass U m| ≤ 4 * (q : ℝ) / U ^ (5 / 8 : ℝ) :=
        h2.trans hΔU
      have hrhs : Ksm * ((Bmod + 1) / U ^ (5 / 8 : ℝ)) + 4 * (q : ℝ) / U ^ (5 / 8 : ℝ) =
          (Ksm * (Bmod + 1) + 4 * (q : ℝ)) / U ^ (5 / 8 : ℝ) := by ring
      change ‖smoothedPointMass M η R (m - Δ) - (latticeGaussianMass U m : ℂ)‖ ≤ _
      linarith only [htri', h1', h2', hrhs]
    refine (sum_le_sum hpt).trans ?_
    rw [← sum_mul, ← mul_sum]
    have hcoeff : 0 ≤ (Ksm * (Bmod + 1) + 4 * (q : ℝ)) / U ^ (5 / 8 : ℝ) :=
      div_nonneg (add_nonneg (mul_nonneg hKsm (by linarith only [hBmod])) (mul_nonneg (by norm_num) (Nat.cast_nonneg q))) h58pos.le
    calc (N : ℝ) * (∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2) * ((Ksm * (Bmod + 1) + 4 * (q : ℝ)) / U ^ (5 / 8 : ℝ))
        ≤ (N : ℝ) * (1 / (l : ℝ)) * ((Ksm * (Bmod + 1) + 4 * (q : ℝ)) / U ^ (5 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le hN0.le) hcoeff
      _ = ((N : ℝ) / l) * ((Ksm * (Bmod + 1) + 4 * (q : ℝ)) / U ^ (5 / 8 : ℝ)) := by ring
  have hpart2 : ‖Smain - ((N : ℂ) / l) * (gaussianDensity U m : ℂ)‖ ≤ 4 * (q : ℝ) * N / U ^ (5 / 8 : ℝ) := by
    have hSeq : Smain - ((N : ℂ) / l) * (gaussianDensity U m : ℂ) =
        (((N : ℝ) * ((∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2) - 1 / (l : ℝ)) * gaussianDensity U m : ℝ) : ℂ) := by
      dsimp only [Smain]; rw [← sum_mul, ← mul_sum]; push_cast; ring
    rw [hSeq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hN0]
    have hG : |gaussianDensity U m| ≤ 1 := by
      unfold gaussianDensity latticeGaussianMass
      have hden : 0 < 2 * sqrt (π * U) := mul_pos (by norm_num) (sqrt_pos.mpr (mul_pos pi_pos hUpos))
      rw [abs_of_nonneg (div_nonneg (exp_pos _).le hden.le), div_le_one hden]
      have hE : exp (-((m : ℝ) ^ 2) / (4 * U)) ≤ 1 :=
        exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith only [hUpos]))
      have hd : 1 ≤ sqrt (π * U) := Real.one_le_sqrt.mpr (by nlinarith only [pi_gt_three, hU16])
      linarith only [hE, hd]
    have hdiff_w : |(∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2) - 1 / (l : ℝ)| ≤ 4 * (q : ℝ) / T := by
      rw [abs_sub_comm, abs_of_nonneg hw_bounds.1]; exact hw_bounds.2
    have hU2_58 : U ^ (5 / 8 : ℝ) ≤ U ^ 2 := by
      rw [show U ^ 2 = U ^ (2 : ℝ) by norm_cast]
      exact rpow_le_rpow_of_exponent_le (by linarith only [hU16]) (by norm_num)
    have h4qN : 0 ≤ 4 * (q : ℝ) * (N : ℝ) := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q)) hN0.le
    calc (N : ℝ) * |(∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2) - 1 / (l : ℝ)| * |gaussianDensity U m|
        ≤ (N : ℝ) * (4 * (q : ℝ) / T) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff_w hN0.le) hG (abs_nonneg _)
            (mul_nonneg hN0.le (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q)) (Nat.cast_nonneg T)))
      _ = 4 * (q : ℝ) * N / T := by ring
      _ ≤ 4 * (q : ℝ) * N / U ^ (5 / 8 : ℝ) := div_le_div_of_nonneg_left h4qN h58pos (hU2_58.trans hTlo)
  exact htri.trans (add_le_add hpart1 hpart2)

end
end AllScalesEPSElliott
