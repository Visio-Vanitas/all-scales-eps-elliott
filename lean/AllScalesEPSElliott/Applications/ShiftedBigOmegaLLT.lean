import AllScalesEPSElliott.Applications.ShiftedBigOmegaDyadic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
All-scales shifted & arithmetic-progression local limit theorem for `Ω(n + h) - Ω(n)`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical

noncomputable section

/-- **All-Scales Shifted & AP Local Limit Theorem for `Ω(n + h) - Ω(n)`.** -/
theorem all_scales_shifted_ap_bigOmega_llt (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) (h l : ℕ) (hh : 1 ≤ h) (hl : 1 ≤ l) (b : ℤ) :
    ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, let U := log (log X)
      ∀ m : ℤ, |(l / X) * (countDiffBigOmegaAPShift X h l b m : ℝ) - gaussianDensity U m| ≤
        K / U ^ (5 / 8 : ℝ) := by
  obtain ⟨Cdyad, hCdyad, hdyad⟩ := shifted_bigOmega_dyadic_llt hθ hV hMRT h007 h l hh hl b
  let P_pred (m : ℤ) (n : ℕ) : Prop := (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ (bigOmega (n + h) : ℤ) - bigOmega n = m
  let D_tgt (m : ℤ) (U : ℝ) : ℝ := (1 / (l : ℝ)) * gaussianDensity U m
  have hDbdd : ∀ᶠ U : ℝ in atTop, ∀ m : ℤ, |D_tgt m U| ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU m
    dsimp only [D_tgt, gaussianDensity, latticeGaussianMass]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (l : ℝ)), abs_of_nonneg (by positivity)]
    have h1l : (1 : ℝ) / l ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)
    have hE : exp (-((m : ℝ) ^ 2) / (4 * U)) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hd : 1 ≤ 2 * sqrt (π * U) := by
      have : 1 ≤ sqrt (π * U) := Real.one_le_sqrt.mpr (by nlinarith [pi_gt_three, hU])
      linarith
    exact (mul_le_of_le_one_left (by positivity) h1l).trans ((div_le_one (by positivity)).mpr (by linarith))
  have hDvar : ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, sqrt X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ X → ∀ m : ℤ,
      |D_tgt m (log (log N)) - D_tgt m (log (log X))| ≤ (12 * log 4) / (log (log X)) ^ (5 / 8 : ℝ) := by
    have hut := tendsto_log_atTop.comp tendsto_log_atTop
    filter_upwards [eventually_ge_atTop (16 : ℝ), hut.eventually_ge_atTop (max 2 (2 * log 4))] with X hX hU N hNlo hNhi m
    have hU2 : 2 ≤ log (log X) := (le_max_left ..).trans hU
    have hU4 : 2 * log 4 ≤ log (log X) := (le_max_right ..).trans hU
    have hXpos : 0 < X := by linarith
    have hroot : 4 ≤ sqrt X := by
      have : (4 : ℝ) = sqrt 16 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      rw [this]; exact sqrt_le_sqrt hX
    have hxle : sqrt X / 2 ≤ X / 2 := by nlinarith [sq_sqrt hXpos.le, sq_nonneg (sqrt X - 1), hX]
    have hll := (dyadic_loglog_variation hX ⟨le_rfl, hxle⟩).1.trans (log_le_log (log_pos (by linarith)) (log_le_log (by linarith) hNlo))
    have hhi := log_le_log (log_pos (by linarith)) (log_le_log (by linarith) hNhi)
    have hgv := gaussian_variance_error (U := log (log X)) (V := log (log N)) (by linarith) (by linarith) m
    rw [abs_of_nonpos (sub_nonpos.mpr hhi)] at hgv
    have hgv2 : |gaussianDensity (log (log N)) m - gaussianDensity (log (log X)) m| ≤
        12 * log 4 / (sqrt (log (log X))) ^ 3 := hgv.trans (by gcongr; linarith)
    have hsig : (log (log X)) ^ (5 / 8 : ℝ) ≤ (sqrt (log (log X))) ^ 3 := by
      rw [sqrt_eq_rpow, ← rpow_mul_natCast (by linarith : 0 ≤ log (log X))]
      exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    dsimp only [D_tgt]; rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (l : ℝ))]
    refine (mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity))).trans ?_
    exact hgv2.trans (div_le_div_of_nonneg_left (by positivity [log_pos (by norm_num : (1 : ℝ) < 4)])
      (rpow_pos_of_pos (by linarith) _) hsig)
  obtain ⟨Kpref, hKpref, hpref⟩ := pred_prefix_of_dyadic_generic P_pred D_tgt (fun _ _ => True) (fun _ _ => True)
    (by norm_num : (0 : ℝ) < 5 / 8) (by positivity [log_pos (by norm_num : (1 : ℝ) < 4)])
    (div_pos hCdyad (by positivity : (0 : ℝ) < (l : ℝ)))
    (Filter.Eventually.of_forall fun _ _ _ _ _ _ => trivial) hDbdd hDvar
    (hdyad.mono fun N hN m _ => by
      have hcard : (@Finset.filter ℕ (P_pred m) (fun n => Classical.propDecidable _) (Ico N (2 * N))).card =
          ((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ (bigOmega (n + h) : ℤ) - bigOmega n = m).card :=
        congrArg Finset.card (Finset.filter_congr_decidable (s := Ico N (2 * N)) (p := P_pred m) _)
      rw [hcard]; exact hN m)
  refine ⟨(l : ℝ) * Kpref, by positivity, ?_⟩
  filter_upwards [hpref, eventually_gt_atTop (0 : ℝ)] with X hX hXpos U m
  have h1 : |(countDiffBigOmegaAPShift X h l b m : ℝ) / X - (1 / (l : ℝ)) * gaussianDensity U m| ≤
      Kpref / U ^ (5 / 8 : ℝ) := by
    have hcard : countDiffBigOmegaAPShift X h l b m =
        (@Finset.filter ℕ (P_pred m) (fun n => Classical.propDecidable _) (Icc 1 ⌊X⌋₊)).card :=
      congrArg Finset.card (Finset.filter_congr_decidable (s := Icc 1 ⌊X⌋₊) (p := P_pred m) _).symm
    rw [hcard]; exact hX m trivial
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  calc |(l / X) * (countDiffBigOmegaAPShift X h l b m : ℝ) - gaussianDensity U m|
      = |(l : ℝ) * ((countDiffBigOmegaAPShift X h l b m : ℝ) / X - (1 / (l : ℝ)) * gaussianDensity U m)| := by
          congr 1; field_simp [hl0]
    _ = (l : ℝ) * |(countDiffBigOmegaAPShift X h l b m : ℝ) / X - (1 / (l : ℝ)) * gaussianDensity U m| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
    _ ≤ (l : ℝ) * (Kpref / U ^ (5 / 8 : ℝ)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg l)
    _ = (l : ℝ) * Kpref / U ^ (5 / 8 : ℝ) := by ring

end
end AllScalesEPSElliott
