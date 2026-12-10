import AllScalesEPSElliott.LowFrequency.PrimeJumps
import AllScalesEPSElliott.LowFrequency.FourierCutoffAndPoisson
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Set MeasureTheory Complex Real
open scoped FourierTransform

private theorem mass_summable (μ : Measure ℤ) [IsFiniteMeasure μ] :
    Summable (fun j : ℤ ↦ μ.real {j}) := by
  refine summable_of_sum_le (c := μ.real univ) (fun _ ↦ measureReal_nonneg) (fun s ↦ ?_)
  rw [sum_measureReal_singleton]
  exact measureReal_mono (subset_univ _)

/-- One full period of an integer-valued law's characteristic function,
extended by zero outside the period for comparison with a real Gaussian. -/
noncomputable def latticeWindow (μ : Measure ℤ) (a : ℝ) : ℂ :=
  (Ioc (-(1/2) : ℝ) (1/2)).indicator
    (fun u ↦ charFun (μ.map ((↑) : ℤ → ℝ)) (2 * π * u)) a

private theorem circle_char (μ : Measure ℤ) [IsFiniteMeasure μ] (a : ℝ) :
    (∑' j : ℤ, fourier j (a : UnitAddCircle) • (μ.real {j} : ℂ)) =
      charFun (μ.map ((↑) : ℤ → ℝ)) (2 * π * a) := by
  rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  rw [integral_countable]
  · apply tsum_congr
    intro j
    rw [fourier_coe_apply, smul_eq_mul, Complex.real_smul, mul_comm]
    congr 2
    push_cast
    ring
  · apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    filter_upwards with j
    simp [Complex.norm_exp]

/-- Exact Fourier inversion at every lattice point. -/
theorem lattice_fourier_inversion (μ : Measure ℤ) [IsFiniteMeasure μ] (m : ℤ) :
    (μ.real {m} : ℂ) = ∫ a : ℝ, additiveChar a (-m) * latticeWindow μ a := by
  let c (j : ℤ) : ℂ := μ.real {j}
  have h : Summable (fun j ↦ ‖c j‖) := by
    simpa [c, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using mass_summable μ
  have hi := congrFun (fourierCoeff_tsum_fourier_smul (T := (1 : ℝ)) h) m
  rw [fourierCoeff_eq_intervalIntegral _ m (-(1/2))] at hi
  norm_num only [one_div_one, one_smul] at hi
  rw [intervalIntegral.integral_of_le (by norm_num)] at hi
  change c m = _
  rw [← hi]
  calc
    _ = ∫ a in Ioc (-(1/2) : ℝ) (1/2), additiveChar a (-m) *
        charFun (μ.map ((↑) : ℤ → ℝ)) (2 * π * a) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro a _
      dsimp only
      rw [show (∑' j : ℤ, fourier j (a : UnitAddCircle) • c j) = _ from circle_char μ a,
        fourier_coe_apply, smul_eq_mul]
      congr 2
      simp; ring
    _ = _ := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with a
      by_cases ha : a ∈ Ioc (-(1/2) : ℝ) (1/2) 
      · simp only [latticeWindow, indicator_of_mem ha]
      · simp only [latticeWindow, indicator_of_notMem ha, mul_zero]

private theorem window_integrable (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    Integrable (latticeWindow μ) := by
  unfold latticeWindow
  rw [integrable_indicator_iff measurableSet_Ioc]
  have : IsProbabilityMeasure (μ.map ((↑) : ℤ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  apply Integrable.of_bound ((measurable_charFun.comp (by fun_prop)).aestronglyMeasurable) 1
  exact .of_forall (fun _ ↦ norm_charFun_le_one _)

noncomputable def lltGaussian (s a : ℝ) : ℂ := Real.exp (-(4 * π ^ 2) * (s*a)^2)

private theorem lltGaussian_integrable (s : ℝ) (hs : 0 < s) : Integrable (lltGaussian s) := by
  have H := (integrable_exp_neg_mul_sq (b := 4 * π ^ 2 * s^2) (by positivity)).ofReal (𝕜 := ℂ)
  convert H using 1
  ext x
  dsimp [lltGaussian]
  congr 2
  ring

private theorem gaussian_coefficient {s : ℝ} (hs : 0 < s) (m : ℤ) :
    (∫ a : ℝ, additiveChar a (-m) * lltGaussian s a) =
      ↑(1 / (s * (2 * Real.sqrt π)) * Real.exp (-((m : ℝ) / s)^2 / 4)) := by
  let f (x : ℝ) := Complex.exp (-(4 * (π : ℂ)^2) * x^2 - 2 * π * I * ((m : ℝ) / s) * x)
  have hf (a : ℝ) : additiveChar a (-m) * lltGaussian s a = f (s*a) := by
    simp only [additiveChar, lltGaussian, Complex.ofReal_exp, ← Complex.exp_add, f]
    congr 1
    push_cast
    field_simp [(Complex.ofReal_ne_zero.mpr hs.ne')]
    ring
  simp_rw [hf]
  have hg := llt_gaussian_integral ((m : ℝ) / s)
  simp only [Complex.ofReal_div, Complex.ofReal_intCast] at hg
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hs), Complex.real_smul]
  unfold f
  push_cast
  rw [hg]
  push_cast
  ring

/-- A single L¹ Fourier error controls the Gaussian approximation at every
integer m. The window includes the complete centered fundamental domain. -/
theorem lattice_uniform_gaussian_error (μ : Measure ℤ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) (m : ℤ) :
    |μ.real {m} - 1 / (s * (2 * Real.sqrt π)) * Real.exp (-((m : ℝ) / s)^2 / 4)| ≤
      ∫ a : ℝ, ‖latticeWindow μ a - lltGaussian s a‖ := by
  have hu (a : ℝ) : ‖additiveChar a (-m)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hint (f : ℝ → ℂ) (hf : Integrable f) :
      Integrable (fun a ↦ additiveChar a (-m) * f a) :=
    hf.bdd_mul (by unfold additiveChar; fun_prop) (.of_forall (fun a ↦ (hu a).le))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, lattice_fourier_inversion,
    ← gaussian_coefficient hs, ← integral_sub (hint _ (window_integrable μ))
      (hint _ (lltGaussian_integrable s hs))]
  convert norm_integral_le_integral_norm _ using 2
  funext a
  rw [← mul_sub, norm_mul, hu, one_mul]

end AllScalesEPSElliott
