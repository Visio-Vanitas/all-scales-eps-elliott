import AllScalesEPSElliott.LowFrequency.SmoothedModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Set Real MeasureTheory
open scoped SchwartzMap
noncomputable section

/-- Isolate exactly the part of Fourier inversion for which the arithmetic
high-frequency correlation is required. The bound is uniform in m. -/
theorem point_mass_unsmoothing (M : Measure ℤ) [IsFiniteMeasure M]
    (η : 𝓢(ℝ, ℂ)) (heven : Function.Even (η : ℝ → ℂ))
    (hone : ∀ y : ℝ, |y| ≤ 1 → η y = 1) (hoff : ∀ y : ℝ, 2 < |y| → η y = 0)
    {R ε : ℝ} (hR : 4 < R) (hε : 0 ≤ ε)
    (hhigh : ∀ a : ℝ, 1/R ≤ |a| → |a| ≤ 1/2 →
      ‖charFun (M.map ((↑) : ℤ → ℝ)) (2*π*a)‖ ≤ ε) (m : ℤ) :
    ‖(M.real {m}:ℂ) - smoothedPointMass M η R m‖ ≤ (1+SchwartzMap.seminorm ℝ 0 0 η)*ε := by
  let s := Ioc (-(1/2):ℝ) (1/2)
  let C (a : ℝ) := charFun (M.map ((↑) : ℤ → ℝ)) (2*π*a)
  let F (a : ℝ) := additiveChar a (-m)*C a
  have hpos : 0 < R := by linarith
  have hζ (a : ℝ) : ‖additiveChar a (-m)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hmem : (M.real {m}:ℂ) = ∫ a in s, F a := by
    rw [lattice_fourier_inversion, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with a
    by_cases hs : a ∈ s
    · simp only [latticeWindow, C, F, indicator_of_mem (show a ∈ Ioc (-(1/2):ℝ) (1/2) from hs)]
    · simp only [latticeWindow, indicator_of_notMem (show a ∉ Ioc (-(1/2):ℝ) (1/2) from hs), mul_zero]
  have hc : Continuous C := continuous_charFun.comp (by fun_prop)
  have hf : Continuous F := by dsimp [F,additiveChar]; fun_prop
  have hl : smoothedPointMass M η R m = ∫ a in s, η (R*a)*F a := by
    rw [smoothedPointMass_fourier M η heven hpos]
    simp only [F, C, ← mul_assoc]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro a ha
    have hab : 1/2 ≤ |a| := by
      change ¬(-(1/2:ℝ) < a ∧ a ≤ 1/2) at ha
      rcases le_or_gt a (-(1/2):ℝ) with h|h
      · linarith only [neg_le_abs a,h]
      · have := lt_of_not_ge (fun h' => ha ⟨h,h'⟩)
        linarith only [this,le_abs_self a]
    rw [hoff _ (by rw [abs_mul, abs_of_pos hpos]; nlinarith only [mul_le_mul_of_nonneg_left hab hpos.le,hR])]
    simp
  have hi₁ : IntegrableOn F s volume := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc₂ : Continuous (fun a : ℝ => η (R*a)*F a) := by fun_prop
  have hi₂ : IntegrableOn (fun a : ℝ => η (R*a)*F a) s volume :=
    hc₂.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hmem, hl, ← integral_sub hi₁ hi₂]
  have bound (a : ℝ) (ha : a ∈ s) :
      ‖F a - η (R*a)*F a‖ ≤ (1+SchwartzMap.seminorm ℝ 0 0 η)*ε := by
    rw [← one_sub_mul, Complex.norm_mul]
    by_cases ht : |a| < 1/R
    · rw [hone _ (by
        rw [abs_mul, abs_of_pos hpos, mul_comm]
        exact ((lt_div_iff₀ hpos).mp ht).le)]
      simp
      positivity
    · have hη : ‖η (R*a)‖ ≤ SchwartzMap.seminorm ℝ 0 0 η :=
        by simpa using SchwartzMap.norm_pow_mul_le_seminorm ℝ η 0 (R*a)
      have hF : ‖F a‖ ≤ ε := by
        change ‖additiveChar a (-m)*C a‖ ≤ ε
        rw [Complex.norm_mul,hζ,one_mul]
        exact hhigh a (le_of_not_gt ht) (abs_le.mpr ⟨ha.1.le,ha.2⟩)
      have hleft := (norm_sub_le (1:ℂ) (η (R*a))).trans (add_le_add_right hη _)
      exact mul_le_mul (by simpa using hleft) hF (norm_nonneg _) (by positivity)
  have h := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=s)
    (by dsimp [s]; simp) bound
  simpa only [s, Measure.real, Real.volume_Ioc, show (1/2:ℝ) - -(1/2) = 1 by norm_num,
    ENNReal.ofReal_one, ENNReal.toReal_one, mul_one] using h

end
end AllScalesEPSElliott
