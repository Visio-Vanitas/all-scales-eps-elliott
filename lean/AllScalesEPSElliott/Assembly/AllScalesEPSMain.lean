import AllScalesEPSElliott.Stage2Elliott.StageOneHighFrequency

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Filter Real
noncomputable section

theorem all_scales_llt_bigOmega_and_omega (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hV : ColemanVKPrimeSumInput) (hP : ClassicalPNTPrimeSumInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput)
    (hF : FundamentalSieveLemmaInput) (hR : SmoothNumberTailInput) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (mode : PrimeCountMode) (m : ℤ), let U := log (log X)
      |(countDiff (modeCount mode) X m:ℝ)/X - latticeGaussianMass U m| ≤ K/U^(5/8:ℝ) := by
  obtain ⟨c,hc,B,hB,H⟩ := stage1_high_frequency_from_stage2 hθ hM hV hP hMRT h007
  exact prefix_llt_of_high_frequency hF hR hM ⟨c,hc,B,hB,H.mono (fun _ h => h.1)⟩

theorem all_scales_eps_bigOmega (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hV : ColemanVKPrimeSumInput) (hP : ClassicalPNTPrimeSumInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput)
    (hF : FundamentalSieveLemmaInput) (hR : SmoothNumberTailInput) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, let U := log (log X)
      |(countEqBigOmega X:ℝ)/X - 1/(2*sqrt (π*U))| ≤ K/U^(5/8:ℝ) := by
  obtain ⟨K,hK,H⟩ := all_scales_llt_bigOmega_and_omega hθ hM hV hP hMRT h007 hF hR
  refine ⟨K,hK,H.mono fun X hX => ?_⟩
  simpa [latticeGaussianMass,countEqBigOmega,countDiffBigOmega,
    show modeCount .total = bigOmega from rfl] using hX .total 0

theorem all_scales_eps_omega (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hV : ColemanVKPrimeSumInput) (hP : ClassicalPNTPrimeSumInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput)
    (hF : FundamentalSieveLemmaInput) (hR : SmoothNumberTailInput) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, let U := log (log X)
      |(countEqOmega X:ℝ)/X - 1/(2*sqrt (π*U))| ≤ K/U^(5/8:ℝ) := by
  obtain ⟨K,hK,H⟩ := all_scales_llt_bigOmega_and_omega hθ hM hV hP hMRT h007 hF hR
  refine ⟨K,hK,H.mono fun X hX => ?_⟩
  simpa [latticeGaussianMass,countEqOmega,countDiffOmega,
    show modeCount .distinct = omega from rfl] using hX .distinct 0

theorem all_scales_eps_tau (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hV : ColemanVKPrimeSumInput) (hP : ClassicalPNTPrimeSumInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput)
    (hF : FundamentalSieveLemmaInput) (hR : SmoothNumberTailInput) :
    0 < cTau ∧ cTau < 1 ∧ ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, let U := log (log X)
      |(countEqTau X:ℝ)/X - cTau/(2*sqrt (π*U))| ≤ K/U^(5/8:ℝ) := by
  obtain ⟨c,hc,B,hB,H⟩ := stage1_high_frequency_from_stage2 hθ hM hV hP hMRT h007
  exact ⟨cTau_pos, cTau_lt_one,
    tau_prefix_of_progression_estimate hθ hF hR hM ⟨c,hc,B,hB,H.mono (fun _ h => h.2)⟩⟩

end
end AllScalesEPSElliott
