import AllScalesEPSElliott.Stage2Elliott.MainTheorem
import AllScalesEPSElliott.Stage2Elliott.InverseRate
import AllScalesEPSElliott.Stage2Elliott.ClosedIntervals
import AllScalesEPSElliott.Stage2Elliott.MixedLiouvilleMobius
import AllScalesEPSElliott.Stage2Elliott.StageOneHighFrequency
import AllScalesEPSElliott.Stage2Elliott.RoughNumberElliott

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem uniform_quantitative_inverse_theorem (hθ : ModFiveThetaInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ ε₀ > (0:ℝ), ∃ B₁ > (0:ℝ), ∃ B₂ > (0:ℝ),
      ∀ X : ℝ, 3 ≤ X → ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), let L := elliottScaleL A (1/40) f X
      1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) → 1 ≤ l → (l:ℝ) ≤ L^ε₀ →
      ∀ η : ℝ, 0 < η → η ≤ (l/X)*‖elliottProgressionSum f g X h l b‖ →
        elliottMStar f X ≤ B₁ * log (B₂/η) := by
  obtain ⟨A,hA,lam,hlam,C,hC,hsm,H⟩ := stage2_unnormalized_rate hθ hMRT h007
  exact ⟨A,hA,lam/4,by positivity,inverse_elliott_of_rate proved_mertens_input hA hlam hsm hC H⟩

theorem moving_liouville_mobius_vs_arbitrary_multiplicative (hθ : ModFiveThetaInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput)
    (hV : ColemanVKPrimeSumInput) :
    ∃ θh > (0:ℝ), ∃ θl > (0:ℝ), ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ X : ℝ in atTop,
    ∀ g : ℕ → ℂ, IsOneBoundedMultiplicative g → ∀ (h l : ℕ) (b : ℤ),
      1 ≤ h → (h:ℝ) ≤ (log X)^θh → 1 ≤ l → (l:ℝ) ≤ (log X)^θl →
      (l/X : ℝ)*(‖elliottProgressionSum (fun n => (liouville n:ℂ)) g X h l b‖ +
        ‖elliottProgressionSum (fun n => (μ n:ℂ)) g X h l b‖) ≤ B*(log X)^(-c) := by
  obtain ⟨A,hA,lam,hlam,C,hC,_,H⟩ := stage2_unnormalized_rate hθ hMRT h007
  exact moving_liouville_mobius_of_rate proved_mertens_input hV
    (classical_pnt_prime_sum_of_mod_five hθ) (by linarith only [hA]) hlam hC H

theorem dyadic_and_near_full_interval_elliott (hθ : ModFiveThetaInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ lam > (0:ℝ), ∃ C > (0:ℝ), ElliottClosedIntervalDecay A lam C := by
  obtain ⟨A,hA,lam,hlam,C,hC,hsm,H⟩ := stage2_unnormalized_rate hθ hMRT h007
  exact ⟨A,hA,lam,hlam,C,hC,closed_interval_decay_of_rate hA hlam hsm hC.le H⟩

end
end AllScalesEPSElliott
