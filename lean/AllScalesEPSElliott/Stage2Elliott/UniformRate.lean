import AllScalesEPSElliott.Stage2Elliott.ProgressionBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real
noncomputable section

/-- The common unnormalized power estimate at the smaller of the two Elliott scales. -/
def ElliottUnnormalizedRate (A lam C : ℝ) : Prop :=
  ∀ (X : ℝ), 3 ≤ X → ∀ f g : ℕ → ℂ,
    IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
    ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ (elliottScaleL A (1/40) f X)^(1/100 : ℝ) →
    1 ≤ l → (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ C*(elliottScaleL A (1/40) f X)^(-lam)

end
end AllScalesEPSElliott
