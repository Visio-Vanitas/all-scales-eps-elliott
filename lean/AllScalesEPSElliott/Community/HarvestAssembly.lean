import AllScalesEPSElliott.Community.HarvestGlue
import AllScalesEPSElliott.Stage2Elliott.Corollaries
import AllScalesEPSElliott.Assembly.AllScalesEPSMain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
One-line harvest master theorems connecting harvested proofs of the 6 pure-Mathlib community
tasks published on `https://www.goldbach.tech/problems/erdos/` directly to every Stage 2
(Elliott / Twin-Rough) and Stage 1 (All-Scales Erdős–Pomerance–Sárközy) crown theorem.
-/

namespace AllScalesEPSElliott.Community

open Filter Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

theorem harvest_binary_elliott_joint
    (hθ : CommunityModFiveThetaStmt)
    (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt)
    (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ A ≥ (1000 : ℝ), ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), ∀ X : ℝ, 3 ≤ X →
      ∀ f g : ℕ → ℂ, ElliottMultiplicative f → ElliottMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), let L := elliottScaleL A (1 / 40) f X
      1 ≤ h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → 1 ≤ l →
      (1 / X) * ‖elliottProgressionSum f g X h l b‖ ≤ C * elliottError A (1 / 40) lam f X ∧
      ((l : ℝ) ≤ L ^ (lam / 4) → (l / X) * ‖elliottProgressionSum f g X h l b‖ ≤
        C * elliottError A (1 / 40) (lam / 2) f X) :=
  uniform_quantitative_binary_elliott_joint
    (modFiveThetaInput_of_community hθ)
    (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)

theorem harvest_quantitative_inverse
    (hθ : CommunityModFiveThetaStmt)
    (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt)
    (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ A ≥ (1000 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∃ B₂ > (0 : ℝ),
      ∀ X : ℝ, 3 ≤ X → ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), let L := elliottScaleL A (1 / 40) f X
      1 ≤ h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → 1 ≤ l → (l : ℝ) ≤ L ^ ε₀ →
      ∀ η : ℝ, 0 < η → η ≤ (l / X) * ‖elliottProgressionSum f g X h l b‖ →
        elliottMStar f X ≤ B₁ * Real.log (B₂ / η) :=
  uniform_quantitative_inverse_theorem
    (modFiveThetaInput_of_community hθ)
    (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)

theorem harvest_closed_interval_elliott
    (hθ : CommunityModFiveThetaStmt)
    (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt)
    (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ A ≥ (1000 : ℝ), ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), ElliottClosedIntervalDecay A lam C :=
  dyadic_and_near_full_interval_elliott
    (modFiveThetaInput_of_community hθ)
    (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)

theorem harvest_superpolynomial_rough_binary_elliott
    (hθ : CommunityModFiveThetaStmt)
    (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt)
    (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ A ≥ (1000 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ X : ℝ, 3 ≤ X → ∀ z : ℝ, 2 ≤ z →
      ∀ f g : ℕ → ℂ, ElliottMultiplicative f → ElliottMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), let L := elliottScaleL A (1 / 40) (roughRestrict z f) X
      1 ≤ h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → 1 ≤ l → (l : ℝ) ≤ L ^ ε₀ →
        (l * (Real.log z) ^ 2 / X) * ‖roughElliottProgressionSum z f g X h l b‖ ≤
          C * (Real.log z) ^ 2 * elliottError A (1 / 40) β (roughRestrict z f) X :=
  superpolynomial_rough_binary_elliott
    (modFiveThetaInput_of_community hθ)
    (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)

theorem harvest_moving_liouville_mobius
    (hθ : CommunityModFiveThetaStmt)
    (hMRT : CommunityMRTShortExpStmt)
    (hV : CommunityColemanVKStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt)
    (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
    ∀ g : ℕ → ℂ, IsOneBoundedMultiplicative g → ∀ (h l : ℕ) (b : ℤ),
      1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (Real.log X) ^ θl →
      (l / X : ℝ) * (‖elliottProgressionSum (fun n => (liouville n : ℂ)) g X h l b‖ +
        ‖elliottProgressionSum (fun n => (μ n : ℂ)) g X h l b‖) ≤ B * (Real.log X) ^ (-c) :=
  moving_liouville_mobius_vs_arbitrary_multiplicative
    (modFiveThetaInput_of_community hθ)
    (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)
    (colemanVKPrimeSumInput_of_community hV)

theorem harvest_superpolynomial_rough_liouville_mobius
    (hθ : CommunityModFiveThetaStmt)
    (hMRT : CommunityMRTShortExpStmt)
    (hV : CommunityColemanVKStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt)
    (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ cz > (0 : ℝ), ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ X : ℝ in atTop, ∀ z : ℝ, 2 ≤ z → z ≤ Real.exp ((Real.log X) ^ cz) →
      ∀ g : ℕ → ℂ, IsOneBoundedMultiplicative g → ∀ (h l : ℕ) (b : ℤ),
        1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (Real.log X) ^ θl →
        (l * (Real.log z) ^ 2 / X) *
          (‖roughElliottProgressionSum z (fun n => (liouville n : ℂ)) g X h l b‖ +
           ‖roughElliottProgressionSum z (fun n => (μ n : ℂ)) g X h l b‖) ≤
          B * (Real.log X) ^ (-c) :=
  superpolynomial_rough_liouville_mobius_vs_arbitrary_multiplicative
    (modFiveThetaInput_of_community hθ)
    (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)
    (colemanVKPrimeSumInput_of_community hV)

theorem harvest_all_scales_eps_bigOmega
    (hθ : CommunityModFiveThetaStmt)
    (hV : CommunityColemanVKStmt)
    (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt)
    (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, let U := Real.log (Real.log X)
      |(countEqBigOmega X : ℝ) / X - 1 / (2 * Real.sqrt (π * U))| ≤ K / U ^ (5 / 8 : ℝ) :=
  all_scales_eps_bigOmega
    (modFiveThetaInput_of_community hθ)
    (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)

theorem harvest_all_scales_eps_omega
    (hθ : CommunityModFiveThetaStmt)
    (hV : CommunityColemanVKStmt)
    (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt)
    (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, let U := Real.log (Real.log X)
      |(countEqOmega X : ℝ) / X - 1 / (2 * Real.sqrt (π * U))| ≤ K / U ^ (5 / 8 : ℝ) :=
  all_scales_eps_omega
    (modFiveThetaInput_of_community hθ)
    (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)

theorem harvest_all_scales_eps_tau
    (hθ : CommunityModFiveThetaStmt)
    (hV : CommunityColemanVKStmt)
    (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt)
    (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    0 < cTau ∧ cTau < 1 ∧ ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, let U := Real.log (Real.log X)
      |(countEqTau X : ℝ) / X - cTau / (2 * Real.sqrt (π * U))| ≤ K / U ^ (5 / 8 : ℝ) :=
  all_scales_eps_tau
    (modFiveThetaInput_of_community hθ)
    (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)

end
end AllScalesEPSElliott.Community
