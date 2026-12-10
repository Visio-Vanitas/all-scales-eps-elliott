import AllScalesEPSElliott.Community.HarvestGlue
import AllScalesEPSElliott.Stage2Elliott.Corollaries
import AllScalesEPSElliott.Stage2Elliott.SymmetricElliott
import AllScalesEPSElliott.Assembly.AllScalesEPSMain
import AllScalesEPSElliott.Applications.SignPatternsAndModQ
import AllScalesEPSElliott.Applications.MobiusSignPatterns
import AllScalesEPSElliott.Applications.PiltzDivisorEPS
import AllScalesEPSElliott.Applications.ShiftedPiltzDivisorEPS
import AllScalesEPSElliott.Applications.ShiftedOmegaLLT
import AllScalesEPSElliott.Applications.ShiftedBigOmegaLLT
import AllScalesEPSElliott.Applications.Joint2DPrefixLLT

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

theorem harvest_binary_elliott_symmetric
    (hθ : CommunityModFiveThetaStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ A ≥ (1000 : ℝ), ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), ∀ X : ℝ, 3 ≤ X →
      ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → 1 ≤ l →
        ((h : ℝ) ≤ (elliottScaleL A (1 / 40) f X) ^ (1 / 100 : ℝ) →
          (l : ℝ) ≤ (elliottScaleL A (1 / 40) f X) ^ (lam / 4) →
          (l / X) * ‖elliottProgressionSum f g X h l b‖ ≤ C * elliottError A (1 / 40) (lam / 2) f X) ∧
        ((h : ℝ) ≤ (elliottScaleL A (1 / 40) g X) ^ (1 / 100 : ℝ) →
          (l : ℝ) ≤ (elliottScaleL A (1 / 40) g X) ^ (lam / 4) →
          (l / X) * ‖elliottProgressionSum f g X h l b‖ ≤ C * elliottError A (1 / 40) (lam / 2) g X) :=
  uniform_quantitative_binary_elliott_symmetric
    (modFiveThetaInput_of_community hθ) (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)

theorem harvest_closed_interval_elliott_symmetric
    (hθ : CommunityModFiveThetaStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ A ≥ (1000 : ℝ), ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ),
      ElliottClosedIntervalDecay A lam C ∧ ElliottClosedIntervalDecayRight A lam C :=
  dyadic_and_near_full_interval_elliott_symmetric
    (modFiveThetaInput_of_community hθ) (mrtShortExponentialInput_of_community hMRT)
    (oai007Input_of_community hTrace hCut hSite)

theorem harvest_joint_mod_q_equidistribution
    (hθ : CommunityModFiveThetaStmt) (hV : CommunityColemanVKStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt)
    (q₁ q₂ : ℕ) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (w₀ : ℝ) (c₁ c₂ : ℤ)
    (hc₁ : c₁.natAbs.Coprime q₁) (hc₂ : c₂.natAbs.Coprime q₂) :
    ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ X : ℝ in atTop, ∀ (F₁ F₂ : ℕ → ℤ), IsAdditiveInt F₁ → IsAdditiveInt F₂ →
      (∀ p : ℕ, p.Prime → w₀ < (p : ℝ) → F₁ p ≡ c₁ [ZMOD (q₁ : ℤ)]) →
      (∀ p : ℕ, p.Prime → w₀ < (p : ℝ) → F₂ p ≡ c₂ [ZMOD (q₂ : ℤ)]) →
      ∀ (a₁ a₂ : ℤ) (h l : ℕ) (b : ℤ),
        1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (Real.log X) ^ θl →
        |(l / X) * (jointModPrefixCount F₁ F₂ q₁ q₂ a₁ a₂ X h l b : ℝ) - 1 / ((q₁ : ℝ) * q₂)| ≤
          B * (Real.log X) ^ (-c) ∧
        ∀ H : ℝ, X * (Real.log X) ^ (-c₀) ≤ H → H ≤ X →
          |(l / H) * (jointModClosedCount F₁ F₂ q₁ q₂ a₁ a₂ X H h l b : ℝ) - 1 / ((q₁ : ℝ) * q₂)| ≤
            B * (Real.log X) ^ (-c) :=
  all_scales_joint_mod_q_equidistribution
    (modFiveThetaInput_of_community hθ) (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT) (oai007Input_of_community hTrace hCut hSite)
    q₁ q₂ hq₁ hq₂ w₀ c₁ c₂ hc₁ hc₂

theorem harvest_prime_count_mod_q
    (hθ : CommunityModFiveThetaStmt) (hV : CommunityColemanVKStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) (q₁ q₂ : ℕ) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) :
    ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ X : ℝ in atTop, ∀ (m₁ m₂ : PrimeCountMode) (a₁ a₂ : ℤ) (h l : ℕ) (b : ℤ),
        1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (Real.log X) ^ θl →
        |(l / X) * (jointModPrefixCount (fun n => (modeCount m₁ n : ℤ))
            (fun n => (modeCount m₂ n : ℤ)) q₁ q₂ a₁ a₂ X h l b : ℝ) - 1 / ((q₁ : ℝ) * q₂)| ≤
          B * (Real.log X) ^ (-c) ∧
        ∀ H : ℝ, X * (Real.log X) ^ (-c₀) ≤ H → H ≤ X →
          |(l / H) * (jointModClosedCount (fun n => (modeCount m₁ n : ℤ))
              (fun n => (modeCount m₂ n : ℤ)) q₁ q₂ a₁ a₂ X H h l b : ℝ) - 1 / ((q₁ : ℝ) * q₂)| ≤
            B * (Real.log X) ^ (-c) :=
  all_scales_prime_count_mod_q
    (modFiveThetaInput_of_community hθ) (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT) (oai007Input_of_community hTrace hCut hSite) q₁ q₂ hq₁ hq₂

theorem harvest_liouville_sign_patterns
    (hθ : CommunityModFiveThetaStmt) (hV : CommunityColemanVKStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ X : ℝ in atTop, ∀ (ε₁ ε₂ : ℤ), (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (Real.log X) ^ θl →
        |(l / X) * (liouvillePatternPrefixCount ε₁ ε₂ X h l b : ℝ) - 1 / 4| ≤ B * (Real.log X) ^ (-c) ∧
        ∀ H : ℝ, X * (Real.log X) ^ (-c₀) ≤ H → H ≤ X →
          |(l / H) * (liouvillePatternClosedCount ε₁ ε₂ X H h l b : ℝ) - 1 / 4| ≤ B * (Real.log X) ^ (-c) :=
  all_scales_liouville_sign_patterns
    (modFiveThetaInput_of_community hθ) (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT) (oai007Input_of_community hTrace hCut hSite)

theorem harvest_mobius_sign_patterns
    (hθ : CommunityModFiveThetaStmt) (hV : CommunityColemanVKStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    (∀ {h : ℕ}, 1 ≤ h → (1 : ℝ) / 100 ≤ sqfPairDensity h 1 0) ∧
    ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ X : ℝ in atTop, ∀ (ε₁ ε₂ : ℤ), (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (Real.log X) ^ θl →
        |(l / X) * (mobiusPatternPrefixCount ε₁ ε₂ X h l b : ℝ) - sqfPairDensity h l b / 4| ≤
          B * (Real.log X) ^ (-c) ∧
        ∀ H : ℝ, X * (Real.log X) ^ (-c₀) ≤ H → H ≤ X →
          |(l / H) * (mobiusPatternClosedCount ε₁ ε₂ X H h l b : ℝ) - sqfPairDensity h l b / 4| ≤
            B * (Real.log X) ^ (-c) :=
  all_scales_mobius_sign_patterns
    (modFiveThetaInput_of_community hθ) (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT) (oai007Input_of_community hTrace hCut hSite)

theorem harvest_all_scales_eps_piltz_divisor
    (hθ : CommunityModFiveThetaStmt) (hV : CommunityColemanVKStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) (k : ℕ) (hk : 2 ≤ k) :
    0 < cPiltz k ∧ cPiltz k < 1 ∧ ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, let U := Real.log (Real.log X)
      |(countEqPiltz k X : ℝ) / X - cPiltz k / (2 * Real.sqrt (π * U))| ≤ K / U ^ (5 / 8 : ℝ) :=
  all_scales_eps_piltz_divisor
    (modFiveThetaInput_of_community hθ) (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT) (oai007Input_of_community hTrace hCut hSite) k hk

theorem harvest_all_scales_shifted_ap_piltz_divisor
    (hθ : CommunityModFiveThetaStmt) (hV : CommunityColemanVKStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) (k h l : ℕ) (hk : 2 ≤ k) (hh : 1 ≤ h)
    (hl : 1 ≤ l) (b : ℤ) :
    0 < cPiltzShiftAP k h l b ∧ cPiltzShiftAP k h l b < 1 ∧ ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      let U := Real.log (Real.log X)
      |(l / X) * (countEqPiltzAPShift k h l b X : ℝ) -
        cPiltzShiftAP k h l b / (2 * Real.sqrt (π * U))| ≤ K / U ^ (5 / 8 : ℝ) :=
  all_scales_shifted_ap_piltz_divisor
    (modFiveThetaInput_of_community hθ) (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT) (oai007Input_of_community hTrace hCut hSite) k h l hk hh hl b

theorem harvest_moving_shift_omega_llt
    (hθ : CommunityModFiveThetaStmt) (hV : CommunityColemanVKStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) (l : ℕ) (hl : 1 ≤ l) (b : ℤ) :
    ∃ ch > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, let U := Real.log (Real.log X)
      ∀ (h : ℕ), 1 ≤ h → (h : ℝ) ≤ Real.exp (ch * Real.sqrt U) → ∀ m : ℤ,
        |(l / X) * (countDiffOmegaAPShift X h l b m : ℝ) - gaussianDensity U m| ≤ K / U ^ (5 / 8 : ℝ) :=
  all_scales_moving_shift_omega_llt
    (modFiveThetaInput_of_community hθ) (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT) (oai007Input_of_community hTrace hCut hSite) l hl b

theorem harvest_shifted_ap_bigOmega_llt
    (hθ : CommunityModFiveThetaStmt) (hV : CommunityColemanVKStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) (h l : ℕ) (hh : 1 ≤ h) (hl : 1 ≤ l) (b : ℤ) :
    ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, let U := Real.log (Real.log X)
      ∀ m : ℤ, |(l / X) * (countDiffBigOmegaAPShift X h l b m : ℝ) - gaussianDensity U m| ≤
        K / U ^ (5 / 8 : ℝ) :=
  all_scales_shifted_ap_bigOmega_llt
    (modFiveThetaInput_of_community hθ) (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT) (oai007Input_of_community hTrace hCut hSite) h l hh hl b

theorem harvest_2d_joint_llt
    (hθ : CommunityModFiveThetaStmt) (hV : CommunityColemanVKStmt) (hMRT : CommunityMRTShortExpStmt)
    (hTrace : CommunityOAI007WordwiseTraceStmt) (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) (m₁ m₂ : PrimeCountMode) :
    ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, let U := Real.log (Real.log X)
      ∀ k₁ k₂ : ℤ, |(countJointPrimeCount m₁ m₂ X k₁ k₂ : ℝ) / X - gaussian2D U k₁ k₂| ≤
        K / U ^ (9 / 8 : ℝ) :=
  all_scales_2d_joint_llt
    (modFiveThetaInput_of_community hθ) (colemanVKPrimeSumInput_of_community hV)
    (mrtShortExponentialInput_of_community hMRT) (oai007Input_of_community hTrace hCut hSite) m₁ m₂

end
end AllScalesEPSElliott.Community
