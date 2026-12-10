import AllScalesEPSElliott.Stage2Elliott.SmallDefectRate
import AllScalesEPSElliott.Stage2Elliott.FixedRate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real Finset
noncomputable section

/-- The same global constants support both normalizations and all fixed shifts. -/
theorem stage2_unnormalized_rate (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ lam > (0:ℝ), ∃ C > (0:ℝ), lam ≤ 1/100 ∧ ElliottUnnormalizedRate A lam C := by
  obtain ⟨A,hA,lam,hlam,K,hK,hsmall,H⟩ := small_defect_elliott_estimate hθ hM hMRT h007
  obtain ⟨C,hC,h⟩ := rate_of_small_defect_estimate hθ hM hA hlam hsmall hK H
  exact ⟨A,hA,lam,hlam,C,hC,hsmall,h⟩

/-- Includes the multiplicative function vanishing on every positive integer.
Its value at zero never enters a correlation or a prime distance. -/
def ElliottMultiplicative (f : ℕ → ℂ) : Prop :=
  IsOneBoundedMultiplicative f ∨ ∀ n, 0 < n → f n = 0

theorem elliottMultiplicative_of_coprime_mul {f : ℕ → ℂ} (hb : ∀ n, 0 < n → ‖f n‖ ≤ 1)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a*f b) :
    ElliottMultiplicative f := by
  by_cases h : f 1 = 0
  · right
    intro n hn
    simpa [h] using hm 1 n (by decide) hn (Nat.coprime_one_left _)
  · left
    have hi := hm 1 1 (by decide) (by decide) (by decide)
    simp only [mul_one] at hi
    have hmul : f 1 * (f 1-1) = 0 := by linear_combination -hi
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h),hb,hm⟩

private theorem prefix_zero_or_normalized {X : ℝ} {h l : ℕ} {b : ℤ} {f g : ℕ → ℂ}
    (hf : ElliottMultiplicative f) (hg : ElliottMultiplicative g) :
    elliottProgressionSum f g X h l b = 0 ∨ IsOneBoundedMultiplicative f ∧ IsOneBoundedMultiplicative g := by
  rcases hf with hf | hf
  · rcases hg with hg | hg
    · exact Or.inr ⟨hf,hg⟩
    · left
      apply sum_eq_zero
      intro n hn
      simp [hg _ (Nat.add_pos_left (mem_Icc.mp hn).1 h)]
  · left
    apply sum_eq_zero
    intro n hn
    simp [hf n (mem_Icc.mp hn).1]

def elliottError (A κ γ : ℝ) (f : ℕ → ℂ) (X : ℝ) :=
  exp (-κ * γ * elliottMStar f X) + (log X)^(-γ/A)

/-- A common witness for the all-moduli and normalized progression theorems. -/
theorem uniform_quantitative_binary_elliott_joint (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ lam > (0:ℝ), ∃ C > (0:ℝ), ∀ X : ℝ, 3 ≤ X →
      ∀ f g : ℕ → ℂ, ElliottMultiplicative f → ElliottMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), let L := elliottScaleL A (1/40) f X
      1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) → 1 ≤ l →
      (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ C * elliottError A (1/40) lam f X ∧
      ((l:ℝ) ≤ L^(lam/4) → (l/X)*‖elliottProgressionSum f g X h l b‖ ≤
        C * elliottError A (1/40) (lam/2) f X) := by
  obtain ⟨A,hA,lam,hlam,C,hC,_,rate⟩ := stage2_unnormalized_rate hθ hM hMRT h007
  refine ⟨A,hA,lam,hlam,C,hC,?_⟩
  intro X hX f g hf hg h l b L hh hh' hl
  rcases prefix_zero_or_normalized (X:=X) (h:=h) (l:=l) (b:=b) hf hg with hz | ⟨hf,hg⟩
  · have hn : 0 ≤ log X := log_nonneg (by linarith)
    simp only [hz,norm_zero,mul_zero,elliottError]
    exact ⟨by positivity,fun _ => by positivity⟩
  · exact ⟨(rate X hX f g hf hg h l b hh hh' hl).trans
      (mul_le_mul_of_nonneg_left (elliott_scale_rhs (by linarith) hlam.le f) hC.le),
      fun hcap => normalized_of_uniform_rate (by linarith only [hA]) hlam hC.le rate hX f g hf hg h l b hh hl hh' hcap⟩

theorem uniform_quantitative_binary_elliott_unnormalized (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ lam > (0:ℝ), ∃ C > (0:ℝ), ∀ X : ℝ, 3 ≤ X →
      ∀ f g : ℕ → ℂ, ElliottMultiplicative f → ElliottMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h:ℝ) ≤ (elliottScaleL A (1/40) f X)^(1/100:ℝ) → 1 ≤ l →
        (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ C*elliottError A (1/40) lam f X := by
  obtain ⟨A,hA,lam,hlam,C,hC,H⟩ := uniform_quantitative_binary_elliott_joint hθ hM hMRT h007
  exact ⟨A,hA,lam,hlam,C,hC,fun X hx f g hf hg h l b hh hh' hl => (H X hx f g hf hg h l b hh hh' hl).1⟩

theorem uniform_quantitative_binary_elliott_normalized (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ ε₀ > (0:ℝ), ∃ β > (0:ℝ), ∃ C > (0:ℝ), ∀ X : ℝ, 3 ≤ X →
      ∀ f g : ℕ → ℂ, ElliottMultiplicative f → ElliottMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), let L := elliottScaleL A (1/40) f X
      1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) → 1 ≤ l → (l:ℝ) ≤ L^ε₀ →
        (l/X)*‖elliottProgressionSum f g X h l b‖ ≤ C*elliottError A (1/40) β f X := by
  obtain ⟨A,hA,lam,hlam,C,hC,H⟩ := uniform_quantitative_binary_elliott_joint hθ hM hMRT h007
  exact ⟨A,hA,lam/4,by positivity,lam/2,by positivity,C,hC,
    fun X hx f g hf hg h l b hh hh' hl => (H X hx f g hf hg h l b hh hh' hl).2⟩

theorem fixed_h_l_quantitative_binary_elliott (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ β > (0:ℝ), ∀ h l : ℕ, 1 ≤ h → 1 ≤ l →
      ∃ C > (0:ℝ), ∀ X : ℝ, 3 ≤ X → ∀ f g : ℕ → ℂ,
      ElliottMultiplicative f → ElliottMultiplicative g → ∀ b : ℤ,
        (l/X)*‖elliottProgressionSum f g X h l b‖ ≤ C*elliottError A (1/40) β f X := by
  obtain ⟨A,hA,lam,hlam,C,hC,hsm,rate⟩ := stage2_unnormalized_rate hθ hM hMRT h007
  refine ⟨A,hA,lam/2,by positivity,?_⟩
  intro h l hh hl
  obtain ⟨K,hK,H⟩ := fixed_h_l_of_rate hA hlam hsm hC rate h l hh hl
  refine ⟨K,hK,?_⟩
  intro X hx f g hf hg b
  rcases prefix_zero_or_normalized (X:=X) (h:=h) (l:=l) (b:=b) hf hg with hz | ⟨hf,hg⟩
  · have hn : 0 ≤ log X := log_nonneg (by linarith)
    simp only [hz,norm_zero,mul_zero,elliottError]
    positivity
  · exact H X hx f g hf hg b

end
end AllScalesEPSElliott
