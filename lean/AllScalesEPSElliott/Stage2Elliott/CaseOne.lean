import AllScalesEPSElliott.Stage2Elliott.ElementaryMean
import AllScalesEPSElliott.Stage2Elliott.CaseOneProgression

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real Finset
noncomputable section

/-- Case 1, uniformly in every shift, modulus, and integer residue. -/
theorem case1_large_defect_unnormalized (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ (X L lam : ℝ), 2 ≤ X → 0 < L →
    ∀ (f₁ f₂ : ℕ → ℂ), IsOneBoundedMultiplicative f₁ → IsOneBoundedMultiplicative f₂ →
    lam * log L ≤ max (amplitudeDefect f₁ X) (amplitudeDefect f₂ X) →
    ∀ (h l : ℕ) (b : ℤ), (1/X) * ‖elliottProgressionSum f₁ f₂ X h l b‖ ≤
      C*L^(-lam) + h/X := by
  obtain ⟨C,hC,hMean⟩ := elementary_halberstam_richert_upper hθ hM
  refine ⟨C,hC,?_⟩
  intro X L lam hX hL f₁ f₂ h₁ h₂ hdef h l b
  have hx : 0 < X := by linarith
  have hsingle (f : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f)
      (hδ : lam * log L ≤ amplitudeDefect f X) :
      (1/X)*(∑ n ∈ Icc 1 ⌊X⌋₊, ‖f n‖) ≤ C*L^(-lam) := by
    have he := hMean X hX (fun n => ‖f n‖) (by simp [hf.1])
      (fun n hn => ⟨norm_nonneg _,hf.2.1 _ hn⟩)
      (fun a b ha hb hc => by rw [hf.2.2 _ _ ha hb hc,norm_mul])
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [rpow_def_of_pos hL,exp_le_exp]
    change -amplitudeDefect f X ≤ _
    linarith only [hδ]
  have hbnd := elliottProgressionSum_norm_bounds h₁ h₂ X h l b
  rcases le_max_iff.mp hdef with hd | hd
  · have hu := (mul_le_mul_of_nonneg_left hbnd.1 (by positivity : 0 ≤ 1/X)).trans (hsingle _ h₁ hd)
    exact hu.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hx.le))
  · have hu := mul_le_mul_of_nonneg_left hbnd.2 (by positivity : 0 ≤ 1/X)
    rw [mul_add] at hu
    exact hu.trans (add_le_add (hsingle _ h₂ hd) (by rw [one_div,inv_mul_eq_div]))

/-- Normalization with a moving modulus. Taking ε=lam/4, β=lam/2 gives
the exponents in the quantitative theorem. -/
theorem case1_large_defect_normalized (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ (X L lam ε β : ℝ), 2 ≤ X → 1 ≤ L → L ≤ X →
    lam + 1/100 ≤ 1 → ε + β ≤ lam →
    ∀ (f₁ f₂ : ℕ → ℂ), IsOneBoundedMultiplicative f₁ → IsOneBoundedMultiplicative f₂ →
    lam * log L ≤ max (amplitudeDefect f₁ X) (amplitudeDefect f₂ X) →
    ∀ (h l : ℕ) (b : ℤ), (h:ℝ) ≤ L^(1/100:ℝ) → (l:ℝ) ≤ L^ε →
    (l/X)*‖elliottProgressionSum f₁ f₂ X h l b‖ ≤ C*L^(-β) := by
  obtain ⟨C,hC,he⟩ := case1_large_defect_unnormalized hθ hM
  refine ⟨C+1,by positivity,?_⟩
  intro X L lam ε β hX hL hLX hlam hβε f₁ f₂ h₁ h₂ hd h l b hh hl
  have hx : 0 < X := by linarith
  have hLp : 0 < L := by linarith
  have hshift : (h:ℝ)/X ≤ L^(-lam) := by
    rw [rpow_neg hLp.le,← one_div,div_le_div_iff₀ hx (rpow_pos_of_pos hLp _),one_mul]
    calc
      _ ≤ L^(1/100:ℝ)*L^lam := mul_le_mul_of_nonneg_right hh (rpow_nonneg hLp.le _)
      _ = L^(lam+1/100) := by rw [rpow_add hLp,mul_comm]
      _ ≤ L^((1:ℝ)) := rpow_le_rpow_of_exponent_le hL hlam
      _ ≤ X := by simpa using hLX
  have hu := he X L lam hX hLp f₁ f₂ h₁ h₂ hd h l b
  calc
    _ = (l:ℝ)*((1/X)*‖elliottProgressionSum f₁ f₂ X h l b‖) := by ring
    _ ≤ L^ε*((C+1)*L^(-lam)) := by
      apply mul_le_mul hl _ (by positivity) (rpow_nonneg hLp.le _)
      linarith only [hu,hshift]
    _ = (C+1)*L^(ε-lam) := by rw [sub_eq_add_neg,rpow_add hLp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)

end
end AllScalesEPSElliott
