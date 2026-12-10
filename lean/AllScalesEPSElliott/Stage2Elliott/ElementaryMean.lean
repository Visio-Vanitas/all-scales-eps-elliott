import AllScalesEPSElliott.Stage2Elliott.ElementaryMeanLog
import AllScalesEPSElliott.Stage2Elliott.ElementaryMeanEuler

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Real
noncomputable section

/-- The bounded multiplicative mean-value inequality. Logarithmic weighting
extracts exact prime powers. The harmonic sum is then bounded by its local
Euler factors, with the first-degree term kept exactly. -/
theorem elementary_halberstam_richert_upper (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ X : ℝ, 2 ≤ X → ∀ g : ℕ → ℝ, g 1 = 1 →
    (∀ n, 0 < n → g n ∈ Set.Icc 0 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a*g b) →
    (1/X)*(∑ n ∈ Icc 1 ⌊X⌋₊, g n) ≤ C*exp (-(∑ p ∈ primesTo X, (1-g p)/p)) := by
  obtain ⟨A,hA,hlog⟩ := elementary_log_moment hθ
  obtain ⟨B,hB,hEuler⟩ := elementary_harmonic_moment hM
  refine ⟨(A+1)*B,by positivity,?_⟩
  intro X hX g hg1 hg hm
  have hXp : 0 < X := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  let S := Icc 1 ⌊X⌋₊
  let Δ := ∑ p ∈ primesTo X, (1-g p)/p
  have h₁ := hlog g hg hm X (by linarith)
  change (∑ n ∈ S, g n*log n) ≤ A*X*(∑ n ∈ S, g n/n) at h₁
  have h₂ := hEuler g hg1 hg hm X hX
  change (∑ n ∈ S, g n / n) ≤ B*log X*exp (-Δ) at h₂
  have h₃ : (∑ n ∈ S, g n)*log X ≤
      (∑ n ∈ S, g n*log n) + X*(∑ n ∈ S, g n/n) := by
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have hnpos := (mem_Icc.mp hn).1
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hnpos
    have ht := log_le_sub_one_of_pos (div_pos hXp hnr)
    rw [log_div hXp.ne' hnr.ne'] at ht
    have hineq : log X ≤ log n + X/n := by linarith only [ht]
    calc
      _ ≤ g n*(log n+X/n) := mul_le_mul_of_nonneg_left hineq (hg n hnpos).1
      _ = _ := by ring
  have h₄ : (∑ n ∈ S, g n)*log X ≤ ((A+1)*X)*(B*log X*exp (-Δ)) := by
    calc
      _ ≤ A*X*(∑ n ∈ S, g n/n) + X*(∑ n ∈ S, g n/n) := by linarith only [h₃,h₁]
      _ = ((A+1)*X)*(∑ n ∈ S, g n/n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  change (1/X)*(∑ n ∈ S, g n) ≤ (A+1)*B*exp (-Δ)
  rw [one_div,← div_eq_inv_mul,div_le_iff₀ hXp]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ _ := h₄
    _ = _ := by ring

end
end AllScalesEPSElliott
