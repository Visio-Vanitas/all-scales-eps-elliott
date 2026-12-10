import AllScalesEPSElliott.LiteratureInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

noncomputable section

/-- The phase of a complex number, extended by zero at the origin. -/
def sgn0 (z : ℂ) : ℂ := if z = 0 then 0 else z / (‖z‖ : ℂ)

@[simp] theorem sgn0_zero : sgn0 0 = 0 := by simp [sgn0]

theorem sgn0_mul (z w : ℂ) : sgn0 (z*w) = sgn0 z * sgn0 w := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  simp [sgn0,hz,hw,div_mul_div_comm]

theorem norm_sgn0_le_one (z : ℂ) : ‖sgn0 z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  simp [sgn0,hz]

theorem star_sgn0_mul_self (z : ℂ) : star (sgn0 z) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have hpos : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  simp only [sgn0,hz,↓reduceIte,Complex.star_def,map_div₀,Complex.conj_ofReal]
  rw [div_mul_eq_mul_div,mul_comm _ z,Complex.mul_conj]
  apply (div_eq_iff hpos).mpr
  norm_cast
  rw [← Complex.sq_norm,pow_two]

/-- Ordinary multiplicativity on positive coprime arguments and the unit disk bound. -/
def IsOneBoundedMultiplicative (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧
    ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b

def amplitudeDefect (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ primesTo X, (1 - ‖f p‖) / p

end
end AllScalesEPSElliott
