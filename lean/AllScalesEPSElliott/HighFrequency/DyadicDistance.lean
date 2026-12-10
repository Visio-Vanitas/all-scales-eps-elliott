import AllScalesEPSElliott.HighFrequency.ThreeRegimePhaseDistance
import AllScalesEPSElliott.Assembly.DyadicToPrefix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Filter Finset Real
noncomputable section

private theorem distance_change_cutoff {a b : ℝ} (hab : a ≤ b) (f g : ℕ → ℂ)
    (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p, ‖g p‖ ≤ 1) :
    squaredDistance f g b - squaredDistance f g a ≤ 2*(primeMass (primesTo b)-primeMass (primesTo a)) := by
  have hs : primesTo a ⊆ primesTo b := fun p hp => mem_primesTo.mpr
    ⟨(mem_primesTo.mp hp).1, (mem_primesTo.mp hp).2.trans hab⟩
  have h₁ := sum_sdiff hs (f:=fun p : ℕ => (1-(f p * star (g p)).re)/(p:ℝ))
  have h₂ := sum_sdiff hs (f:=fun p : ℕ => (p:ℝ)⁻¹)
  change _ + squaredDistance f g a = squaredDistance f g b at h₁
  change _ + primeMass (primesTo a) = primeMass (primesTo b) at h₂
  rw [← h₁, ← h₂, add_sub_cancel_right, add_sub_cancel_right, mul_sum]
  apply sum_le_sum
  intro p hp
  have hp' := (mem_primesTo.mp (mem_sdiff.mp hp).1).1
  have hh := (norm_mul_le (f p) (star (g p))).trans (mul_le_mul (hf p hp') (by simpa using hg p)
    (norm_nonneg _) zero_le_one)
  have hneg := (Complex.abs_re_le_norm (f p * star (g p))).trans hh
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hneg).1]) (Nat.cast_nonneg _)

/-- Removing all primes between sqrt X/2 and X/2 costs a bounded amount of
squared distance, uniformly even when the multiplicative function varies with X. -/
theorem dyadic_distance_loss (hM : MertensInput) :
    ∀ᶠ X : ℝ in atTop, ∀ (f g : ℕ → ℂ),
      (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p, ‖g p‖ ≤ 1) →
      squaredDistance f g (X/2) - squaredDistance f g (√X/2) ≤ 2*(log 4 + 2) := by
  obtain ⟨M,B,_,hB⟩ := hM.estimate
  have h (a : ℝ → ℝ) (ha : Tendsto a atTop atTop) :
      ∀ᶠ X : ℝ in atTop, |primeMass (primesTo (a X))-log (log (a X))-M| ≤ 1 := by
    filter_upwards [ha.eventually hB, (tendsto_log_atTop.comp ha).eventually_ge_atTop (max B 1)] with X h₁ h₂
    exact h₁.trans ((div_le_one (by change max B 1 ≤ log (a X) at h₂; linarith [le_max_right B 1])).mpr
      ((le_max_left B 1).trans h₂))
  filter_upwards [h (·/2) (tendsto_id.atTop_div_const (by norm_num)),
    h (fun X => √X/2) (tendsto_sqrt_atTop.atTop_div_const (by norm_num)),
    eventually_ge_atTop (16:ℝ)] with X hhi hlo hX f g hf hg
  have hs : √X/2 ≤ X/2 := by
    have hh := Real.sq_sqrt (show 0 ≤ X by linarith)
    nlinarith only [hX, hh, sq_nonneg (√X-1)]
  have hvar := dyadic_loglog_variation hX ⟨le_rfl, hs⟩
  have hlog := (dyadic_loglog_variation hX ⟨hs, le_rfl⟩).2
  linarith only [distance_change_cutoff hs f g hf hg, hvar.1, hlog, (abs_le.mp hhi).2,
    (abs_le.mp hlo).1]

end
end AllScalesEPSElliott
