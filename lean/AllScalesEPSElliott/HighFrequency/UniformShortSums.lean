import AllScalesEPSElliott.HighFrequency.DyadicDistance
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Filter Real Finset
noncomputable section

theorem squaredDistance_mono_of_bounded (f g : ℕ → ℂ) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (hg : ∀ p, ‖g p‖ ≤ 1) : Monotone (squaredDistance f g) := by
  intro X Y hxy
  have hsub : primesTo X ⊆ primesTo Y := fun _ hp =>
    let ⟨hpp, hpx⟩ := mem_primesTo.mp hp
    mem_primesTo.mpr ⟨hpp, hpx.trans hxy⟩
  apply sum_le_sum_of_subset_of_nonneg hsub
  intro p hp _
  have h := (Complex.re_le_norm (f p * star (g p))).trans <| (norm_mul_le ..).trans
    (mul_le_mul (hf p (mem_primesTo.mp hp).1) (by simpa using hg p) (norm_nonneg _) zero_le_one)
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- Taking the infimum over characters and heights at the actual short-sum
scale Y preserves the lower bound obtained at X/2. -/
theorem mrt_distance_of_phase_bound {X Y Q b : ℝ} {f : ℕ → ℂ} (hxy : X/2 ≤ Y)
    (hY : 0 ≤ Y) (hQ : 1 ≤ Q) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (h : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Q → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ Y →
      b ≤ squaredDistance f (twistedChar χ t) (X/2)) :
    b ≤ mrtDistance f Y Q := by
  apply le_csInf
  · exact ⟨_, 1, Nat.zero_lt_one, by simpa using hQ, 1, 0, by simpa using hY, rfl⟩
  · rintro v ⟨q,hq,hqQ,χ,t,ht,rfl⟩
    let : NeZero q := ⟨hq.ne'⟩
    exact (h q hq hqQ χ t ht).trans (squaredDistance_mono_of_bounded _ _ hf (norm_twistedChar_le χ t) hxy)

theorem high_frequency_short_sums (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) (hMRT : MRTShortExponentialInput) :
    ∃ B > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (w α Y H : ℝ) (f : ℕ → ℂ),
      w ≤ log (log X) → (log (log X)) ^ (-(1/4) : ℝ) ≤ |α| → |α| ≤ 1/2 →
      √X/2 ≤ Y → Y ≤ X^2 → 10 ≤ H → H ≤ Y →
      f 1 = 1 → (∀ n, 0 < n → ‖f n‖ ≤ 1) →
      (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b) →
      (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      ∀ θ : ℝ, (∫ x in (0 : ℝ)..Y, ‖shortSum f θ H x‖) ≤ B * H * Y *
        (exp (-√(log (log X)) / 640) + log (log H) / log H + 1 / (log Y) ^ (1/700 : ℝ)) := by
  obtain ⟨B,hB,hest⟩ := hMRT.estimate
  refine ⟨B,hB,?_⟩
  filter_upwards [three_regime_phase_distance hM hV hP, dyadic_distance_loss hM,
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)).eventually_ge_atTop (64*(log 4+2)),
    eventually_ge_atTop (20:ℝ)]
    with X hX hloss hsqrt hlarge w α Y H f hw ha ha' hxy hY hH hHY hf1 hf hmul hfp θ
  have hYpos : 0 < Y := by linarith
  have hfprime (p : ℕ) (hp : p.Prime) := hf p hp.pos
  have hlogH : 1 ≤ log H := by
    rw [← Real.exp_le_exp, exp_log (by linarith)]
    exact (le_of_lt Real.exp_one_lt_three).trans (by linarith)
  have hmin : 1 ≤ mrtQ Y H := le_min
    (one_le_rpow (hlogH.trans (log_le_log (by linarith) hHY)) (by norm_num))
    (one_le_pow₀ hlogH)
  have hmax : mrtQ Y H ≤ (log (2*X^2))^(1/125:ℝ) :=
    (min_le_left ..).trans (rpow_le_rpow (log_nonneg (by linarith))
      (log_le_log hYpos (by nlinarith only [hY, sq_nonneg X])) (by norm_num))
  change 64*(log 4+2) ≤ √(log (log X)) at hsqrt
  have hD := mrt_distance_of_phase_bound hxy hYpos.le hmin hfprime (b:=√(log (log X))/32)
    (fun q hq hq' χ t ht => by
      let : NeZero q := ⟨hq.ne'⟩
      have h := hX w α f q χ t hw ha ha' hfprime hfp hq (hq'.trans hmax) (ht.trans hY)
      have h' := hloss f (twistedChar χ t) hfprime (norm_twistedChar_le χ t)
      linarith only [h,h',hsqrt, le_max_right (α^2*log (log X)) (√(log (log X)))])
  apply (hest Y H hH hHY f hf1 hf hmul θ).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  apply add_le_add_left
  exact exp_le_exp.mpr (by linarith only [hD])

end
end AllScalesEPSElliott
