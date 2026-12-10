import AllScalesEPSElliott.Stage2Elliott.RateAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real
noncomputable section

/-- Mertens' upper estimate absorbs the logarithmic cap even in the small-X
alternative in the inverse theorem. The constants need not be effective. -/
theorem inverse_elliott_of_rate (hM : MertensInput) {A lam C : ℝ}
    (hA : 1000 ≤ A) (hlam : 0 < lam) (hlam' : lam ≤ 1/100) (hC : 0 < C) (rate : ElliottUnnormalizedRate A lam C) :
    ∃ B₁ > (0:ℝ), ∃ B₂ > (0:ℝ), ∀ (X : ℝ), 3 ≤ X → ∀ f g : ℕ → ℂ,
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), let L := elliottScaleL A (1/40) f X
      1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) → 1 ≤ l → (l:ℝ) ≤ L^(lam/4) →
      ∀ η : ℝ, 0 < η → η ≤ (l/X)*‖elliottProgressionSum f g X h l b‖ →
        elliottMStar f X ≤ B₁ * log (B₂/η) := by
  obtain ⟨K,hK⟩ := mertens_upper_all hM
  let b₁ := 4*A/lam
  let b₂ := C*exp (|K|+1)
  have hA' : 0 < A := by linarith
  refine ⟨b₁,by dsimp [b₁]; positivity,b₂,by dsimp [b₂]; positivity,?_⟩
  intro X hX f g hf hg h l b L hh hh' hl hl' η hη hcor
  have hXp : 0 < X := by linarith
  have hlog : 0 < log X := log_pos (by linarith)
  have hL := (elliott_scale_range hX (by linarith only [hA]) (by norm_num : 0 ≤ (1/40:ℝ))
    (fun p hp => hf.2.1 p hp.pos)).1
  change 1 ≤ L at hL
  have hLp := zero_lt_one.trans_le hL
  have hbound : η ≤ C * L^(-(lam/2)) := by
    apply hcor.trans
    calc
      _ = (l:ℝ)*((1/X)*‖elliottProgressionSum f g X h l b‖) := by ring
      _ ≤ L^(lam/4)*(C*L^(-lam)) :=
        mul_le_mul hl' (rate X hX f g hf hg h l b hh hh' hl) (by positivity) (rpow_nonneg hLp.le _)
      _ = C * L^(lam/4-lam) := by rw [sub_eq_add_neg,rpow_add hLp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (by linarith)) hC.le
  have hlog' := log_le_log hη hbound
  rw [log_mul hC.ne' (rpow_pos_of_pos hLp _).ne',log_rpow hLp] at hlog'
  have hdist := (elliottMStar_le_primeMass hX (fun p hp => hf.2.1 p hp.pos)).trans
    (mul_le_mul_of_nonneg_left (hK X (by linarith)) (by norm_num : (0:ℝ) ≤ 2))
  have base : elliottMStar f X ≤ 2*A*log L + 2*|K| := by
    dsimp only [L,elliottScaleL]
    rcases le_total ((log X)^(1/A)) (exp ((1/40)*elliottMStar f X)) with he | he
    · rw [min_eq_left he,log_rpow hlog]
      field_simp
      linarith only [hdist, le_abs_self K]
    · rw [min_eq_right he,log_exp]
      have hm := elliottMStar_nonneg hX (fun p hp => hf.2.1 p hp.pos)
      nlinarith only [mul_le_mul_of_nonneg_right hA hm,hm,abs_nonneg K]
  dsimp [b₁,b₂]
  rw [log_div (mul_pos hC (exp_pos _)).ne' hη.ne',log_mul hC.ne' (exp_ne_zero _),log_exp]
  rw [div_mul_eq_mul_div,le_div_iff₀ hlam]
  nlinarith only [hA'.le, mul_le_mul_of_nonneg_right base hlam.le,
    mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ 4*A),
    mul_nonneg (abs_nonneg K) (show 0 ≤ 2*A-lam by linarith)]

end
end AllScalesEPSElliott
