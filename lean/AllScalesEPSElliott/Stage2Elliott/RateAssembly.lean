import AllScalesEPSElliott.Stage2Elliott.UniformRate
import AllScalesEPSElliott.Stage2Elliott.CaseOne

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Filter Real
noncomputable section

/-- At small L the two explicit terms of the final bound pay for the trivial
estimate. Large moduli are handled directly by counting the progression. -/
theorem rate_of_small_defect_estimate (hθ : ModFiveThetaInput) (hM : MertensInput)
    {A lam K : ℝ} (hA : 1000 ≤ A) (hlam : 0 < lam) (hlam' : lam ≤ 1/100) (hK : 0 < K)
    (hcase : ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (f g : ℕ → ℂ) (h l : ℕ) (b : ℤ),
      L = elliottScaleL A (1/40) f X → 3 ≤ X →
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) → 1 ≤ l → (l:ℝ) < L^lam →
      max (amplitudeDefect f X) (amplitudeDefect g X) < lam*log L →
      (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ K*L^(-lam)) :
    ∃ C > (0:ℝ), ElliottUnnormalizedRate A lam C := by
  obtain ⟨C₁,h₁,H₁⟩ := case1_large_defect_unnormalized hθ hM
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp hcase
  let T := max 1 L₀
  have hT : 1 ≤ T := le_max_left ..
  have hT' : 0 < T^lam := rpow_pos_of_pos (zero_lt_one.trans_le hT) _
  let C := max (max K (C₁+1)) (max 2 (T^lam))
  refine ⟨C,lt_of_lt_of_le hK ((le_max_left ..).trans (le_max_left ..)),?_⟩
  intro X hX f g hf hg h l b hh hcap hl
  let L := elliottScaleL A (1/40) f X
  have hXp : 0 < X := by linarith
  obtain ⟨hL,hLX,_⟩ := elliott_scale_range hX (by linarith only [hA]) (by norm_num : 0 ≤ (1/40:ℝ))
    (fun p hp => hf.2.1 p hp.pos)
  change 1 ≤ L at hL
  change L ≤ X at hLX
  change (h:ℝ) ≤ L^_ at hcap
  change _ ≤ C*L^(-lam)
  have hLp := zero_lt_one.trans_le hL
  have hpow : 0 ≤ L^(-lam) := rpow_nonneg hLp.le _
  have hle (D : ℝ) (hd : D ≤ C) : D*L^(-lam) ≤ C*L^(-lam) :=
    mul_le_mul_of_nonneg_right hd hpow
  by_cases small : L < T
  · have hb := (elliottProgressionSum_norm_bounds hf hg X h l b).1
    have hsum : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖f n‖) ≤ X := by
      have hh := Finset.sum_le_sum (s := Finset.Icc 1 ⌊X⌋₊) (fun n hn => hf.2.1 n (Finset.mem_Icc.mp hn).1)
      simpa [Nat.card_Icc] using hh.trans (show (∑ _n ∈ Finset.Icc 1 ⌊X⌋₊, (1:ℝ)) ≤ X by
        simpa [Nat.card_Icc] using Nat.floor_le hXp.le)
    have hunit : (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ 1 := by
      rw [one_div,inv_mul_eq_div,div_le_one hXp]
      exact hb.trans hsum
    refine hunit.trans (le_trans ?_ (hle _ ((le_max_right ..).trans (le_max_right ..))))
    rw [rpow_neg hLp.le, ← div_eq_mul_inv,one_le_div (rpow_pos_of_pos hLp _)]
    exact rpow_le_rpow hLp.le small.le hlam.le
  have hshift : (h:ℝ)/X ≤ L^(-lam) := by
    rw [rpow_neg hLp.le, ← one_div, div_le_div_iff₀ hXp (rpow_pos_of_pos hLp lam),one_mul]
    calc
      _ ≤ L^(1/100:ℝ)*L^lam := mul_le_mul_of_nonneg_right hcap (rpow_nonneg hLp.le _)
      _ ≤ L^(1:ℝ) := by rw [← rpow_add hLp]; exact rpow_le_rpow_of_exponent_le hL (by linarith)
      _ ≤ X := by simpa using hLX
  by_cases big : L^lam ≤ (l : ℝ)
  · have H := large_modulus_unnormalized hXp hLp hf.2.1 hg.2.1 h l b big
    have h1 : (1:ℝ)/X ≤ h/X := by gcongr; exact_mod_cast hh
    have HC := hle 2 ((le_max_left ..).trans (le_max_right ..))
    linarith only [H,h1,hshift,HC]
  by_cases hd : lam*log L ≤ max (amplitudeDefect f X) (amplitudeDefect g X)
  · have H := H₁ X L lam (by linarith) hLp f g hf hg hd h l b
    have HC := hle (C₁+1) ((le_max_right ..).trans (le_max_left ..))
    linarith only [H,hshift,HC]
  exact (h₀ L ((le_max_right ..).trans (le_of_not_gt small)) X f g h l b rfl hX hf hg hh hcap hl
    (lt_of_not_ge big) (lt_of_not_ge hd)).trans (hle K ((le_max_left ..).trans (le_max_left ..)))

/-- Multiplying the common estimate by l costs at most a quarter of lam. -/
theorem normalized_of_uniform_rate {A lam C X : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam)
    (hC : 0 ≤ C) (rate : ElliottUnnormalizedRate A lam C) (hX : 3 ≤ X) (f g : ℕ → ℂ)
    (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    (h l : ℕ) (b : ℤ) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (hh' : (h:ℝ) ≤ (elliottScaleL A (1/40) f X)^(1/100 : ℝ))
    (hl' : (l:ℝ) ≤ (elliottScaleL A (1/40) f X)^(lam/4)) :
    (l/X)*‖elliottProgressionSum f g X h l b‖ ≤ C * (
      exp (-(1/40) * (lam/2) * elliottMStar f X) + (log X)^(-(lam/2)/A)) := by
  let L := elliottScaleL A (1/40) f X
  have hL := (elliott_scale_range hX hA (by norm_num : (0:ℝ) ≤ 1/40) (fun p hp => hf.2.1 p hp.pos)).1
  have hXp : 0 < X := by linarith
  calc
    _ = (l:ℝ)*((1/X)*‖elliottProgressionSum f g X h l b‖) := by ring
    _ ≤ L^(lam/4)*(C*L^(-lam)) :=
      mul_le_mul hl' (rate X hX f g hf hg h l b hh hh' hl) (by positivity) (rpow_nonneg (by linarith : 0 ≤ L) _)
    _ = C*L^(lam/4-lam) := by rw [sub_eq_add_neg,rpow_add (zero_lt_one.trans_le hL)]; ring
    _ ≤ C*L^(-(lam/2)) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (by linarith)) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (elliott_scale_rhs (by linarith) (by positivity) f) hC

end
end AllScalesEPSElliott
