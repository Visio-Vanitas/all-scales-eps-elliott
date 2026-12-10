import AllScalesEPSElliott.Stage2Elliott.ElliottScale
import AllScalesEPSElliott.Stage2Elliott.SignZeroAndDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real Filter MeasureTheory
noncomputable section

private theorem short_length_saving :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, exp (L^(199/200:ℝ))/2 ≤ D →
      10 ≤ D ∧ log (log D)/log D ≤ 10*L^(-(81/100:ℝ)) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<19/200)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<199/200)).eventually_ge_atTop 20]
    with L hL hsplit hlarge D hD
  have hp : 0 < L := by linarith
  change 2 ≤ L^(19/200:ℝ) at hsplit
  change 20 ≤ L^(199/200:ℝ) at hlarge
  have hD₁ : 10 ≤ D := by linarith only [hD,hlarge,add_one_le_exp (L^(199/200:ℝ))]
  have hD₀ : 0 < D := by linarith
  have hlog := log_le_log (by positivity) hD
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at hlog
  have hv := mul_le_mul_of_nonneg_left hsplit (rpow_nonneg hp.le (9/10:ℝ))
  rw [← rpow_add hp,show (9/10+19/200:ℝ)=199/200 by norm_num] at hv
  have hx : L^(9/10:ℝ) ≤ log D := by linarith only [hlog,hv,hlarge,log_two_lt_d9]
  have hlpos := (rpow_pos_of_pos hp _).trans_le hx
  have hpow : L^(81/100:ℝ) ≤ (log D)^(9/10:ℝ) := by
    rw [show (81/100:ℝ) = (9/10)*(9/10) by norm_num,rpow_mul hp.le]
    exact rpow_le_rpow (rpow_nonneg hp.le _) hx (by norm_num)
  refine ⟨hD₁,?_⟩
  calc
    _ ≤ ((log D)^(1/10:ℝ)/(1/10:ℝ))/log D :=
      div_le_div_of_nonneg_right (log_le_rpow_div hlpos.le (by norm_num)) hlpos.le
    _ = 10/((log D)^(9/10:ℝ)) := by
      rw [div_eq_div_iff (by positivity) (rpow_pos_of_pos hlpos _).ne']
      have he : (log D)^(1/10:ℝ)*(log D)^(9/10:ℝ) = log D := by rw [← rpow_add hlpos]; norm_num
      linarith only [he]
    _ ≤ _ := by
      rw [rpow_neg hp.le,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (rpow_pos_of_pos hp _) hpow) (by norm_num)

/-- The rough-shift short mean at the moving Elliott scale. Its saving
uses the enlarged conductor and height window at the original prefix X. -/
theorem elliott_rough_short_mean (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X Y D : ℝ) (f : ℕ → ℂ),
      IsOneBoundedMultiplicative f → 0 < X → X/2 ≤ Y → Y ≤ X^2 → L^(1000:ℝ) ≤ log X →
      L ≤ exp (elliottMStar f X/40) → exp (L^(199/200:ℝ))/2 ≤ D → D ≤ Y →
      ∀ θ : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤ C*Y*D*L^(-(81/100:ℝ)) := by
  obtain ⟨C,hC,hest⟩ := hmrt.estimate
  refine ⟨12*C,by positivity,?_⟩
  filter_upwards [short_length_saving,eventually_ge_atTop (2:ℝ)] with L hlen hL
  intro X Y D f hf hX hXY hYX hLX hM hD hDY θ
  obtain ⟨h10,hs⟩ := hlen D hD
  have hY : 0 < Y := by linarith
  have hLp : 0 < L := by linarith
  have hLm : 1 ≤ L := by linarith
  have hlogX := log_le_log hX (by linarith : X ≤ Y*2)
  rw [log_mul hY.ne' (by norm_num)] at hlogX
  have hLpow : L^(900:ℝ)*L^(100:ℝ) = L^(1000:ℝ) := by rw [← rpow_add hLp]; norm_num
  have h100 : 2 ≤ L^(100:ℝ) := hL.trans (self_le_rpow_of_one_le hLm (by norm_num))
  have hbig := mul_le_mul_of_nonneg_left h100 (rpow_nonneg hLp.le (900:ℝ))
  rw [hLpow] at hbig
  have hYlog : L^(900:ℝ) ≤ log Y := by
    have := one_le_rpow hLm (by norm_num : 0 ≤ (900:ℝ))
    linarith only [hLX,hlogX,hbig,this,log_two_lt_d9]
  have hlogPos : 0 < log Y := lt_of_lt_of_le (rpow_pos_of_pos hLp (900:ℝ)) hYlog
  have hlogD : 1 ≤ log D :=
    (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans (by linarith))
  have hq : 1 ≤ mrtQ Y D := le_min
    (one_le_rpow ((one_le_rpow hLm (by norm_num)).trans hYlog) (by norm_num)) (one_le_pow₀ hlogD)
  have hcap : mrtQ Y D ≤ (log (2*X^2))^(1/125:ℝ) := by
    apply (min_le_left ..).trans
    apply rpow_le_rpow hlogPos.le _ (by norm_num)
    exact log_le_log hY (hYX.trans (by nlinarith only [sq_nonneg X]))
  have hdist := elliott_mrt_distance (fun p hp => hf.2.1 _ hp.pos) hY.le hXY hYX hq hcap
  have hm' := (log_le_iff_le_exp hLp).mpr hM
  have hpret : exp (-mrtDistance f Y (mrtQ Y D)/20) ≤ L^(-(81/100:ℝ)) := by
    rw [rpow_def_of_pos hLp,exp_le_exp]
    linarith only [hm',hdist,log_nonneg hLm]
  have hlogSave : 1/(log Y)^(1/700:ℝ) ≤ L^(-(81/100:ℝ)) := by
    rw [rpow_neg hLp.le,one_div]
    apply inv_anti₀ (rpow_pos_of_pos hLp _)
    calc
      _ ≤ L^((900:ℝ)*(1/700:ℝ)) := rpow_le_rpow_of_exponent_le hLm (by norm_num)
      _ = (L^(900:ℝ))^(1/700:ℝ) := rpow_mul hLp.le _ _
      _ ≤ _ := rpow_le_rpow (rpow_nonneg hLp.le _) hYlog (by norm_num)
  apply (hest Y D h10 hDY f hf.1 hf.2.1 hf.2.2 θ).trans
  have herr := add_le_add (add_le_add hpret hs) hlogSave
  have hz := mul_le_mul_of_nonneg_left herr (show 0 ≤ C*D*Y by positivity)
  linarith only [hz]

end
end AllScalesEPSElliott
