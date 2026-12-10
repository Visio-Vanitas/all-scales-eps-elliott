import AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassSupply
import AllScalesEPSElliott.Stage2Elliott.UniformRate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real
noncomputable section

theorem moving_centering_budget {L X W : ℝ} (hL : 1 ≤ L) (hW : 10 ≤ W) (hLX : L ≤ X)
    {h l J : ℕ} (hh : (h:ℝ) ≤ L^(1/100:ℝ)) (hl : (l:ℝ) ≤ L^(1/100:ℝ))
    (hJ : J = ⌊log L/(2400*W)⌋₊) :
    let a := 1/(2400*W)
    let η := exp (-(J:ℝ))
    η + X⁻¹ + L^(-98:ℝ) + (l:ℝ)/η*2^J*(L^(-(1/20):ℝ)+(h:ℝ)*L^(-(11/20):ℝ)) ≤
      (exp 1 + 4)*L^(-a) := by
  intro a η
  have hLp := zero_lt_one.trans_le hL
  have hWp : 0 < 2400*W := by linarith
  have ha : a ≤ 1/1000 := by
    dsimp [a]
    rw [div_le_div_iff₀ hWp (by norm_num)]
    linarith
  have hfloor : (J:ℝ) ≤ a*log L := by
    rw [hJ,mul_comm a,← div_eq_mul_one_div]
    exact Nat.floor_le (div_nonneg (log_nonneg hL) hWp.le)
  have hfloor' : a*log L < (J:ℝ) + 1 := by
    rw [hJ,mul_comm a,← div_eq_mul_one_div]
    exact Nat.lt_floor_add_one _
  have hη : η ≤ exp 1*L^(-a) := by
    rw [rpow_def_of_pos hLp,← exp_add]
    exact exp_le_exp.mpr (by linarith only [hfloor'])
  have hη' : η⁻¹ ≤ L^a := by
    rw [show η⁻¹ = exp J by simp [η,exp_neg],rpow_def_of_pos hLp]
    exact exp_le_exp.mpr (by linarith only [hfloor])
  have htwo : (2:ℝ)^J ≤ L^a := by
    apply le_trans _ hη'
    rw [show η⁻¹ = (exp 1)^J by simp [η,exp_neg]]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (1:ℝ)]) _
  have hsmall : (h:ℝ)*L^(-(11/20):ℝ) ≤ L^(-(1/20):ℝ) := by
    calc
      _ ≤ L^(1/100:ℝ)*L^(-(11/20):ℝ) := by gcongr
      _ ≤ _ := by rw [← rpow_add hLp]; exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hcost : (l:ℝ)/η*2^J*L^(-(1/20):ℝ) ≤ L^(-a) := by
    calc
      _ ≤ L^(1/100:ℝ) * L^a * L^a * L^(-(1/20):ℝ) := by rw [div_eq_mul_inv]; gcongr
      _ ≤ _ := by
        rw [← rpow_add hLp,← rpow_add hLp,← rpow_add hLp]
        exact rpow_le_rpow_of_exponent_le hL (by linarith only [ha])
  have h98 : L^(-98:ℝ) ≤ L^(-a) := rpow_le_rpow_of_exponent_le hL (by linarith only [ha])
  have hX : X⁻¹ ≤ L^(-a) := (inv_anti₀ hLp hLX).trans (by
    rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hL (by linarith only [ha]))
  have hw : 0 ≤ (l:ℝ)/η*2^J := by dsimp [η]; positivity
  have h2 := mul_le_mul_of_nonneg_left hsmall hw
  rw [mul_add]
  linarith only [hη,hX,h98,hcost,h2]

theorem case2_divide_mass {W L S V mass C₁ C₂ : ℝ} (hW : 10 ≤ W) (hL : 1 ≤ L)
    (hSV : 0 < S*V) (z b : ℂ)
    (hm : L^(-11*(1/(200000*W))) * (S*V)/2 ≤ mass)
    (he : ‖z-(mass:ℂ)*b‖ ≤ C₁*(S*V)*L^(-(1/(2400*W))))
    (hs : ‖z‖ ≤ C₂*(S*V)*L^(-(1/(2400*W))))
    (hC : 0 ≤ C₁ + C₂) :
    ‖b‖ ≤ (2*(C₁+C₂))*L^(-(1/(200000*W))) := by
  let lam := 1/(200000*W)
  let a := 1/(2400*W)
  have hLp := zero_lt_one.trans_le hL
  have hWp : 0 < W := by linarith
  have hmass : 0 < mass := lt_of_lt_of_le (div_pos (mul_pos (rpow_pos_of_pos hLp _) hSV)
    (by norm_num)) hm
  have h := norm_le_norm_add_norm_sub' ((mass:ℂ)*b) z
  rw [norm_sub_rev] at he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmass] at h
  have hh := (mul_le_mul_of_nonneg_right hm (norm_nonneg b)).trans (h.trans (add_le_add hs he))
  change L^(-11*lam)*(S*V)/2 * ‖b‖ ≤ C₂*(S*V)*L^(-a) + C₁*(S*V)*L^(-a) at hh
  have hv : ‖b‖ ≤ (2*(C₁+C₂))*L^(-a+11*lam) := by
    apply le_of_mul_le_mul_left (a := L^(-11*lam)*(S*V)/2) _ (by positivity)
    refine hh.trans_eq ?_
    rw [rpow_add hLp, show -11*lam = -(11*lam) by ring, rpow_neg hLp.le (11*lam)]
    field_simp [(rpow_pos_of_pos hLp (11*lam)).ne']
    ring
  exact hv.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (by
    dsimp [a,lam]
    field_simp
    linarith)) (by positivity))

end
end AllScalesEPSElliott
