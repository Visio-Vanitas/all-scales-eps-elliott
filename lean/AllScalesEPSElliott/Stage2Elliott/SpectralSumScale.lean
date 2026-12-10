import AllScalesEPSElliott.Stage2Elliott.SpectralScales

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Filter Finset Real
noncomputable section

theorem exists_spectral_width (C₃ : ℝ) (hC : 0 ≤ C₃) :
    ∃ W : ℝ, 10 ≤ W ∧ exp 5*C₃ / sqrt W ≤ exp (-1) := by
  let v := exp 6 * C₃
  let W := max 10 (v^2)
  have hv : 0 ≤ v := mul_nonneg (exp_nonneg _) hC
  have hW : (10:ℝ) ≤ W := le_max_left ..
  have h₁ : v ≤ sqrt W := (le_sqrt hv (by linarith only [hW])).mpr (le_max_right ..)
  refine ⟨W,hW,(div_le_iff₀ (sqrt_pos.mpr (by linarith only [hW]))).mpr ?_⟩
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h₁ (exp_nonneg (-1)))
  dsimp [v]
  rw [← mul_assoc,← exp_add]
  norm_num

private theorem cut_factors {G : Stage2Graph.Data} {A : ℝ} (ha : G.Admissible A)
    (hW : 10 ≤ G.W) (hlarge : log G.L ≤ G.L^(9/10:ℝ)) :
    2^G.J * (G.K⁻¹ + G.L^(-100:ℝ) + exp (-2*G.W*G.J)) + exp (-(G.L^(9/10:ℝ))) ≤
      4*exp (-(G.J:ℝ)) := by
  have hJ := (G.spectral_supply_bounds ha (by linarith only [hW])).2.2.2.1
  have hj := Nat.cast_nonneg (α:=ℝ) G.J
  have hLp := zero_lt_one.trans_le ha.1
  have hb : (2:ℝ)^G.J ≤ exp G.J := by
    simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num)
      (by linarith only [add_one_le_exp (1:ℝ)] : 2 ≤ exp 1) G.J
  have h1 : 2^G.J*G.K⁻¹ ≤ exp (-(G.J:ℝ)) := by
    rw [K,← exp_neg]
    apply (mul_le_mul_of_nonneg_right hb (exp_nonneg _)).trans
    rw [←exp_add,exp_le_exp]; linarith only [hj]
  have h2 : 2^G.J*G.L^(-100:ℝ) ≤ exp (-(G.J:ℝ)) := by
    rw [rpow_def_of_pos hLp]
    apply (mul_le_mul_of_nonneg_right hb (exp_nonneg _)).trans
    rw [←exp_add,exp_le_exp]; linarith only [hJ,hj]
  have h3 : 2^G.J*exp (-2*G.W*G.J) ≤ exp (-(G.J:ℝ)) := by
    apply (mul_le_mul_of_nonneg_right hb (exp_nonneg _)).trans
    rw [←exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hW hj,hj]
  have h4 := exp_le_exp.mpr (neg_le_neg (hJ.trans hlarge))
  linarith only [h1,h2,h3,h4]

private theorem principal_bins {G : Stage2Graph.Data} {A C : ℝ} (ha : G.Admissible A)
    (hW : 10 ≤ G.W) (hC : 0 ≤ C) (hfit : exp 5*C/sqrt G.W ≤ exp (-1)) :
    (G.bins.card:ℝ) * (12*exp 1*G.S/G.L*G.K*(C*sqrt G.W)^G.J) ≤
      (101*12*exp 1)*(G.S*G.V)*exp (-(G.J:ℝ)) := by
  obtain ⟨hS,hV,_,_,hbins⟩ := G.spectral_supply_bounds ha (by linarith only [hW])
  have hw : 0 < G.W := by linarith only [hW]
  have hK := exp_pos (4*G.J)
  have hη := exp_pos (-(G.J:ℝ))
  have hs := zero_lt_one.trans_le hS
  have hl := zero_lt_one.trans_le ha.1
  let B := C*sqrt G.W
  have hstep : exp 5*B ≤ exp (-1)*G.W := by
    have h₁ := (div_le_iff₀ (sqrt_pos.mpr hw)).mp hfit
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg G.W)
    dsimp [B]
    nlinarith only [h₂,mul_assoc (exp (-1)) (sqrt G.W) (sqrt G.W),
      congrArg (fun y : ℝ => exp (-1)*y) (Real.mul_self_sqrt hw.le)]
  have hpow := pow_le_pow_left₀ (mul_nonneg (exp_nonneg _) (mul_nonneg hC (sqrt_nonneg _))) hstep G.J
  rw [mul_pow (exp 5) B,mul_pow (exp (-1)) G.W,← exp_nat_mul,← exp_nat_mul,mul_neg,mul_one] at hpow
  have hke : G.K / G.η = exp (G.J*5) := by
    rw [K,η,← exp_sub]; congr 1; ring
  have hmaj : G.K / G.η * B^G.J ≤ G.V*exp (-(G.J:ℝ)) :=
    hke ▸ hpow.trans ((mul_le_mul_of_nonneg_left hV (exp_nonneg _)).trans_eq (mul_comm ..))
  change _ * (12*exp 1*G.S/G.L*G.K*B^G.J) ≤ _
  calc
    _ ≤ (101*G.L/G.η) * (12*exp 1*G.S/G.L*G.K*B^G.J) :=
      mul_le_mul_of_nonneg_right hbins (by dsimp [B]; have : 0 ≤ G.K := hK.le; positivity)
    _ = (101*12*exp 1*G.S)*(G.K/G.η*B^G.J) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmaj (by positivity)).trans_eq (by ring)

theorem regular_cut_sum_scale {W C Ccut : ℝ} (hW : 10 ≤ W) (hC : 0 ≤ C) (hcut : 0 ≤ Ccut)
    (hfit : exp 5*C/sqrt W ≤ exp (-1)) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.W = W → G.Admissible A →
      G.J = ⌊log L/(2400*W)⌋₊ → ∀ F R : ℕ → ℂ,
      (∀ j ∈ G.bins, ‖R j‖ ≤ 12*exp 1*G.S/L*G.K*(C*sqrt W)^G.J + 5*exp (-L/2)) →
      (∑ j ∈ G.bins, ‖F j-R j‖) ≤ Ccut*G.S*G.V*
        (2^G.J*(G.K⁻¹+L^(-100:ℝ)+exp (-2*W*G.J)) + exp (-(L^(9/10:ℝ)))) →
      ‖∑ j ∈ G.bins, F j‖ ≤ ((101*12*exp 1+505+4*Ccut)*exp 1) * G.S*G.V *
        L^(-(1/(2400*W)):ℝ) := by
  have h₁ := (isLittleO_log_rpow_atTop (r:=9/10) (by norm_num)).bound (show (0:ℝ)<1 by norm_num)
  have h₂ := (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).bound (show (0:ℝ)<1/6 by norm_num)
  filter_upwards [h₁,h₂,eventually_ge_atTop (1:ℝ)] with L h₁ h₂ hL G A hGL hGW ha hJ F R hreg hdel
  have hLp := zero_lt_one.trans_le hL
  have hW' : 10 ≤ G.W := hGW ▸ hW
  obtain ⟨hS,_,hV,hj,hbins⟩ := G.spectral_supply_bounds ha (by linarith only [hW'])
  rw [hGL] at hj hbins
  have hs := zero_lt_one.trans_le hS
  have hv := zero_lt_one.trans_le hV
  have hsv : 1 ≤ G.S*G.V := one_le_mul_of_one_le_of_one_le hS hV
  simp only [rpow_one,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL),
    abs_of_nonneg (rpow_nonneg hLp.le _),abs_of_nonneg hLp.le,one_mul] at h₁ h₂
  let η := exp (-(G.J:ℝ))
  have hη : 0 < η := exp_pos _
  have hscale : η ≤ exp 1 * L^(-(1/(2400*W)):ℝ) := by
    rw [rpow_def_of_pos hLp,←exp_add]
    apply exp_le_exp.mpr
    have hf := Nat.lt_floor_add_one (log L/(2400*W))
    rw [← hJ] at hf
    rw [show log L * -(1/(2400*W)) = -(log L/(2400*W)) by ring]
    linarith only [hf]
  have hbulk : (G.bins.card:ℝ)*(5*exp (-L/2)) ≤ 505 * (G.S*G.V)*η := by
    have he : L*exp (G.J:ℝ)*exp (-L/2) ≤ η := by
      nth_rw 1 [←exp_log hLp]
      rw [←exp_add,←exp_add]
      apply exp_le_exp.mpr
      linarith only [hj,h₂]
    have hηinv : G.η⁻¹ = exp G.J := by rw [Data.η,←exp_neg,neg_neg]
    calc
      _ ≤ (101*L/G.η)*(5*exp (-L/2)) := mul_le_mul_of_nonneg_right hbins (by positivity)
      _ = 505*(L*exp G.J*exp (-L/2)) := by rw [div_eq_mul_inv,hηinv]; ring
      _ ≤ 505*η := mul_le_mul_of_nonneg_left he (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hsv]) hη.le
  have hmain := principal_bins ha hW' hC (hGW ▸ hfit)
  rw [hGL,hGW] at hmain
  have hfac := cut_factors ha hW' (by simpa only [hGL] using h₁)
  rw [hGL,hGW] at hfac
  have hd := hdel.trans (mul_le_mul_of_nonneg_left hfac (mul_nonneg (mul_nonneg hcut hs.le) hv.le))
  have hreg' := sum_le_sum hreg
  simp only [sum_const,nsmul_eq_mul,mul_add] at hreg'
  have hsum := sum_le_sum (s:=G.bins) (fun j _ => norm_le_insert' (F j) (R j))
  rw [sum_add_distrib] at hsum
  refine (norm_sum_le ..).trans (hsum.trans ?_)
  calc
    _ ≤ ((101*12*exp 1+505+4*Ccut)*(G.S*G.V))*η := by
      dsimp [η] at hbulk ⊢
      linarith only [hd,hmain,hbulk,hreg']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (by positivity)).trans_eq (by ring)

end
end AllScalesEPSElliott.Stage2Graph.Data
