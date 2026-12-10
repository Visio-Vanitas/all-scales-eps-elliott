import AllScalesEPSElliott.Stage2Elliott.UniformRate
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

private theorem liouville_bdd : IsOneBoundedMultiplicative (fun n => (liouville n:ℂ)) := by
  refine ⟨by simp [liouville_apply_one],?_,?_⟩
  · intro n hn
    simp [liouville_apply hn.ne']
  · intro m n _ _ _
    simp [liouville_apply_mul]

private theorem moebius_bdd : IsOneBoundedMultiplicative (fun n => (μ n:ℂ)) := by
  refine ⟨by simp [isMultiplicative_moebius.map_one],?_,?_⟩
  · intro n _
    rcases moebius_eq_or n with h|h|h <;> simp [h]
  · intro m n _ _ hc
    simp [isMultiplicative_moebius.map_mul_of_coprime hc]

private theorem prime_minus_one {A lam C X σ : ℝ} (hsA : σ ≤ 1/A)
    (hsd : σ ≤ 1/2560) (hX : 3 ≤ X) (hu : 16 ≤ log (log X)) (hlam : 0 < lam)
    (hC : 0 ≤ C) (hrate : ElliottUnnormalizedRate A lam C)
    (hdist : ∀ w α : ℝ, ∀ f : ℕ → ℂ, w ≤ log (log X) → (log (log X))^(-(1/4):ℝ) ≤ |α| →
      |α| ≤ 1/2 → (∀ p, p.Prime → ‖f p‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      max (α^2*log (log X)) (sqrt (log (log X)))/16 ≤ elliottMStar f X)
    {f g : ℕ → ℂ} (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    (hp : ∀ p, p.Prime → f p = -1) {h l : ℕ} (t : ℤ) (hh : 1 ≤ h)
    (hh' : (h:ℝ) ≤ (log X)^(σ/100)) (hl : 1 ≤ l) (hl' : (l:ℝ) ≤ (log X)^(σ*lam/2)) :
    (l/X : ℝ)*‖elliottProgressionSum f g X h l t‖ ≤ C*(log X)^(-(σ*lam/2)) := by
  let U := log (log X)
  have hx : 0 < X := by linarith only [hX]
  have hl1 : 1 ≤ log X := (le_log_iff_exp_le hx).mpr (exp_one_lt_three.le.trans hX)
  have hlog := zero_lt_one.trans_le hl1
  have hu0 : 0 ≤ U := by linarith only [hu]
  have hα : U^(-(1/4):ℝ) ≤ |(1/2:ℝ)| := by
    rw [abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)),rpow_neg hu0,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hpow : (2:ℝ) = ((2:ℝ)^4)^(1/4:ℝ) := by
      rw [← rpow_natCast_mul (by norm_num)]; norm_num
    rw [hpow]
    apply rpow_le_rpow (by norm_num) _ (by norm_num)
    norm_num; exact hu
  have he : additiveChar (1/2) 1 = -1 := by
    dsimp [additiveChar]
    rw [show (2*π*(1/2)*(1:ℤ) : ℝ) = π by norm_num; ring]
    exact Complex.exp_pi_mul_I
  have hd := hdist 0 (1/2) f hu0 hα (by norm_num) (fun p pp => hf.2.1 p pp.pos)
    (fun p pp _ => (hp p pp).trans he.symm)
  have hM : (1/2:ℝ)^2*U/16 ≤ elliottMStar f X :=
    (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)).trans hd
  let L := elliottScaleL A (1/40) f X
  have hL : (log X)^σ ≤ L := by
    apply le_min (rpow_le_rpow_of_exponent_le hl1 hsA)
    rw [rpow_def_of_pos hlog,exp_le_exp]
    change U*σ ≤ 1/40*elliottMStar f X
    linarith only [hM,mul_le_mul_of_nonneg_left hsd hu0]
  have hH : (h:ℝ) ≤ L^(1/100:ℝ) := by
    apply hh'.trans
    rw [show σ/100=σ*(1/100) by ring,rpow_mul hlog.le]
    exact rpow_le_rpow (rpow_nonneg hlog.le _) hL (by norm_num)
  have H := hrate X hX f g hf hg h l t hh hH hl
  have hdcy := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hlog _) hL (neg_nonpos.mpr hlam.le)
  have hb := (mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left hdcy hC))
    (Nat.cast_nonneg l))
  rw [← rpow_mul hlog.le] at hb
  have hprod := mul_le_mul_of_nonneg_right hl'
    (show 0 ≤ C*(log X)^(σ * -lam) by positivity)
  calc
    _ ≤ (l:ℝ)*(C*(log X)^(σ * -lam)) := by simpa only [div_eq_mul_inv,one_mul,mul_assoc] using hb
    _ ≤ _ := hprod
    _ = _ := by rw [mul_left_comm,← rpow_add hlog]; congr 2; ring

/-- Moving shifts and progressions for the actual Liouville and Möbius functions
against an arbitrary common 1-bounded multiplicative function. -/
theorem moving_liouville_mobius_of_rate (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) {A lam C : ℝ} (hA : 0 < A) (hlam : 0 < lam) (hC : 0 < C)
    (hrate : ElliottUnnormalizedRate A lam C) :
    ∃ θh > (0:ℝ), ∃ θl > (0:ℝ), ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ X : ℝ in atTop,
    ∀ g : ℕ → ℂ, IsOneBoundedMultiplicative g → ∀ (h l : ℕ) (t : ℤ),
      1 ≤ h → (h:ℝ) ≤ (log X)^θh → 1 ≤ l → (l:ℝ) ≤ (log X)^θl →
      (l/X : ℝ)*(‖elliottProgressionSum (fun n => (liouville n:ℂ)) g X h l t‖ +
        ‖elliottProgressionSum (fun n => (μ n:ℂ)) g X h l t‖) ≤ B*(log X)^(-c) := by
  let σ := min (1/A) (1/2560:ℝ)
  have hσ : 0 < σ := lt_min (by positivity) (by norm_num)
  refine ⟨σ/100,by positivity,σ*lam/2,by positivity,σ*lam/2,by positivity,2*C,by positivity,?_⟩
  filter_upwards [elliott_high_frequency_distance hM hV hP,eventually_ge_atTop (3:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (16:ℝ)]
    with X hd hX hu g hg h l t hh hhb hl hlb
  have H₁ := prime_minus_one (σ:=σ) (min_le_left ..) (min_le_right ..) hX hu hlam hC.le hrate hd
    liouville_bdd hg (fun p hp => by simp [liouville_apply hp.ne_zero,cardFactors_apply_prime hp])
    t hh hhb hl hlb
  have H₂ := prime_minus_one (σ:=σ) (min_le_left ..) (min_le_right ..) hX hu hlam hC.le hrate hd
    moebius_bdd hg (fun p hp => by simp [moebius_apply_prime hp]) t hh hhb hl hlb
  rw [mul_add]
  linarith only [H₁,H₂]

end
end AllScalesEPSElliott
