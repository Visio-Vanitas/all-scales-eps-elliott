import AllScalesEPSElliott.LowFrequency.TauArithmeticDyadic
import AllScalesEPSElliott.LowFrequency.TauOddPartBounds
import AllScalesEPSElliott.Assembly.PrefixLocalLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Filter Real

private theorem tau_eq_count (N : ℕ) : integerDyadicDiffCount N tau 0 = tauDyadicEqCount N := by
  apply congrArg Finset.card
  ext n
  simp only [mem_filter, sub_eq_zero, Nat.cast_inj]
  exact and_congr_right (fun _ => eq_comm)

theorem tau_prefix_of_progression_estimate (hθ : ModFiveThetaInput) (hF : FundamentalSieveLemmaInput)
    (hR : SmoothNumberTailInput) (hM : MertensInput)
    (hhigh : ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N)
      tauProgressionEstimate N ⌊U⌋₊ (U^(1/4:ℝ)) (B*N*exp (-c*sqrt U))) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, let U := log (log X)
      |(countEqTau X:ℝ)/X - cTau/(2*sqrt (π*U))| ≤ K/U^(5/8:ℝ) := by
  obtain ⟨C,hC,H⟩ := tau_dyadic_of_progression_estimate hθ hF hR hM hhigh
  have Hd : ∀ᶠ N : ℕ in atTop, ∀ _i : Unit, let U := log (log N)
      |(integerDyadicDiffCount N tau 0:ℝ)/N - cTau*latticeGaussianMass U 0| ≤ C/U^(5/8:ℝ) := by
    filter_upwards [H] with N hn _
    simpa only [tau_eq_count] using hn
  obtain ⟨K,hK,hp⟩ := prefix_family_of_dyadic_gaussian (fun _ : Unit => tau)
    (fun _ => 0) (fun _ => cTau) (fun _ => cTau_pos.le) (fun _ => cTau_lt_one.le) ⟨C,hC,Hd⟩
  refine ⟨K,hK,hp.mono fun X hx => ?_⟩
  simpa [countEqTau,gaussianDensity,latticeGaussianMass,div_eq_mul_inv] using hx ()

end AllScalesEPSElliott
