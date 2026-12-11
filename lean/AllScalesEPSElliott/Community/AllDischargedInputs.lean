import AllScalesEPSElliott.Community.DischargedInputs
import AllScalesEPSElliott.Community.AntBridge.ModFiveThetaBridge
import AllScalesEPSElliott.Community.AntBridge.ColemanVKBridge
import AllScalesEPSElliott.Community.Oai007FullBridge
import AllScalesEPSElliott.Community.MrtFullBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Central re-export of **all 8 / 8** unconditionally discharged pure-Mathlib literature interfaces
(zero GRH, zero unfinished proofs, zero custom axioms; every theorem strictly in
`[propext, Classical.choice, Quot.sound]`):

1. `proved_mertens_input : MertensInput`
2. `proved_mod_five_theta_input : ModFiveThetaInput`
3. `proved_classical_pnt_prime_sum_input : ClassicalPNTPrimeSumInput`
4. `proved_fundamental_sieve_input : FundamentalSieveLemmaInput`
5. `proved_smooth_number_tail_input : SmoothNumberTailInput`
6. `proved_oai007_input : OpenAI007WordwiseTraceAndCutInput` (G1 + G2 + G3)
7. `proved_mrt_short_exp_input : MRTShortExponentialInput`
8. `proved_coleman_vk_input : ColemanVKPrimeSumInput`
-/

namespace AllScalesEPSElliott.Community

noncomputable section

/-- Unconditional pure-Mathlib discharge of `ModFiveThetaInput` (PNT mod 5). -/
theorem proved_mod_five_theta_input : ModFiveThetaInput :=
  AntBridge.modFiveThetaInput_proved

/-- Unconditional pure-Mathlib discharge of `ClassicalPNTPrimeSumInput`. -/
theorem proved_classical_pnt_prime_sum_input : ClassicalPNTPrimeSumInput :=
  classical_pnt_prime_sum_of_mod_five proved_mod_five_theta_input

/-- Unconditional pure-Mathlib discharge of `ColemanVKPrimeSumInput`. -/
theorem proved_coleman_vk_input : ColemanVKPrimeSumInput :=
  AntBridge.colemanVKPrimeSumInput_proved

end
end AllScalesEPSElliott.Community
