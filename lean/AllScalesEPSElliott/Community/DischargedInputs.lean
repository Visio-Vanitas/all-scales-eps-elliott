import AllScalesEPSElliott.Community.MertensBridge
import AllScalesEPSElliott.Community.ClassicalPNTPrimeSumProof
import AllScalesEPSElliott.Community.FundamentalSieveBridge
import AllScalesEPSElliott.Community.SmoothNumberTailProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Central re-export of the 4 unconditionally discharged literature interfaces:
1. `proved_mertens_input : MertensInput`
2. `classical_pnt_prime_sum_of_mod_five : ModFiveThetaInput → ClassicalPNTPrimeSumInput`
3. `proved_fundamental_sieve_input : FundamentalSieveLemmaInput`
4. `proved_smooth_number_tail_input : SmoothNumberTailInput`

With these 4 interfaces discharged unconditionally, Stage 2 depends on only 3 external
inputs (`ModFiveThetaInput`, `MRTShortExponentialInput`, `OpenAI007WordwiseTraceAndCutInput`)
and Stage 1 + Liouville/Möbius corollaries depend on only 4 (adding `ColemanVKPrimeSumInput`).
-/
