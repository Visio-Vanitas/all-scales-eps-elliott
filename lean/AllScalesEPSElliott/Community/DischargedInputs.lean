import AllScalesEPSElliott.Community.MertensBridge
import AllScalesEPSElliott.Community.ClassicalPNTPrimeSumProof
import AllScalesEPSElliott.Community.FundamentalSieveBridge
import AllScalesEPSElliott.Community.SmoothNumberTailProof
import AllScalesEPSElliott.Community.Oai007CutAndSiteBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Central re-export of all unconditionally discharged pure-Mathlib literature interfaces:
1. `proved_mertens_input : MertensInput`
2. `classical_pnt_prime_sum_of_mod_five : ModFiveThetaInput → ClassicalPNTPrimeSumInput`
3. `proved_fundamental_sieve_input : FundamentalSieveLemmaInput`
4. `proved_smooth_number_tail_input : SmoothNumberTailInput`
5. `proved_oai007_deleted_envelope : Community.CommunityOAI007DeletedEnvelopeStmt` (G2)
6. `proved_oai007_truncated_site_weight : Community.CommunityOAI007TruncatedSiteWeightStmt` (G3)
7. `Community.oai007Input_of_wordwiseTrace : Community.CommunityOAI007WordwiseTraceStmt → OpenAI007WordwiseTraceAndCutInput`

With these discharges verified in pure Mathlib (0 GRH, 0 custom axioms), Stage 2 depends on only
3 remaining external inputs (`ModFiveThetaInput`, `MRTShortExponentialInput`, and G1 wordwise trace)
and Stage 1 + all two-point applications depend on only 4 (adding `ColemanVKPrimeSumInput`).
-/
