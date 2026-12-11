import AllScalesEPSElliott.Community.Oai007CutAndSiteBridge
import Conjectures.Erdos.EpsOai007WordwiseTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Complete unconditional pure-Mathlib discharge of `OpenAI007WordwiseTraceAndCutInput` (all three
components G1, G2, and G3), built directly on the Apache-2.0 community proofs
`Conjectures.Erdos.EpsOai007WordwiseTrace`, `Conjectures.Erdos.EpsOai007DeletedEnvelope`, and
`Conjectures.Erdos.EpsOai007TruncatedSiteWeight` from `CGandGameEngineLearner/goldbach-proofs`
(commit `d8ad9df36`, zero GRH, zero custom axioms).
-/

namespace AllScalesEPSElliott.Community

noncomputable section

/-- Pure-Mathlib proof of the unphased nonbacktracking wordwise trace moment (G1). -/
theorem proved_oai007_wordwise_trace : CommunityOAI007WordwiseTraceStmt :=
  Conjectures.Erdos.EpsOai007WordwiseTrace

/-- Complete unconditional pure-Mathlib discharge of `OpenAI007WordwiseTraceAndCutInput`
(G1 + G2 + G3). -/
theorem proved_oai007_input : OpenAI007WordwiseTraceAndCutInput :=
  oai007Input_of_wordwiseTrace proved_oai007_wordwise_trace

end
end AllScalesEPSElliott.Community
