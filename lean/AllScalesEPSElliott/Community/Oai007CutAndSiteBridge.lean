import AllScalesEPSElliott.Community.HarvestGlue
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007TruncatedSiteWeight
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Unconditional pure-Mathlib discharge of the deleted-edge envelope bound (G2) and truncated
site-weight mean bound (G3) inside `OpenAI007WordwiseTraceAndCutInput`, built directly on the
Apache-2.0 community proofs `Conjectures.Erdos.EpsOai007DeletedEnvelope` and
`Conjectures.Erdos.EpsOai007TruncatedSiteWeight` from `CGandGameEngineLearner/goldbach-proofs`
(commit `22b6047970b32bf741b4381b3250bb02f847ca40`).

With G2 and G3 discharged unconditionally in Lean 4, `OpenAI007WordwiseTraceAndCutInput` now
reduces in one line (`oai007Input_of_wordwiseTrace`) solely to the wordwise trace moment (G1).
-/

namespace AllScalesEPSElliott.Community

noncomputable section

/-- Pure-Mathlib proof of the truncated site-weight mean bound (G3). -/
theorem proved_oai007_truncated_site_weight : CommunityOAI007TruncatedSiteWeightStmt :=
  Conjectures.Erdos.EpsOai007TruncatedSiteWeight

/-- Pure-Mathlib proof of the uniform unphased deleted-edge envelope bound (G2). -/
theorem proved_oai007_deleted_envelope : CommunityOAI007DeletedEnvelopeStmt :=
  Conjectures.Erdos.EpsOai007DeletedEnvelope

/-- Reduction of `OpenAI007WordwiseTraceAndCutInput` solely to the wordwise trace moment (G1),
with both the deleted-edge envelope (G2) and truncated site-weight mean (G3) unconditionally
discharged in pure Mathlib. -/
theorem oai007Input_of_wordwiseTrace
    (hTrace : CommunityOAI007WordwiseTraceStmt) :
    OpenAI007WordwiseTraceAndCutInput :=
  oai007Input_of_community hTrace proved_oai007_deleted_envelope proved_oai007_truncated_site_weight

end
end AllScalesEPSElliott.Community
