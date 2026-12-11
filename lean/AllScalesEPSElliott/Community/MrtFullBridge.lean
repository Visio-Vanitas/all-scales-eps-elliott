import AllScalesEPSElliott.Community.HarvestGlue
import Conjectures.Erdos.EpsMrtShortExponential

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Complete unconditional pure-Mathlib discharge of `MRTShortExponentialInput` (Matomäki–Radziwiłł–Tao
2015 / `arXiv:1503.05121v3`, Theorem 1.7), built directly on the Apache-2.0 community proof
`Conjectures.Erdos.EpsMrtShortExponential` from `CGandGameEngineLearner/goldbach-proofs`
(commit `d8ad9df36`, zero GRH, zero custom axioms).
-/

namespace AllScalesEPSElliott.Community

noncomputable section

/-- Pure-Mathlib proof of `CommunityMRTShortExpStmt` (MRT 2015 Theorem 1.7). -/
theorem proved_mrt_short_exp_stmt : CommunityMRTShortExpStmt :=
  Conjectures.Erdos.EpsMrtShortExponential

/-- Complete unconditional pure-Mathlib discharge of `MRTShortExponentialInput`. -/
theorem proved_mrt_short_exp_input : MRTShortExponentialInput :=
  mrtShortExponentialInput_of_community proved_mrt_short_exp_stmt

end
end AllScalesEPSElliott.Community
