import AllScalesEPSElliott

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! The named conclusions below are also required to resolve individually.
The module scan checks every imported, nonprivate theorem of the library,
including projection, equation, and generated helper theorems. -/

#print axioms AllScalesEPSElliott.all_scales_eps_bigOmega
#print axioms AllScalesEPSElliott.all_scales_eps_omega
#print axioms AllScalesEPSElliott.all_scales_eps_tau
#print axioms AllScalesEPSElliott.all_scales_llt_bigOmega_and_omega
#print axioms AllScalesEPSElliott.uniform_quantitative_binary_elliott_normalized
#print axioms AllScalesEPSElliott.uniform_quantitative_binary_elliott_unnormalized
#print axioms AllScalesEPSElliott.fixed_h_l_quantitative_binary_elliott
#print axioms AllScalesEPSElliott.uniform_quantitative_inverse_theorem
#print axioms AllScalesEPSElliott.moving_liouville_mobius_vs_arbitrary_multiplicative
#print axioms AllScalesEPSElliott.dyadic_and_near_full_interval_elliott
#print axioms AllScalesEPSElliott.superpolynomial_rough_binary_elliott
#print axioms AllScalesEPSElliott.superpolynomial_rough_liouville_mobius_vs_arbitrary_multiplicative
#print axioms AllScalesEPSElliott.stage1_high_frequency_from_stage2
#print axioms AllScalesEPSElliott.proved_mertens_input
#print axioms AllScalesEPSElliott.classical_pnt_prime_sum_of_mod_five
#print axioms AllScalesEPSElliott.proved_fundamental_sieve_input
#print axioms AllScalesEPSElliott.proved_smooth_number_tail_input
#print axioms AllScalesEPSElliott.Community.proved_mod_five_theta_input
#print axioms AllScalesEPSElliott.Community.proved_classical_pnt_prime_sum_input
#print axioms AllScalesEPSElliott.Community.proved_coleman_vk_input
#print axioms AllScalesEPSElliott.Community.proved_oai007_truncated_site_weight
#print axioms AllScalesEPSElliott.Community.proved_oai007_deleted_envelope
#print axioms AllScalesEPSElliott.Community.proved_oai007_wordwise_trace
#print axioms AllScalesEPSElliott.Community.proved_oai007_input
#print axioms AllScalesEPSElliott.Community.proved_mrt_short_exp_stmt
#print axioms AllScalesEPSElliott.Community.proved_mrt_short_exp_input
#print axioms AllScalesEPSElliott.unconditional_binary_elliott_joint
#print axioms AllScalesEPSElliott.unconditional_binary_elliott_symmetric
#print axioms AllScalesEPSElliott.unconditional_quantitative_inverse
#print axioms AllScalesEPSElliott.unconditional_closed_interval_elliott
#print axioms AllScalesEPSElliott.unconditional_closed_interval_elliott_symmetric
#print axioms AllScalesEPSElliott.unconditional_superpolynomial_rough_binary_elliott
#print axioms AllScalesEPSElliott.unconditional_moving_liouville_mobius
#print axioms AllScalesEPSElliott.unconditional_superpolynomial_rough_liouville_mobius
#print axioms AllScalesEPSElliott.unconditional_all_scales_llt_bigOmega_and_omega
#print axioms AllScalesEPSElliott.unconditional_all_scales_eps_bigOmega
#print axioms AllScalesEPSElliott.unconditional_all_scales_eps_omega
#print axioms AllScalesEPSElliott.unconditional_all_scales_eps_tau
#print axioms AllScalesEPSElliott.unconditional_joint_mod_q_equidistribution
#print axioms AllScalesEPSElliott.unconditional_prime_count_mod_q
#print axioms AllScalesEPSElliott.unconditional_liouville_sign_patterns
#print axioms AllScalesEPSElliott.unconditional_mobius_sign_patterns
#print axioms AllScalesEPSElliott.unconditional_all_scales_eps_piltz_divisor
#print axioms AllScalesEPSElliott.unconditional_all_scales_shifted_ap_piltz_divisor
#print axioms AllScalesEPSElliott.unconditional_moving_shift_omega_llt
#print axioms AllScalesEPSElliott.unconditional_shifted_ap_bigOmega_llt
#print axioms AllScalesEPSElliott.unconditional_2d_joint_llt
#print axioms AllScalesEPSElliott.Community.harvest_binary_elliott_joint
#print axioms AllScalesEPSElliott.Community.harvest_superpolynomial_rough_liouville_mobius
#print axioms AllScalesEPSElliott.Community.harvest_all_scales_eps_bigOmega
#print axioms AllScalesEPSElliott.Community.harvest_all_scales_eps_omega
#print axioms AllScalesEPSElliott.Community.harvest_all_scales_eps_tau
#print axioms AllScalesEPSElliott.uniform_quantitative_binary_elliott_symmetric
#print axioms AllScalesEPSElliott.dyadic_and_near_full_interval_elliott_symmetric
#print axioms AllScalesEPSElliott.all_scales_joint_mod_q_equidistribution
#print axioms AllScalesEPSElliott.all_scales_prime_count_mod_q
#print axioms AllScalesEPSElliott.all_scales_liouville_sign_patterns
#print axioms AllScalesEPSElliott.all_scales_mobius_sign_patterns
#print axioms AllScalesEPSElliott.all_scales_eps_piltz_divisor
#print axioms AllScalesEPSElliott.all_scales_shifted_ap_piltz_divisor
#print axioms AllScalesEPSElliott.all_scales_moving_shift_omega_llt
#print axioms AllScalesEPSElliott.all_scales_shifted_ap_bigOmega_llt
#print axioms AllScalesEPSElliott.all_scales_2d_joint_llt
#print axioms AllScalesEPSElliott.Community.harvest_binary_elliott_symmetric
#print axioms AllScalesEPSElliott.Community.harvest_closed_interval_elliott_symmetric
#print axioms AllScalesEPSElliott.Community.harvest_joint_mod_q_equidistribution
#print axioms AllScalesEPSElliott.Community.harvest_prime_count_mod_q
#print axioms AllScalesEPSElliott.Community.harvest_liouville_sign_patterns
#print axioms AllScalesEPSElliott.Community.harvest_mobius_sign_patterns
#print axioms AllScalesEPSElliott.Community.harvest_all_scales_eps_piltz_divisor
#print axioms AllScalesEPSElliott.Community.harvest_all_scales_shifted_ap_piltz_divisor
#print axioms AllScalesEPSElliott.Community.harvest_moving_shift_omega_llt
#print axioms AllScalesEPSElliott.Community.harvest_shifted_ap_bigOmega_llt
#print axioms AllScalesEPSElliott.Community.harvest_2d_joint_llt
#print axioms AllScalesEPSElliott.legendre_complete_shifted_sum_neg_one
#print axioms AllScalesEPSElliott.primorial_no_loss_ap_counterexample
#print axioms AllScalesEPSElliott.dead_band_kills_all_band_mass
#print axioms AllScalesEPSElliott.p_div_h_path_return_counterexample
#print axioms AllScalesEPSElliott.unrestricted_h_crt_counterexample

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Std.HashSet Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`AllScalesEPSElliott).isPrefixOf mod do continue
    for info in data.constants do
      if info matches .thmInfo _ then
        unless isPrivateName info.name do
          names := names.insert info.name
  if names.isEmpty then throwError "No project theorems were imported."
  for name in names.toArray.qsort Name.lt do
    let deps ← collectAxioms name
    unless deps.all allowed.contains do
      throwError "{name} has an unapproved logical dependency in {deps}"
    elabCommand (← `(#print axioms $(mkIdent name)))
  logInfo m!"Verified the allowed dependencies of {names.size} distinct public kernel theorems."
