import AllScalesEPSElliott.LowFrequency.SmoothPairAggregation
import AllScalesEPSElliott.LowFrequency.PrimeModelScales

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Filter Real

noncomputable section

/-- Numerical consequences of the Stage 1 choices, uniform when the two double logarithms
differ by at most two. The integer cutoff agrees with the floor of the model cutoff. -/
theorem smoothPair_stage_scales :
    ∀ᶠ U : ℝ in atTop, ∀ x : ℝ, 1 < x → |log (log x)-U| ≤ 2 →
      let v := U^(1/16:ℝ)
      let Z := lowPrimeCutoff x U
      8 ≤ v ∧ v ≤ log x/4 ∧ 2 ≤ ⌊Z⌋₊ ∧ Z = x^(1/v^2:ℝ) ∧
      Z ≤ x^(1/v:ℝ) ∧ x^(1/v:ℝ) ≤ x ∧ v*log Z = log (x^(1/v:ℝ)) := by
  filter_upwards [eventually_ge_atTop (16:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).eventually_ge_atTop 8] with U hU hv
  intro x hx hdist
  let v := U^(1/16:ℝ)
  have hU0 : 0 < U := by linarith only [hU]
  have hU1 : 1 ≤ U := by linarith only [hU]
  have hx0 := zero_lt_one.trans hx
  have hlx := log_pos hx
  have hv0 : 0 < v := by dsimp [v]; positivity
  have hv1 : 1 ≤ v := by change 8 ≤ v at hv; linarith only [hv]
  have hvle : v ≤ U := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num : (1/16:ℝ) ≤ 1)
  have hvsq : v^2 = U^(1/8:ℝ) := by
    rw [show v^2 = U^((1/16:ℝ)*(2:ℕ)) by exact (Real.rpow_mul_natCast hU0.le _ _).symm]
    norm_num
  have hvsle : v^2 ≤ U := by
    rw [hvsq]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num : (1/8:ℝ) ≤ 1)
  have hlog : 4*U ≤ log x := by
    have H := (abs_le.mp hdist).1
    have h1 := Real.exp_le_exp.mpr (show U-2 ≤ log (log x) by linarith only [H])
    rw [Real.exp_log hlx] at h1
    have h2 := Real.pow_div_factorial_le_exp (U-2) (by linarith only [hU]) 2
    norm_num at h2
    nlinarith only [h1,h2,hU,sq_nonneg (U-16)]
  have hZ : lowPrimeCutoff x U = x^(1/v^2:ℝ) := by
    rw [lowPrimeCutoff, hvsq, Real.rpow_neg hU0.le]
    simp only [one_div]
  have hbig : 2 ≤ lowPrimeCutoff x U := by
    rw [hZ, ← Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hx0 _),Real.log_rpow hx0]
    rw [one_div_mul_eq_div,le_div_iff₀ (sq_pos_of_pos hv0)]
    have hln : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hmul := mul_le_mul_of_nonneg_right hln (sq_nonneg v)
    linarith only [hmul,hvsle,hlog,hU0]
  have hh : 1/v^2 ≤ 1/v :=
    one_div_le_one_div_of_le hv0 (by nlinarith only [hv1,sq_nonneg (v-1)])
  dsimp only
  refine ⟨hv,by linarith only [hlog,hvle], Nat.le_floor (by exact_mod_cast hbig),
    hZ, ?_, ?_, ?_⟩
  · rw [hZ]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hh
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le
      (one_div_le_one_div_of_le zero_lt_one hv1 |>.trans_eq (one_div_one))
  · rw [hZ, Real.log_rpow hx0,Real.log_rpow hx0]
    change v * (1 / v^2 * log x) = 1/v * log x
    field_simp

theorem smoothPairSieve_stage_l1 (input : FundamentalSieveLemmaInput) :
    ∃ K > (0:ℝ), ∀ᶠ U : ℝ in atTop, ∀ N : ℕ, 1 < N → |log (log N)-U| ≤ 2 →
      let v := U^(1/16:ℝ)
      let z := ⌊lowPrimeCutoff N U⌋₊
      ∀ S : Finset (ℕ × ℕ), (∀ j ∈ S, admissibleSmoothPair z j ∧
        (j.1:ℝ) ≤ N^(1/v:ℝ) ∧ (j.2:ℝ) ≤ N^(1/v:ℝ)) →
      (∑ j ∈ S, |(smoothPairDyadicCount N z j:ℝ)-N*smoothPairModelMass z j|) ≤
        K*N*exp (-v) := by
  obtain ⟨K,hK,he⟩ := smoothPairSieve_truncated_l1 input
  refine ⟨K,hK,smoothPair_stage_scales.mono ?_⟩
  intro U hscale N hN hd
  have hx : 1 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨h8,hv,hz,hZ,_⟩ := hscale N hx hd
  exact he h8 hv hz ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_eq hZ)

end
end AllScalesEPSElliott
