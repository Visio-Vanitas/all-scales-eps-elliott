import AllScalesEPSElliott.LowFrequency.TauArithmeticPhase
import AllScalesEPSElliott.Assembly.FourierAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap

noncomputable section

private def classLaw (I : Finset ℕ) (v : ℕ → ℤ) : Measure ℤ := ∑ n ∈ I, Measure.dirac (v n)

private instance {I : Finset ℕ} {v : ℕ → ℤ} : IsFiniteMeasure (classLaw I v) := by
  unfold classLaw; infer_instance

private theorem class_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (I : Finset ℕ) (v : ℕ → ℤ) (G : ℤ → E) :
    (∫ x, G x ∂classLaw I v) = ∑ n ∈ I,G (v n) := by
  rw [classLaw, integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac]

private theorem class_char (I : Finset ℕ) (v : ℕ → ℤ) (a : ℝ) :
    charFun ((classLaw I v).map ((↑):ℤ → ℝ)) (2*π*a) = ∑ n ∈ I, additiveChar a (v n) := by
  rw [charFun_apply_real,integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    class_integral]
  apply sum_congr rfl
  intro n _
  simp [additiveChar]

private theorem scalar_char_sub (a : ℝ) (x y : ℤ) :
    additiveChar a (x-y) = additiveChar a (-y) * additiveChar a x := by
  simp only [additiveChar, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Fourier unsmoothing after adding the separate smooth classes into a single
empirical law, each translated by its own target. -/
theorem tau_classes_unsmoothing (η : 𝓢(ℝ,ℂ)) (heven : Function.Even (η : ℝ → ℂ))
    (hone : ∀ y : ℝ, |y| ≤ 1 → η y = 1) (hoff : ∀ y : ℝ, 2 < |y| → η y = 0)
    {N w : ℕ} {R H E : ℝ} (hN : 0 < N) (hR : 4 < R) (hE : 0 ≤ E)
    (hAP : tauProgressionEstimate N w R E) :
    let S := tauOddRetained w (exp R) H
    ‖((tauClassStarts N w (exp R) H).card:ℂ) -
      ∑ n ∈ Ico N (2*N), tauClassTest w S
        (fun j k => smoothingKernel η R ((k:ℝ)-tauClassShift j)) n (tauRoughDifference w n)‖ ≤
        (1+SchwartzMap.seminorm ℝ 0 0 η)*((exp R)^2*H^2*E) := by
  intro S
  let I := Ico N (2*N)
  let p := dyadicSmoothPair w
  let A := I.filter (fun n => p n ∈ S)
  let v (n : ℕ) := tauRoughDifference w n - tauClassShift (p n)
  let M := classLaw A v
  have mass : M.real {0} = (tauClassStarts N w (exp R) H).card := by
    rw [← integral_indicator_one (measurableSet_singleton 0),class_integral]
    simp only [Set.indicator,Set.mem_singleton_iff, Pi.one_apply,sum_boole]
    apply congrArg ((↑) : ℕ → ℝ)
    apply congrArg Finset.card
    ext n
    change (n ∈ A.filter (fun n => v n = 0)) ↔ n ∈ I.filter (fun n =>
      p n ∈ tauClasses (exp R) H ∧ tauRoughDifference w n = tauClassShift (p n))
    simp only [A,v,mem_filter,sub_eq_zero]
    constructor
    · rintro ⟨⟨hi,ha⟩,hv⟩
      exact ⟨hi,(dyadicSmoothPair_mem_tauOddRetained (hN.trans_le (mem_Ico.mp hi).1) ..).mp ha,hv⟩
    · rintro ⟨hi,ha,hv⟩
      exact ⟨⟨hi,(dyadicSmoothPair_mem_tauOddRetained (hN.trans_le (mem_Ico.mp hi).1) ..).mpr ha⟩,hv⟩
  have hsm : smoothedPointMass M η R 0 = ∑ n ∈ I, tauClassTest w S
      (fun j k => smoothingKernel η R ((k:ℝ)-tauClassShift j)) n (tauRoughDifference w n) := by
    rw [← integral_smoothingKernel_eq M η (by linarith) 0,class_integral]
    simp [A,v,tauClassTest,p,sum_filter]
  have hchar (a : ℝ) (ha : 1/R ≤ |a|) (ha' : |a| ≤ 1/2) :
      ‖charFun (M.map ((↑) : ℤ → ℝ)) (2*π*a)‖ ≤ (exp R)^2*H^2*E := by
    rw [class_char]
    let t (j : ℕ × ℕ) (n : ℕ) := if p n = j then additiveChar a (tauRoughDifference w n) else 0
    have heq : (∑ n ∈ A, additiveChar a (v n)) =
        ∑ j ∈ S, additiveChar a (-tauClassShift j) * ∑ n ∈ I, t j n := by
      simp only [mul_sum, sum_filter, A]
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      dsimp only [t]
      simp only [mul_ite,mul_zero, sum_ite_eq, v, scalar_char_sub]
    rw [heq]
    have hc := tau_odd_retained_card w (exp R) H
    have hS : (S.card:ℝ) ≤ (exp R)^2 := by
      exact (by exact_mod_cast hc : (S.card:ℝ) ≤ (⌊exp R⌋₊:ℝ)^2).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos _).le) _)
    apply (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => H^2*E) ?_).trans ?_)
    · intro j hj
      rw [norm_mul, show ‖additiveChar a (-tauClassShift j)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
        one_mul]
      exact tau_retained_phase_correlation hN hE hAP ha ha' hj
    · simpa [mul_assoc] using mul_le_mul_of_nonneg_right hS (mul_nonneg (sq_nonneg H) hE)
  have hk := point_mass_unsmoothing M η heven hone hoff hR (by positivity) hchar 0
  rw [mass,hsm,Complex.ofReal_natCast] at hk
  exact hk

/-- The class and divisor costs in the high-frequency sum fit inside the
square-root-exponential saving at all sufficiently large scales. -/
theorem tau_high_frequency_budget {c : ℝ} (hc : 0 < c) :
    ∀ᶠ U : ℝ in atTop,
      let R := U^(1/4:ℝ)
      (exp R)^2*U^2*exp (-c*sqrt U) ≤ 1/U^(5/8:ℝ) := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually_ge_atTop (3/c),
    ht.eventually ((tendsto_exp_mul_div_rpow_atTop 11 1 one_pos).eventually_ge_atTop 1)]
    with U hU hR he R
  have hu := zero_lt_one.trans_le hU
  have hp : 0 < R := rpow_pos_of_pos hu _
  have h1 : 1 ≤ R := one_le_rpow hU (by norm_num)
  have hr2 : sqrt U = R^2 := by rw [sqrt_eq_rpow, ← rpow_mul_natCast hu.le]; norm_num
  have hr4 : U = R^4 := by rw [← rpow_mul_natCast hu.le]; norm_num
  have hQ : U^(5/8:ℝ) ≤ R^3 := by
    rw [← rpow_mul_natCast hu.le]; exact rpow_le_rpow_of_exponent_le hU (by norm_num)
  change 3/c ≤ R at hR
  rw [div_le_iff₀ hc] at hR
  change 1 ≤ exp (1*R)/R^(11:ℝ) at he
  rw [one_mul,rpow_ofNat,le_div_iff₀ (pow_pos hp _),one_mul] at he
  have he' : exp (2*R-c*sqrt U) ≤ exp (-R) := by
    rw [exp_le_exp,hr2]
    nlinarith only [mul_le_mul_of_nonneg_right hR hp.le]
  rw [le_div_iff₀ (rpow_pos_of_pos hu _),← exp_nat_mul, mul_right_comm _ (U^2),
    ← exp_add]
  change exp (2*R + -c*sqrt U)*U^2*U^(5/8:ℝ) ≤ 1
  calc
    _ ≤ exp (-R)*(R^4)^2*R^3 := by
      rw [← hr4]; exact mul_le_mul (mul_le_mul_of_nonneg_right (by simpa [sub_eq_add_neg] using he')
        (sq_nonneg U)) hQ (rpow_nonneg hu.le _) (by positivity)
    _ = (exp R)⁻¹*R^11 := by rw [exp_neg]; ring
    _ ≤ 1 := by simpa [inv_mul_eq_div] using (div_le_one (exp_pos R)).mpr he

end
end AllScalesEPSElliott
