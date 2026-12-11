import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Conjectures.Erdos.EpsMrtShortExponential.P011
import Conjectures.Erdos.EpsMrtShortExponential.P012
import Conjectures.Erdos.EpsMrtShortExponential.P013
import Conjectures.Erdos.EpsMrtShortExponential.P030
import Conjectures.Erdos.EpsMrtShortExponential.P034
import Conjectures.Erdos.EpsMrtShortExponential.P035

section U36_0
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Set

lemma mrt_short_kernel_continuous (T : ℝ) : Continuous (mrtShortKernel T) := by
  exact continuous_const.min (continuous_const.div
    (continuous_const.add (continuous_id.pow 2)) (fun t => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t))))

lemma mrt_bounded_square_tail_integrable (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {C R : ℝ} (hC : ∀ t, F t ≤ C) (hR : 0 < R) :
    IntegrableOn (fun t => (F t+F (-t))/t^2) (Ioi R) := by
  have hi : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Ioi R) := by
    apply (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hR).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    rw [Real.rpow_neg (hR.trans ht).le, Real.rpow_two]
  have hm : Measurable (fun t : ℝ => (F t+F (-t))/t^2) := by fun_prop
  apply (hi.const_mul (2*C)).mono' hm.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (add_nonneg (hFn _) (hFn _))
    (sq_nonneg _))]
  calc
    _ ≤ (2*C)/t^2 := div_le_div_of_nonneg_right (by linarith [hC t, hC (-t)])
      (sq_nonneg _)
    _ = _ := by ring

lemma mrt_bounded_kernel_integrable (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {C : ℝ} (hC : ∀ t, F t ≤ C) (T : ℝ) :
    Integrable (fun t => mrtShortKernel T t * F t) := by
  apply (integrable_inv_one_add_sq.const_mul (T^2*C)).mono'
    ((mrt_short_kernel_continuous T).mul hF).aestronglyMeasurable
  filter_upwards with t
  have hk : 0 ≤ mrtShortKernel T t := le_min (by norm_num) (by positivity)
  change ‖mrtShortKernel T t * F t‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (hFn t))]
  calc
    _ ≤ (T^2/(1+t^2))*C := mul_le_mul (min_le_right _ _) (hC t) (hFn t)
      (by positivity)
    _ = _ := by ring

lemma mrt_integral_symmetric_halves (G : ℝ → ℝ) (hG : Integrable G) :
    (∫ t : ℝ, G t) = ∫ t in Ioi (0:ℝ), G t+G (-t) := by
  have hGn : Integrable (fun t => G (-t)) := hG.comp_neg
  rw [integral_add hG.integrableOn hGn.integrableOn,
    integral_comp_neg_Ioi, neg_zero]
  exact (intervalIntegral.integral_Iic_add_Ioi hG.integrableOn hG.integrableOn).symm.trans
    (add_comm _ _)

theorem mrt_short_kernel_finite_height (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {C N T ε A : ℝ} (hC : ∀ t, F t ≤ C)
    (hN : 0 < N) (hT : 0 < T) (hTN : T ≤ N) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hsmall : ∀ v, T ≤ v → v ≤ N →
      (∫ t in -v..v, F t) ≤ ε*(v/N+1))
    (hglobal : ∀ v, N ≤ v → (∫ t in -v..v, F t) ≤ A*(v/N+1)) :
    (∫ t : ℝ, mrtShortKernel T t * F t) ≤ 10*ε+4*A*(T/N)^2 := by
  let G : ℝ → ℝ := fun t => mrtShortKernel T t * (F t+F (-t))
  have hKi := mrt_bounded_kernel_integrable F hF hFn hC T
  have hGi : Integrable G := by
    have he : G = fun t => mrtShortKernel T t*F t +
        (fun t => mrtShortKernel T t*F t) (-t) := by
      funext t
      simp only [G, mrtShortKernel, neg_sq]
      ring
    rw [he]
    exact hKi.add hKi.comp_neg
  have hGe : (∫ t : ℝ, mrtShortKernel T t * F t) = ∫ t in Ioi (0:ℝ), G t := by
    rw [mrt_integral_symmetric_halves _ hKi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [G, mrtShortKernel, neg_sq]
    ring
  have hGcont : Continuous G := (mrt_short_kernel_continuous T).mul
    (hF.add (hF.comp continuous_neg))
  have hlow : (∫ t in (0:ℝ)..T, G t) ≤ 2*ε := by
    have hfi : IntervalIntegrable (fun t => F t+F (-t)) volume 0 T :=
      (hF.add (hF.comp continuous_neg)).intervalIntegrable _ _
    have hm := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (hGcont.intervalIntegrable _ _) hfi
      (fun t _ => mul_le_of_le_one_left (add_nonneg (hFn _) (hFn _)) (min_le_left _ _))
    rw [mrt_symmetric_prefix F hF T] at hm
    apply hm.trans ((hsmall T le_rfl hTN).trans _)
    have hdiv : T/N ≤ 1 := (div_le_one hN).mpr hTN
    nlinarith
  have hmid : (∫ t in T..N, G t) ≤ 8*ε := by
    have hratio := mrt_frequency_tail_finite F hF hFn hT le_rfl hTN
      (mul_nonneg hε (by positivity : 0 ≤ T/N+1)) (fun v hv hvN => by
        apply (hsmall v hv hvN).trans
        have hvT : 1 ≤ v/T := (le_div_iff₀ hT).mpr (by simpa using hv)
        have he : (T/N+1)*(v/T+1)-(v/N+1) = T/N+v/T := by field_simp; ring
        calc
          ε*(v/N+1) ≤ ε*((T/N+1)*(v/T+1)) := by
            apply mul_le_mul_of_nonneg_left _ hε
            nlinarith [div_nonneg hT.le hN.le]
          _ = _ := by ring)
    have hct : ContinuousOn (fun t => (F t+F (-t))/t^2) (uIcc T N) := by
      apply (hF.add (hF.comp continuous_neg)).continuousOn.div
        (continuous_id.pow 2).continuousOn
      intro t ht
      rw [uIcc_of_le hTN] at ht
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hT ht.1))
    have hwi : IntervalIntegrable (fun t => T^2*((F t+F (-t))/t^2)) volume T N :=
      (hct.const_mul (T^2)).intervalIntegrable
    have hm := intervalIntegral.integral_mono_on (μ := volume) hTN
      (hGcont.intervalIntegrable _ _) hwi (fun t ht => by
          have ht0 := hT.trans_le ht.1
          have hk : mrtShortKernel T t ≤ T^2/t^2 :=
            (min_le_right _ _).trans (div_le_div_of_nonneg_left (sq_nonneg T)
              (sq_pos_of_pos ht0) (by linarith))
          calc
            G t ≤ (T^2/t^2)*(F t+F (-t)) :=
              mul_le_mul_of_nonneg_right hk (add_nonneg (hFn t) (hFn (-t)))
            _ = _ := by ring)
    rw [intervalIntegral.integral_const_mul] at hm
    have hdiv : T/N ≤ 1 := (div_le_one hN).mpr hTN
    calc
      _ ≤ T^2*(4*(ε*(T/N+1))/(T*T)) := hm.trans
        (mul_le_mul_of_nonneg_left hratio (sq_nonneg _))
      _ = 4*ε*(T/N+1) := by field_simp
      _ ≤ _ := by nlinarith
  have htaili := mrt_bounded_square_tail_integrable F hF hFn hC hN
  have htail := mrt_frequency_tail_infinite F hF hFn hN le_rfl hA hglobal htaili
  have hhigh : (∫ t in Ioi N, G t) ≤ 4*A*(T/N)^2 := by
    have hm := setIntegral_mono_on hGi.integrableOn (htaili.const_mul (T^2))
      measurableSet_Ioi (fun t ht => by
        have ht0 := hN.trans ht
        have hk : mrtShortKernel T t ≤ T^2/t^2 :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_left (sq_nonneg T)
            (sq_pos_of_pos ht0) (by linarith))
        calc
          G t ≤ (T^2/t^2)*(F t+F (-t)) :=
            mul_le_mul_of_nonneg_right hk (add_nonneg (hFn t) (hFn (-t)))
          _ = _ := by ring)
    rw [integral_const_mul] at hm
    calc
      _ ≤ T^2*(4*A/(N*N)) := hm.trans (mul_le_mul_of_nonneg_left htail (sq_nonneg _))
      _ = _ := by ring
  rw [hGe, ← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := N)
    hGi.integrableOn hGi.integrableOn,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hGcont.intervalIntegrable 0 T) (hGcont.intervalIntegrable T N)]
  linarith

theorem mrt_dyadic_kernel_finite_height (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Finset.Ioc N (2*N), ‖b n‖ ≤ 1)
    {T ε : ℝ} (hT : 0 < T) (hTN : T ≤ N) (hε : 0 ≤ ε)
    (hsmall : ∀ v, T ≤ v → v ≤ N →
      (∫ t in -v..v, ‖mrtDyadicPolynomial b N t‖^2) ≤ ε*(v/N+1)) :
    (∫ t : ℝ, mrtShortKernel T t * ‖mrtDyadicPolynomial b N t‖^2) ≤
      10*ε+64*Real.exp 1*(T/N)^2 := by
  let C : ℝ := (∑ n ∈ Finset.Ioc N (2*N), ‖b n‖*Real.exp (-Real.log (n:ℝ)))^2
  have he (t : ℝ) : mrtLogDirichlet (Finset.Ioc N (2*N)) b t =
      mrtDyadicPolynomial b N t :=
    mrt_log_dirichlet_polynomial _ (fun n hn =>
      lt_trans hN (Finset.mem_Ioc.mp hn).1) b t
  have hFc : Continuous (fun t => ‖mrtDyadicPolynomial b N t‖^2) :=
    (mrtExponentialPolynomial_continuous _ _ _).norm.pow 2
  have hbound (t : ℝ) : ‖mrtDyadicPolynomial b N t‖^2 ≤ C := by
    rw [← he]
    exact pow_le_pow_left₀ (norm_nonneg _) (mrt_log_dirichlet_norm _ _ t) 2
  have hm := mrt_short_kernel_finite_height _ hFc (fun _ => sq_nonneg _)
    hbound (by exact_mod_cast hN) hT hTN hε
    (by positivity : 0 ≤ 16*Real.exp 1) hsmall (fun v hv =>
      mrt_dyadic_mean_square b hN hb (lt_of_lt_of_le (by exact_mod_cast hN) hv))
  simpa only [show (4:ℝ)*(16*Real.exp 1) = 64*Real.exp 1 by ring] using hm

end TwoPointCorrelations

end OAI
end U36_0

section U36_1
namespace OAI

namespace J970

section

open scoped ComplexConjugate
namespace ErdosComplexCurveFactors
open ErdosCriticalGeometry

noncomputable def realCoefficients (F : MV ℂ) : MV ℝ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange Complex.re (by simp) (AddMonoidAlgebra.coeff F))

theorem coeff_realCoefficients (F : MV ℂ) (m : Fin 2 →₀ ℕ) :
    (realCoefficients F).coeff m = (F.coeff m).re := rfl

theorem complexify_realCoefficients (F : MV ℂ) (hF : conjugate F = F) :
    complexify (realCoefficients F) = F := by
  ext m
  change (MvPolynomial.map (algebraMap ℝ ℂ) (realCoefficients F)).coeff m = F.coeff m
  rw [MvPolynomial.coeff_map,coeff_realCoefficients]
  apply Complex.conj_eq_iff_re.mp
  have h := congrArg (fun P : MV ℂ => P.coeff m) hF
  simpa only [coeff_conjugate] using h

def RealScalable (F : MV ℂ) : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧ ∃ R : MV ℝ, F = MvPolynomial.C a * complexify R

theorem normalized_conjugate_eq (F : MV ℂ) (c : ℂ) (hc : c ≠ 0)
    (hrel : conjugate F = MvPolynomial.C c * F) (m : Fin 2 →₀ ℕ)
    (hm : F.coeff m ≠ 0) :
    conjugate (MvPolynomial.C (F.coeff m)⁻¹ * F) = MvPolynomial.C (F.coeff m)⁻¹ * F := by
  have hcoeff (k : Fin 2 →₀ ℕ) : conj (F.coeff k) = c*F.coeff k := by
    have h := congrArg (fun P : MV ℂ => P.coeff k) hrel
    simpa only [coeff_conjugate,MvPolynomial.coeff_C_mul] using h
  ext k
  simp only [coeff_conjugate,MvPolynomial.coeff_C_mul,map_mul,map_inv₀,hcoeff]
  field_simp [hc,hm]

theorem realScalable_of_dvd_conjugate (F : MV ℂ) (hF : Irreducible F)
    (hdiv : F ∣ conjugate F) : RealScalable F := by
  obtain ⟨H,hH⟩ := hdiv
  have hu : IsUnit H := ((conjugate_irreducible hF).2 hH).resolve_left hF.not_isUnit
  obtain ⟨c,hc,hC⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  have hc0 : c ≠ 0 := hc.ne_zero
  have hrel : conjugate F = MvPolynomial.C c * F := by rw [hH,hC,mul_comm]
  obtain ⟨m,hm⟩ := MvPolynomial.exists_coeff_ne_zero hF.ne_zero
  let N := MvPolynomial.C (F.coeff m)⁻¹ * F
  have hN : conjugate N = N := normalized_conjugate_eq F c hc0 hrel m hm
  have hR : complexify (realCoefficients N) = N := complexify_realCoefficients N hN
  refine ⟨F.coeff m,hm,realCoefficients N,?_⟩
  rw [hR]
  change F = MvPolynomial.C (F.coeff m) * (MvPolynomial.C (F.coeff m)⁻¹ * F)
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hm,map_one,one_mul]

theorem nonreal_not_dvd_conjugate (F : MV ℂ) (hF : Irreducible F)
    (hreal : ¬RealScalable F) : ¬F ∣ conjugate F :=
  fun h => hreal (realScalable_of_dvd_conjugate F hF h)

end ErdosComplexCurveFactors

end

end J970

end OAI
end U36_1

section U36_2
namespace OAI

namespace TwoPointCorrelations

open Complex Filter
open scoped BigOperators Classical Topology

noncomputable def modFiveNormalizedZeros (χ : DirichletCharacter ℂ 5) (t : ℝ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) (modFiveNormalizedLFunction χ t)

lemma modFiveNormalizedZeros_finite (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) : (modFiveNormalizedZeros χ t).Finite := by
  apply Erdos970.lem_Contra_finiteKR (7 / 8) (by norm_num) (by norm_num)
    (modFiveNormalizedLFunction χ t)
  · intro z _
    exact (modFiveNormalizedLFunction_differentiable χ hχ t).analyticAt z
  · refine ⟨0, by simp, ?_⟩
    rw [modFiveNormalizedLFunction_zero]
    exact one_ne_zero

noncomputable def modFiveLogDerivativeConstant : ℝ :=
  16 * (4 / 5 : ℝ) ^ 2 / ((4 / 5 : ℝ) - 3 / 4) ^ 3 +
    1 / (((15 / 16 : ℝ) ^ 2 / (7 / 8) - 7 / 8) * Real.log ((15 / 16 : ℝ) / (7 / 8)))

theorem modFiveNormalized_logderiv (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : modFiveNormalizedLFunction χ t z ≠ 0) :
    ‖deriv (modFiveNormalizedLFunction χ t) z / modFiveNormalizedLFunction χ t z -
      ∑ ρ ∈ (modFiveNormalizedZeros_finite χ hχ t).toFinset,
        (analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat / (z - ρ)‖ ≤
      modFiveLogDerivativeConstant *
        Real.log (8 * modFiveInverseConstant * (|t| + 4)) := by
  let f := modFiveNormalizedLFunction χ t
  have hf : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f w := by
    intro w _
    exact (modFiveNormalizedLFunction_differentiable χ hχ t).analyticAt w
  have hf0 : f 0 = 1 := modFiveNormalizedLFunction_zero χ t
  have hfin : (Erdos970.zerosetKfR (7 / 8) (by norm_num) f).Finite :=
    modFiveNormalizedZeros_finite χ hχ t
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.lem_analytic_zero_factor
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [hf0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  let g : ℂ → ℂ → ℂ := fun ρ => Classical.choose (hfactor ρ)
  have hg : ∀ ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
    intro ρ hρ
    exact ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩
  have hK : 1 ≤ modFiveInverseConstant := by
    unfold modFiveInverseConstant
    have hsum : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
      tsum_nonneg fun _ => norm_nonneg _
    linarith
  have hB : 1 < 8 * modFiveInverseConstant * (|t| + 4) := by
    nlinarith [abs_nonneg t]
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (15 / 16 : ℝ),
      ‖f w‖ ≤ 8 * modFiveInverseConstant * (|t| + 4) := by
    intro w hw
    apply modFiveNormalizedLFunction_norm χ hχ t
    have hw' : ‖w‖ ≤ 15 / 16 := by simpa using hw
    linarith
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (3 / 4 : ℝ) \
      Erdos970.zerosetKfR (7 / 8) (by norm_num) f := by
    refine ⟨by simpa using hz, ?_⟩
    intro h
    exact hn h.2
  exact Erdos970.final_ineq1 (8 * modFiveInverseConstant * (|t| + 4)) hB
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f hf hf0 hfin hg hbound z hz'

end TwoPointCorrelations

end OAI
end U36_2

section U36_3
namespace OAI

namespace TwoPointCorrelations

open Complex Filter
open scoped Classical Topology

noncomputable def modFiveEulerFactor (s : ℂ) : ℂ := 1 - (5 : ℂ) ^ (-s)

lemma modFive_principal_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s =
      modFiveEulerFactor s * riemannZeta s := by
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 5) hs
  have hp : (5 : ℕ).primeFactors = {5} := (show Nat.Prime 5 by decide).primeFactors
  simpa only [DirichletCharacter.LFunctionTrivChar, hp, Finset.prod_singleton,
    Nat.cast_ofNat, modFiveEulerFactor] using h

lemma modFiveEulerFactor_cpow_norm {s : ℂ} (hs : 1 ≤ s.re) :
    ‖(5 : ℂ) ^ (-s)‖ ≤ 1 / 5 := by
  change ‖((5 : ℝ) : ℂ) ^ (-s)‖ ≤ 1 / 5
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 5)]
  have he : -s.re ≤ -(1 : ℝ) := by linarith
  have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) he
  norm_num at hb ⊢
  exact hb

lemma modFiveEulerFactor_norm_ge {s : ℂ} (hs : 1 ≤ s.re) :
    4 / 5 ≤ ‖modFiveEulerFactor s‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((5 : ℂ) ^ (-s))
  have hp := modFiveEulerFactor_cpow_norm hs
  simp only [norm_one] at h
  unfold modFiveEulerFactor
  linarith

lemma modFiveEulerFactor_ne_zero {s : ℂ} (hs : 1 ≤ s.re) :
    modFiveEulerFactor s ≠ 0 := by
  have h := modFiveEulerFactor_norm_ge hs
  intro heq
  rw [heq, norm_zero] at h
  norm_num at h

lemma modFiveEulerFactor_hasDeriv (s : ℂ) :
    HasDerivAt modFiveEulerFactor ((5 : ℂ) ^ (-s) * Complex.log 5) s := by
  have hp := (hasDerivAt_id s).neg.const_cpow (c := (5 : ℂ)) (Or.inl (by norm_num))
  change HasDerivAt (fun z => 1 - (5 : ℂ) ^ (-z)) _ s
  convert hp.const_sub (1 : ℂ) using 1 <;> simp

lemma modFiveEulerFactor_logderiv_norm {s : ℂ} (hs : 1 ≤ s.re) :
    ‖deriv modFiveEulerFactor s / modFiveEulerFactor s‖ ≤ Real.log 5 / 4 := by
  rw [(modFiveEulerFactor_hasDeriv s).deriv, norm_div, norm_mul]
  have hl : ‖Complex.log (5 : ℂ)‖ = Real.log 5 := by
    change ‖Complex.log ((5 : ℝ) : ℂ)‖ = Real.log 5
    rw [← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 5), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num))]
  rw [hl]
  have hd := modFiveEulerFactor_norm_ge hs
  have hp := modFiveEulerFactor_cpow_norm hs
  have hlog : 0 ≤ Real.log 5 := (Real.log_pos (by norm_num)).le
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) hd)).mpr
  nlinarith

theorem modFive_principal_logderiv {s : ℂ} (hs : 1 < s.re) :
    deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s =
      deriv modFiveEulerFactor s / modFiveEulerFactor s +
        deriv riemannZeta s / riemannZeta s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have heq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) =ᶠ[𝓝 s]
      fun z => modFiveEulerFactor z * riemannZeta z := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact modFive_principal_eq hz
  have h := (logDeriv_congr_nhds heq).eq_of_nhds
  rw [logDeriv_fun_mul s (modFiveEulerFactor_ne_zero hs.le)
    (riemannZeta_ne_zero_of_one_le_re hs.le)
    (modFiveEulerFactor_hasDeriv s).differentiableAt
    (differentiableAt_riemannZeta hs1)] at h
  exact h

theorem modFive_principal_logderiv_error {s : ℂ} (hs : 1 < s.re) :
    ‖(-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s) -
      (-deriv riemannZeta s / riemannZeta s)‖ ≤ Real.log 5 / 4 := by
  simp only [neg_div]
  rw [modFive_principal_logderiv hs]
  have he : -(deriv modFiveEulerFactor s / modFiveEulerFactor s +
        deriv riemannZeta s / riemannZeta s) - -(deriv riemannZeta s / riemannZeta s) =
      -(deriv modFiveEulerFactor s / modFiveEulerFactor s) := by ring
  rw [he, norm_neg]
  exact modFiveEulerFactor_logderiv_norm hs.le

end TwoPointCorrelations

end OAI
end U36_3

section U36_4
namespace OAI

namespace TwoPointCorrelations

open Complex MeasureTheory Finset Erdos970
open scoped BigOperators Classical

noncomputable def modFiveSmoothedPsi (χ : DirichletCharacter ℂ 5) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊,
    modFiveMangoldtTwist χ n * ((1 - (n : ℝ) / x : ℝ) : ℂ)

theorem modFivePerron_finite_sum (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ))
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    VerticalIntegral' (fun s => LSeries a s * modFivePerronKernel x s) σ =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
  rw [modFivePerron_series_interchange a hx hσ ha]
  have hz : ∀ n ∉ Icc 1 ⌊x⌋₊,
      VerticalIntegral' (fun s => LSeries.term a s n * modFivePerronKernel x s) σ = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [VerticalIntegral', VerticalIntegral]
    · rw [modFivePerron_term_value a hn0 hx hσ (hxnat n)]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hnlarge : ⌊x⌋₊ < n := by
        by_contra! h
        exact hn (mem_Icc.mpr ⟨hn1, h⟩)
      have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hnlarge
      exact ite_eq_right (not_lt.mpr hxn.le)
  rw [tsum_eq_sum hz]
  apply sum_congr rfl
  intro n hn
  have hn1 := (mem_Icc.mp hn).1
  have hn0 : n ≠ 0 := by omega
  rw [modFivePerron_term_value a hn0 hx hσ (hxnat n)]
  have hnle : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hx.le)
  have hnlt : (n : ℝ) < x := lt_of_le_of_ne hnle (hxnat n).symm
  rw [ite_eq_left hnlt]

theorem modFiveSmoothedPsi_perron (χ : DirichletCharacter ℂ 5) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hxnat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    modFiveSmoothedPsi χ x =
      VerticalIntegral' (fun s =>
        (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
          modFivePerronKernel x s) σ := by
  have ha : LSeriesSummable (modFiveMangoldtTwist χ) (σ : ℂ) :=
    χ.LSeriesSummable_twist_vonMangoldt (by simpa using hσ)
  rw [modFiveSmoothedPsi, ← modFivePerron_finite_sum (modFiveMangoldtTwist χ) hx
    (by linarith) ha hxnat]
  simp only [VerticalIntegral', VerticalIntegral]
  apply congrArg
  apply congrArg
  apply integral_congr_ae
  filter_upwards [] with t
  rw [modFive_twisted_series_logderiv χ (by simpa using hσ)]

end TwoPointCorrelations

end OAI
end U36_4

section U36_5
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical ComplexConjugate

lemma halasz_cross_count_self {α : Type*} {k : ℕ}
    (F : Finset α) (f : α → Fin k → ℤ) :
    halaszCrossCount F F f f=halaszFiberEnergy F f := by
  have h := halasz_cross_integral F F f f
  simp_rw [Complex.mul_conj'] at h
  simp_rw [← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal,halasz_finite_phase_energy] at h
  exact_mod_cast h.symm

lemma halasz_cross_count_symm {α β : Type*} {k : ℕ}
    (F : Finset α) (G : Finset β) (f : α → Fin k → ℤ) (g : β → Fin k → ℤ) :
    halaszCrossCount F G f g=halaszCrossCount G F g f := by
  unfold halaszCrossCount
  simp only [card_eq_sum_ones,sum_filter,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [eq_comm]

lemma halasz_cross_count_mono {α β : Type*} {k : ℕ}
    {F F' : Finset α} {G G' : Finset β} (hF : F⊆F') (hG : G⊆G')
    (f : α → Fin k → ℤ) (g : β → Fin k → ℤ) :
    halaszCrossCount F G f g≤halaszCrossCount F' G' f g := by
  apply card_le_card
  exact filter_subset_filter _ (product_subset_product hF hG)

theorem halasz_energy_restriction {α : Type*} {k : ℕ}
    (F G : Finset α) (f : α → Fin k → ℤ) :
    halaszFiberEnergy F f ≤ 2*halaszCrossCount (F\G) F f f + halaszFiberEnergy G f := by
  let A := (((F\G)×ˢF).filter (fun x => f x.1=f x.2))
  let B := ((F×ˢ(F\G)).filter (fun x => f x.1=f x.2))
  let C := ((G×ˢG).filter (fun x => f x.1=f x.2))
  have hc : ((F×ˢF).filter (fun x => f x.1=f x.2)) ⊆ A∪B∪C := by
    intro x hx
    have hx' := mem_filter.mp hx
    have hxF := mem_product.mp hx'.1
    by_cases h1 : x.1∈G
    · by_cases h2 : x.2∈G
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩,hx'.2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨hxF.1,mem_sdiff.mpr ⟨hxF.2,h2⟩⟩,hx'.2⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hxF.1,h1⟩,hxF.2⟩,hx'.2⟩))
  have hcard : halaszCrossCount F F f f ≤ A.card+B.card+C.card := by
    exact (card_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le A B) _))
  have hb : B.card=A.card := halasz_cross_count_symm F (F\G) f f
  have hC : C.card=halaszFiberEnergy G f := halasz_cross_count_self G f
  rw [halasz_cross_count_self,hb,hC] at hcard
  change _ ≤ 2*A.card+_
  omega

end TwoPointCorrelations

end OAI
end U36_5

section U36_6
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_equiv_two_points {α : Type*} [DecidableEq α]
    {a b i j : α} (hab : a≠b) (hij : i≠j) :
    ∃ e : Equiv.Perm α, e a=i ∧ e b=j := by
  let e := Equiv.swap a i
  have hea : e a=i := Equiv.swap_apply_left _ _
  have hne : a≠e.symm j := by
    intro h
    apply hij
    calc
      i = e a := hea.symm
      _ = e (e.symm j) := congrArg e h
      _ = j := e.apply_symm_apply j
  refine ⟨e.setValue b j,?_,Equiv.setValue_eq _ _ _⟩
  change e (Equiv.swap b (e.symm j) a)=i
  rw [Equiv.swap_apply_of_ne_of_ne hab hne,hea]

lemma halasz_frequency_permute {n k N : ℕ} (e : Equiv.Perm (Fin n))
    (x : Fin n → Fin N) :
    halaszVinogradovFrequency k (x ∘ e)=halaszVinogradovFrequency k x := by
  funext j
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

def halaszRepeatTuple {n N : ℕ} (a : Fin N) (x : Fin n → Fin N) :
    Fin (n+2) → Fin N := Fin.cons a (Fin.cons a x)

lemma halasz_repeat_tuple_frequency {n k N : ℕ} (a : Fin N) (x : Fin n → Fin N) :
    halaszVinogradovFrequency k (halaszRepeatTuple a x)=
      halaszRepeatedFrequency n k N (a,x) := by
  funext j
  simp only [halaszVinogradovFrequency,halaszRepeatTuple,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,halaszRepeatedFrequency]
  ring

noncomputable def halaszPairCollision (n k N : ℕ) (i j : Fin (n+2)) :
    Finset ((Fin (n+2) → Fin N) × (Fin (n+2) → Fin N)) :=
  univ.filter (fun xy => xy.1 i=xy.1 j ∧
    halaszVinogradovFrequency k xy.1=halaszVinogradovFrequency k xy.2)

lemma halasz_repeat_recover {n N : ℕ} (x : Fin (n+2) → Fin N) (hx : x 0=x 1) :
    halaszRepeatTuple (x 0) (fun a : Fin n => x a.succ.succ)=x := by
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun c => ?_) b
    · exact hx
    · rfl

lemma halasz_canonical_collision_bound (n k N : ℕ) :
    (halaszPairCollision n k N 0 1).card ≤ halaszRepeatedCount n k N := by
  let f (xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N)) :=
    ((xy.1 0,fun a : Fin n => xy.1 a.succ.succ),xy.2)
  let T : Finset ((Fin N × (Fin n → Fin N)) × (Fin (n+2) → Fin N)) :=
    univ.filter (fun x => halaszRepeatedFrequency n k N x.1=halaszVinogradovFrequency k x.2)
  have hmap : Set.MapsTo f (halaszPairCollision n k N 0 1) T := by
    intro xy hxy
    obtain ⟨hc,hv⟩ := (mem_filter.mp hxy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change halaszRepeatedFrequency n k N (xy.1 0,fun a => xy.1 a.succ.succ) = _
    rw [← halasz_repeat_tuple_frequency,halasz_repeat_recover xy.1 hc]
    exact hv
  have hinj : Set.InjOn f (halaszPairCollision n k N 0 1) := by
    intro xy hxy uv huv heq
    have hc := (mem_filter.mp hxy).2.1
    have hd := (mem_filter.mp huv).2.1
    have ha := congrArg (fun z => z.1.1) heq
    have ht := congrArg (fun z => z.1.2) heq
    have hy := congrArg Prod.snd heq
    change xy.1 0=uv.1 0 at ha
    change (fun a : Fin n => xy.1 a.succ.succ)=
      (fun a : Fin n => uv.1 a.succ.succ) at ht
    change xy.2=uv.2 at hy
    apply Prod.ext _ hy
    rw [← halasz_repeat_recover xy.1 hc,← halasz_repeat_recover uv.1 hd]
    exact congrArg₂ halaszRepeatTuple ha ht
  have h := card_le_card_of_injOn f hmap hinj
  simpa only [T,halaszRepeatedCount,halaszCrossCount,univ_product_univ] using h

theorem halasz_pair_collision_bound {n k N : ℕ} (i j : Fin (n+2)) (hij : i≠j) :
    (halaszPairCollision n k N i j).card ≤ halaszRepeatedCount n k N := by
  obtain ⟨e,he0,he1⟩ := halasz_equiv_two_points
    (show (0 : Fin (n+2))≠1 by
      intro h
      have h' : (0:ℕ)=1 := congrArg Fin.val h
      omega) hij
  let f (xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N)) := (xy.1 ∘ e,xy.2)
  apply le_trans (b := (halaszPairCollision n k N 0 1).card)
  · apply card_le_card_of_injOn f
    · intro xy hxy
      obtain ⟨hc,hv⟩ := (mem_filter.mp hxy).2
      change f xy ∈ halaszPairCollision n k N 0 1
      simp only [halaszPairCollision,mem_filter,mem_univ,true_and,f,
        Function.comp_apply,he0,he1]
      exact ⟨hc,(halasz_frequency_permute e xy.1).trans hv⟩
    · intro xy _ uv _ heq
      have hy := congrArg (fun z : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N) => z.2) heq
      change xy.2=uv.2 at hy
      apply Prod.ext _ hy
      funext a
      have ha := congrFun (congrArg Prod.fst heq) (e.symm a)
      simpa only [f,Function.comp_apply,e.apply_symm_apply] using ha
  · exact halasz_canonical_collision_bound n k N

end TwoPointCorrelations

end OAI
end U36_6

section U36_7
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma major_arc_reduced_unit_iff (q d n : ℕ) (hq : 0 < q)
    (hdq : d∣q) (hdn : d∣n) :
    IsUnit ((n/d:ℕ) : ZMod (q/d)) ↔ n.gcd q=d := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
  have hquot : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  let : NeZero (q/d) := ⟨hquot.ne'⟩
  rw [ZMod.isUnit_iff_coprime]
  constructor
  · intro hc
    have he : n.gcd q=d*((n/d).gcd (q/d)) := by
      conv_lhs => rw [←Nat.mul_div_cancel' hdn,←Nat.mul_div_cancel' hdq]
      exact Nat.gcd_mul_left d (n/d) (q/d)
    simpa only [hc.gcd_eq_one,mul_one] using he
  · intro he
    have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n hq)
    rwa [he] at hc

lemma major_arc_gcd_phase (q n : ℕ) (hq : 0 < q) (r : ℤ) :
    additiveCharacter ((r:ℝ)/((q/n.gcd q:ℕ):ℝ)) (n/n.gcd q) =
      additiveCharacter ((r:ℝ)/q) n := by
  have hd : 0 < n.gcd q := Nat.gcd_pos_of_pos_right n hq
  have hd0 : (n.gcd q:ℝ)≠0 := by exact_mod_cast hd.ne'
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have hncast : ((n/n.gcd q:ℕ):ℝ)=(n:ℝ)/(n.gcd q:ℝ) :=
    Nat.cast_div (Nat.gcd_dvd_left n q) hd0
  have hqcast : ((q/n.gcd q:ℕ):ℝ)=(q:ℝ)/(n.gcd q:ℝ) :=
    Nat.cast_div (Nat.gcd_dvd_right n q) hd0
  unfold additiveCharacter
  rw [hncast,hqcast]
  congr 2
  field_simp

lemma major_arc_gcd_partition (q n : ℕ) (hq : 0 < q) (_hn : 0 < n)
    (r : ℤ) :
    (∑ d ∈ q.divisors, if d∣n then
      if IsUnit ((n/d:ℕ):ZMod (q/d)) then
        additiveCharacter ((r:ℝ)/((q/d:ℕ):ℝ)) (n/d) else 0 else 0) =
      additiveCharacter ((r:ℝ)/q) n := by
  rw [sum_eq_single (n.gcd q)]
  · rw [ite_eq_left (Nat.gcd_dvd_left n q),
      ite_eq_left ((major_arc_reduced_unit_iff q (n.gcd q) n hq
        (Nat.gcd_dvd_right n q) (Nat.gcd_dvd_left n q)).mpr rfl)]
    exact major_arc_gcd_phase q n hq r
  · intro d hd hne
    by_cases hdn : d∣n
    · rw [ite_eq_left hdn,ite_eq_right]
      intro hu
      exact hne ((major_arc_reduced_unit_iff q d n hq (Nat.mem_divisors.mp hd).1 hdn).mp hu).symm
    · rw [ite_eq_right hdn]
  · intro hnot
    exact (hnot (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q,hq.ne'⟩)).elim

end TwoPointCorrelations

end OAI
end U36_7

section U36_8
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma major_arc_rational_character (q : ℕ) [NeZero q] (r : ℤ) (n : ℕ) :
    additiveCharacter ((r : ℝ) / q) n =
      ZMod.stdAddChar ((r : ZMod q) * (n : ZMod q)) := by
  rw [← Int.cast_natCast n, ← Int.cast_mul, ZMod.stdAddChar_coe]
  unfold additiveCharacter
  congr 1
  push_cast
  ring

lemma major_arc_residue_partition (S : Finset ℕ) (a : ℕ → ℂ)
    (q : ℕ) [NeZero q] (r : ℤ) :
    (∑ n ∈ S, a n * additiveCharacter ((r : ℝ) / q) n) =
      ∑ b : ZMod q, ZMod.stdAddChar ((r : ZMod q) * b) *
        ∑ n ∈ S, if n % q = b.val then a n else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_eq_single (n : ZMod q)]
  · simp [ZMod.val_natCast, major_arc_rational_character, mul_comm]
  · intro b _ hbn
    have hne : n % q ≠ b.val := by
      intro he
      apply hbn
      apply ZMod.val_injective
      simpa only [ZMod.val_natCast] using he.symm
    simp [hne]
  · simp

lemma major_arc_rational_sum_norm (S : Finset ℕ) (a : ℕ → ℂ)
    (q : ℕ) [NeZero q] (r : ℤ) :
    ‖∑ n ∈ S, a n * additiveCharacter ((r : ℝ) / q) n‖ ≤
      ∑ b : ZMod q, ‖∑ n ∈ S, if n % q = b.val then a n else 0‖ := by
  rw [major_arc_residue_partition]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro b _
  simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, le_refl]

theorem major_arc_typical_rational_bound {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFb : OneBounded F) (q X H : ℕ) [NeZero q] (r : ℤ) (K : ℝ)
    (havoid : ∀ b : ZMod q, mrtPrimeAvoids (J.biUnion P) (b.val.gcd q))
    (hK : ∀ (b : ZMod q) (χ : DirichletCharacter ℂ (q / b.val.gcd q)),
      (b.val.gcd q : ℝ) * shortExponentialIntegral
        (mrtTypicalCoefficient J P (twistByCharacter F χ))
        (X / b.val.gcd q + 1) (H / b.val.gcd q + 1) 0 + X ≤ K) :
    shortExponentialIntegral (mrtTypicalCoefficient J P F) X H ((r : ℝ) / q) ≤
      (q : ℝ) * K := by
  rw [shortExponentialIntegral_eq_sum]
  calc
    _ ≤ ∑ v ∈ range X, ∑ b : ZMod q,
        ‖∑ n ∈ Icc (v + 1) (v + H),
          if n % q = b.val then mrtTypicalCoefficient J P F n else 0‖ := by
      apply sum_le_sum
      intro v _
      rw [shortExponentialSum_at_nat]
      exact major_arc_rational_sum_norm _ _ q r
    _ = ∑ b : ZMod q, ∑ v ∈ range X,
        ‖∑ n ∈ Icc (v + 1) (v + H),
          if n % q = b.val then mrtTypicalCoefficient J P F n else 0‖ := sum_comm
    _ ≤ ∑ _b : ZMod q, K := by
      apply sum_le_sum
      intro b _
      have hres := major_arc_typical_residue_average J P hP F hF hFb q b.val X H
        (NeZero.pos q) (havoid b)
      rw [Nat.mod_eq_of_lt b.val_lt] at hres
      apply hres.trans
      have hd := Nat.gcd_pos_of_pos_right b.val (NeZero.pos q)
      have hq' : 0 < q / b.val.gcd q := Nat.div_pos
        (Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right b.val q)) hd
      let : NeZero (q / b.val.gcd q) := ⟨hq'.ne'⟩
      have hφ := (Nat.totient_pos.mpr hq')
      have hc : Fintype.card (DirichletCharacter ℂ (q / b.val.gcd q)) =
          (q / b.val.gcd q).totient := by
        rw [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      calc
        _ ≤ ((q / b.val.gcd q).totient : ℝ)⁻¹ *
            ∑ _χ : DirichletCharacter ℂ (q / b.val.gcd q), K :=
          mul_le_mul_of_nonneg_left (sum_le_sum (fun χ _ => hK b χ)) (by positivity)
        _ = K := by simp [hc, ne_of_gt hφ]
    _ = _ := by simp [ZMod.card]

end TwoPointCorrelations

end OAI
end U36_8

section U36_9
namespace OAI

namespace TwoPointCorrelations

open scoped Classical

noncomputable def mrtCorrectionCutoff (W : ℝ) : ℕ := ⌊W ^ (5 : ℕ)⌋₊

lemma mrt_correction_fifth_tail {W : ℝ} (hW : 0 ≤ W) :
    (W ^ (5 : ℕ)) ^ (-(1 / 4 : ℝ)) = W ^ (-(5 / 4 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hW]
  norm_num

lemma mrt_correction_endpoint {W H : ℝ} (hW : 1 ≤ W) (hH : W ^ (250 : ℕ) ≤ H) :
    W ^ (5 : ℕ) / H ≤ W ^ (-(5 / 4 : ℝ)) := by
  have hW0 : 0 < W := by linarith
  have hH0 : 0 < H := (by positivity : (0 : ℝ) < W ^ (250 : ℕ)).trans_le hH
  apply (div_le_iff₀ hH0).mpr
  calc
    W ^ (5 : ℕ) = W ^ (-(5 / 4 : ℝ)) * W ^ (25 / 4 : ℝ) := by
      rw [← Real.rpow_add hW0]
      norm_num
    _ ≤ W ^ (-(5 / 4 : ℝ)) * W ^ (250 : ℕ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hW0.le _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hH (Real.rpow_nonneg hW0.le _)

lemma mrt_correction_cutoff_bounds {W : ℝ} (hW : 2 ≤ W) :
    1 ≤ mrtCorrectionCutoff W ∧
      W ^ (5 : ℕ) / 2 ≤ (mrtCorrectionCutoff W : ℝ) ∧
      (mrtCorrectionCutoff W : ℝ) ≤ W ^ (5 : ℕ) := by
  have hW1 : 1 ≤ W := by linarith
  have hpow : 2 ≤ W ^ (5 : ℕ) :=
    hW.trans (le_self_pow₀ hW1 (by norm_num : (5 : ℕ) ≠ 0))
  have hlt := Nat.lt_floor_add_one (W ^ (5 : ℕ))
  refine ⟨?_, ?_, Nat.floor_le (pow_nonneg (by linarith) _)⟩
  · exact (Nat.one_le_floor_iff _).mpr (by linarith)
  · change W ^ (5 : ℕ) / 2 ≤ (⌊W ^ (5 : ℕ)⌋₊ : ℝ)
    linarith

lemma mrt_correction_cutoff_tail {W : ℝ} (hW : 2 ≤ W) :
    (mrtCorrectionCutoff W : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * W ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨_, hlo, _⟩ := mrt_correction_cutoff_bounds hW
  have hW0 : 0 < W := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      _ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have htwo : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  calc
    _ ≤ (W ^ (5 : ℕ) / 2) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
    _ = W ^ (-(5 / 4 : ℝ)) / (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.div_rpow (pow_nonneg hW0.le _) (by norm_num), mrt_correction_fifth_tail hW0.le]
    _ ≤ _ := by
      apply (div_le_iff₀ htwo).mpr
      nlinarith [Real.rpow_nonneg hW0.le (-(5 / 4 : ℝ))]

lemma mrt_correction_cutoff_scale {W : ℝ} {H : ℕ}
    (hW : 2 ≤ W) (hH : W ^ (250 : ℕ) ≤ (H : ℝ)) :
    0 < mrtCorrectionCutoff W ∧ mrtCorrectionCutoff W ≤ H ∧
      (mrtCorrectionCutoff W : ℝ) / H ≤ W ^ (-(5 / 4 : ℝ)) ∧
      (mrtCorrectionCutoff W : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * W ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨hpos, _, hupper⟩ := mrt_correction_cutoff_bounds hW
  have hW1 : 1 ≤ W := by linarith
  have hpow : W ^ (5 : ℕ) ≤ W ^ (250 : ℕ) :=
    pow_le_pow_right₀ hW1 (by norm_num)
  have hW0 : 0 < W := by linarith
  have hH0 : (0 : ℝ) < H := (by positivity : (0 : ℝ) < W ^ (250 : ℕ)).trans_le hH
  refine ⟨by omega, ?_, ?_, mrt_correction_cutoff_tail hW⟩
  · exact_mod_cast hupper.trans (hpow.trans hH)
  · exact (div_le_div_of_nonneg_right hupper hH0.le).trans (mrt_correction_endpoint hW1 hH)

lemma mrt_correction_quotient_length {W H : ℝ} {h d : ℕ}
    (hW : 0 < W) (hd : 0 < d) (hdW : (d : ℝ) ≤ W ^ (5 : ℕ))
    (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) :
    H / W ^ (7 : ℕ) ≤ (h / d + 1 : ℕ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hquot : (h : ℝ) / d < (h / d + 1 : ℕ) := by
    apply (div_lt_iff₀ hdr).mpr
    have ht : (h : ℝ) < (d : ℝ) * (h / d + 1 : ℕ) := by
      exact_mod_cast Nat.lt_mul_div_succ h hd
    simpa only [mul_comm] using ht
  calc
    H / W ^ (7 : ℕ) = (H / W ^ (2 : ℕ)) / W ^ (5 : ℕ) := by
      rw [div_div, ← pow_add]
    _ ≤ (h : ℝ) / W ^ (5 : ℕ) := div_le_div_of_nonneg_right hh (pow_nonneg hW.le _)
    _ ≤ (h : ℝ) / d := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdr hdW
    _ ≤ _ := hquot.le

lemma mrt_correction_quotient_power {W H : ℝ} {h d : ℕ}
    (hW : 1 ≤ W) (hH : W ^ (250 : ℕ) ≤ H)
    (hd : 0 < d) (hdW : (d : ℝ) ≤ W ^ (5 : ℕ))
    (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) :
    W ^ (243 : ℕ) ≤ (h / d + 1 : ℕ) := by
  have hW0 : 0 < W := by linarith
  calc
    W ^ (243 : ℕ) = W ^ (250 : ℕ) / W ^ (7 : ℕ) := by
      rw [show (250 : ℕ) = 243 + 7 by decide, pow_add]
      exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hW0.ne')).symm
    _ ≤ H / W ^ (7 : ℕ) := div_le_div_of_nonneg_right hH (pow_nonneg hW0.le _)
    _ ≤ _ := mrt_correction_quotient_length hW0 hd hdW hh

end TwoPointCorrelations

end OAI
end U36_9

section U36_10
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def minorArcRamareCofactor (P : Finset ℕ) (B : ℕ → ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else B m / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ)

lemma minor_arc_ramare_cofactor_bound (P : Finset ℕ) (B : ℕ → ℂ)
    (hB : OneBounded B) (m : ℕ) : ‖minorArcRamareCofactor P B m‖ ≤ 1 := by
  unfold minorArcRamareCofactor
  split_ifs with hm
  · simp
  · rw [norm_div, Complex.norm_natCast]
    apply (div_le_self (norm_nonneg _) (by norm_num)).trans
    exact hB m (Nat.pos_of_ne_zero hm)

lemma minor_arc_bilinear_zero_cofactor (P : Finset ℕ) (M H d : ℕ)
    (a c : ℕ → ℂ) (α : ℝ) (k : ℕ) :
    minorArcBilinearWindow P M H d (fun m => if m = 0 then 0 else a m) c α k =
      minorArcBilinearWindow P M H d a c α k := by
  unfold minorArcBilinearWindow
  apply sum_congr rfl
  intro m _
  by_cases hm : m = 0
  · subst m
    simp [minorArcWindowTerm, minorArcWindowInterval]
  · simp only [ite_eq_right hm]

lemma minor_arc_divisibility_window (p M k H : ℕ) (hp : 0 < p)
    (hM : (k + H) / p < M) (F : ℕ → ℂ) :
    (∑ n ∈ Icc (k + 1) (k + H), if p ∣ n then F n else 0) =
      ∑ m ∈ minorArcWindowInterval M p k H, F (p * m) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun m _ => p * m)
  · intro m hm
    have hh := (mem_minorArcWindowInterval M p k H m hp).mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hh.2.2⟩, dvd_mul_right p m⟩
  · intro m _ n _ hmn
    exact Nat.eq_of_mul_eq_mul_left hp hmn
  · intro n hn
    obtain ⟨hnI, hpn⟩ := mem_filter.mp hn
    have hnI' := mem_Icc.mp hnI
    refine ⟨n / p, (mem_minorArcWindowInterval M p k H (n / p) hp).mpr ?_,
      Nat.mul_div_cancel' hpn⟩
    have hdiv : n / p ≤ (k + H) / p := Nat.div_le_div_right hnI'.2
    refine ⟨hdiv.trans_lt hM, ?_, ?_⟩
    · rw [Nat.mul_div_cancel' hpn]
      omega
    · simpa only [Nat.mul_div_cancel' hpn] using hnI'.2
  · intro m _
    rfl

lemma minor_arc_window_weighted_sum (M p k H : ℕ) (a : ℕ → ℂ) (c : ℂ) (β : ℝ) :
    (∑ m ∈ range M, a m * minorArcWindowTerm M p k H c β m) =
      ∑ m ∈ minorArcWindowInterval M p k H, a m * (c * additiveCharacter β m) := by
  let W := minorArcWindowInterval M p k H
  have hsub : W ⊆ range M := by
    intro m hm
    exact mem_range.mpr ((mem_Ico.mp hm).2.trans_le (min_le_left _ _))
  have hf : (range M).filter (fun m => m ∈ W) = W := by
    ext m
    simp only [mem_filter]
    exact ⟨And.right, fun hm => ⟨hsub hm, hm⟩⟩
  change (∑ m ∈ range M, a m * minorArcWindowTerm M p k H c β m) =
    ∑ m ∈ W, a m * (c * additiveCharacter β m)
  rw [← hf, sum_filter]
  apply sum_congr rfl
  intro m _
  change a m * (if m ∈ W then c * additiveCharacter β m else 0) =
    if m ∈ W then a m * (c * additiveCharacter β m) else 0
  split_ifs <;> simp

lemma minor_arc_window_interval_eq_of_cutoff (M A k H : ℕ)
    (hM : (k + H) / A < M) :
    minorArcWindowInterval M A k H = Ico (k / A + 1) ((k + H) / A + 1) := by
  unfold minorArcWindowInterval
  rw [min_eq_right (by omega : (k + H) / A + 1 ≤ M)]

lemma minor_arc_bilinear_cutoff_eq (P : Finset ℕ) (M N H d k : ℕ)
    (hM : ∀ p ∈ P, (k + H) / (d * p) < M)
    (hN : ∀ p ∈ P, (k + H) / (d * p) < N)
    (a c : ℕ → ℂ) (α : ℝ) :
    minorArcBilinearWindow P M H d a c α k =
      minorArcBilinearWindow P N H d a c α k := by
  unfold minorArcBilinearWindow
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := range N) (t := P)]
  apply sum_congr rfl
  intro p hp
  rw [minor_arc_window_weighted_sum, minor_arc_window_weighted_sum,
    minor_arc_window_interval_eq_of_cutoff M (d * p) k H (hM p hp),
    minor_arc_window_interval_eq_of_cutoff N (d * p) k H (hN p hp)]

lemma minor_arc_ramare_short_eq (P : Finset ℕ) (M H k : ℕ)
    (hP : ∀ p ∈ P, 0 < p) (hM : ∀ p ∈ P, (k + H) / p < M)
    (A B : ℕ → ℂ) (α : ℝ) :
    shortExponentialSum (minorArcRamareApprox P A B) H α k =
      minorArcBilinearWindow P M H 1
        (fun m => B m / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ)) A α k := by
  rw [shortExponentialSum_at_nat]
  unfold minorArcRamareApprox minorArcBilinearWindow
  simp only [sum_mul, mul_sum, one_mul]
  rw [sum_comm, sum_comm (s := range M) (t := P)]
  apply sum_congr rfl
  intro p hp
  have he : (∑ n ∈ Icc (k + 1) (k + H),
      (if p ∣ n then A p * B (n / p) /
        ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ) else 0) * additiveCharacter α n) =
      ∑ m ∈ minorArcWindowInterval M p k H,
        (A p * B m / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ)) *
          additiveCharacter α (p * m) := by
    simp only [ite_mul, zero_mul]
    rw [minor_arc_divisibility_window p M k H (hP p hp) (hM p hp)]
    simp only [Nat.mul_div_cancel_left _ (hP p hp)]
  rw [he, minor_arc_window_weighted_sum]
  apply sum_congr rfl
  intro m _
  have hphase : additiveCharacter α (p * m) = additiveCharacter (α * p) m := by
    unfold additiveCharacter
    congr 1
    push_cast
    ring
  rw [hphase]
  ring

lemma minor_arc_ramare_short_eq_bounded (P : Finset ℕ) (M H k : ℕ)
    (hP : ∀ p ∈ P, 0 < p) (hM : ∀ p ∈ P, (k + H) / p < M)
    (A B : ℕ → ℂ) (α : ℝ) :
    shortExponentialSum (minorArcRamareApprox P A B) H α k =
      minorArcBilinearWindow P M H 1 (minorArcRamareCofactor P B) A α k := by
  rw [minor_arc_ramare_short_eq P M H k hP hM]
  exact (minor_arc_bilinear_zero_cofactor P M H 1
    (fun m => B m / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ)) A α k).symm

end TwoPointCorrelations

end OAI
end U36_10

section U36_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma minor_arc_square_reciprocal_sum (P : Finset ℕ) (R N : ℕ) (hR : 0 < R)
    (hP : ∀ p ∈ P, R ≤ p ∧ p ≤ N) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 2 / (R : ℝ) := by
  have hsub : P ⊆ Ioo (R - 1) (N + 1) := by
    intro p hp
    have hh := hP p hp
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  calc
    _ ≤ ∑ p ∈ Ioo (R - 1) (N + 1), ((p : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / ((R - 1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le (R - 1) (N + 1)
    _ = _ := by rw [Nat.cast_sub (by omega : 1 ≤ R)]; push_cast; ring

lemma minor_arc_origin_weight_count (X H n : ℕ) :
    ((range X).filter (fun k => k < n ∧ n ≤ k + H)).card ≤ H := by
  have hs : (range X).filter (fun k => k < n ∧ n ≤ k + H) ⊆ Ico (n - H) n := by
    intro k hk
    have h := (mem_filter.mp hk).2
    exact mem_Ico.mpr ⟨by omega, h.1⟩
  apply (card_le_card hs).trans
  rw [Nat.card_Ico]
  omega

lemma minor_arc_window_mass (X H : ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∑ k ∈ range X, ∑ n ∈ Icc (k + 1) (k + H), w n) ≤
      (H : ℝ) * ∑ n ∈ Icc 1 (X + H), w n := by
  have he (k : ℕ) (hk : k ∈ range X) :
      (∑ n ∈ Icc (k + 1) (k + H), w n) =
        ∑ n ∈ Icc 1 (X + H), if k < n ∧ n ≤ k + H then w n else 0 := by
    have hf : (Icc 1 (X + H)).filter (fun n => k < n ∧ n ≤ k + H) =
        Icc (k + 1) (k + H) := by
      ext n
      have hkX := mem_range.mp hk
      simp only [mem_filter, mem_Icc]
      omega
    rw [← sum_filter, hf]
  calc
    _ = ∑ k ∈ range X, ∑ n ∈ Icc 1 (X + H),
        if k < n ∧ n ≤ k + H then w n else 0 := sum_congr rfl he
    _ = ∑ n ∈ Icc 1 (X + H), ∑ k ∈ range X,
        if k < n ∧ n ≤ k + H then w n else 0 := sum_comm
    _ = ∑ n ∈ Icc 1 (X + H),
        (((range X).filter (fun k => k < n ∧ n ≤ k + H)).card : ℝ) * w n := by
      simp only [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Icc 1 (X + H), (H : ℝ) * w n := by
      apply sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le (α := ℝ)).mpr (minor_arc_origin_weight_count X H n)) (hw n)
    _ = _ := (mul_sum _ _ _).symm

lemma minor_arc_prime_square_mass (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N, mrtPrimeSquareCount P n) ≤
      (N : ℝ) * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
  unfold mrtPrimeSquareCount
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [mrt_count_multiples (pow_pos (hP p hp).pos 2)]
  convert (Nat.cast_div_le (m := N) (n := p ^ 2) :
    ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (p ^ 2 : ℕ)) using 1
  push_cast
  ring

lemma minor_arc_short_square_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (E : ℕ → ℂ) (X H : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hE : ∀ n, 0 < n → n ≤ X + H → ‖E n‖ ≤ A * mrtPrimeSquareCount P n)
    (α : ℝ) :
    (∑ k ∈ range X, ‖shortExponentialSum E H α k‖) ≤
      A * (H : ℝ) * (X + H) * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
  have hpoint (k : ℕ) (hk : k ∈ range X) :
      ‖shortExponentialSum E H α k‖ ≤ A * ∑ n ∈ Icc (k + 1) (k + H),
        mrtPrimeSquareCount P n := by
    rw [shortExponentialSum_at_nat]
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    rw [norm_mul, norm_additiveCharacter, mul_one]
    have hnI := mem_Icc.mp hn
    have hkX := mem_range.mp hk
    exact hE n (by omega) (by omega)
  calc
    _ ≤ ∑ k ∈ range X, A * ∑ n ∈ Icc (k + 1) (k + H), mrtPrimeSquareCount P n :=
      sum_le_sum hpoint
    _ = A * ∑ k ∈ range X, ∑ n ∈ Icc (k + 1) (k + H), mrtPrimeSquareCount P n :=
      (mul_sum _ _ _).symm
    _ ≤ A * ((H : ℝ) * ∑ n ∈ Icc 1 (X + H), mrtPrimeSquareCount P n) :=
      mul_le_mul_of_nonneg_left (minor_arc_window_mass X H _ (mrtPrimeSquareCount_nonneg P)) hA
    _ ≤ A * ((H : ℝ) * ((X + H : ℕ) * ∑ p ∈ P, 1 / (p : ℝ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact mul_le_mul_of_nonneg_left (minor_arc_prime_square_mass P hP (X + H)) (Nat.cast_nonneg H)
    _ = _ := by push_cast; ring

end TwoPointCorrelations

end OAI
end U36_11

section U36_12
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_prime_cofactor_expansion (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hδ2 : δ ≤ 2) {p : ℕ} (hp : p ∈ P) (hp0 : 0 < p)
    (A B : ℕ → ℂ) (t : ℝ) :
    mrtDirichletAtom A p t * mrtCofactorPolynomial P B N (L p) t =
      ∑ n ∈ Icc 1 (4 * N), if p ∣ n then
        if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
          ((A p * B (n / p)) / (n : ℂ) *
            Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I)) /
              ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ)
        else 0
      else 0 := by
  let F : ℕ → ℂ := fun n => A p * B (n / p)
  let G : ℕ → ℂ := fun n =>
    if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
      mrtDirichletAtom F n t / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ)
    else 0
  have he := divisibility_positivePrefix G p (4 * N) hp0
  simp only [positivePrefix_eq_Icc, natDivisibilityIndicator, ite_mul, one_mul, zero_mul] at he
  change _ = ∑ n ∈ Icc 1 (4 * N), if p ∣ n then G n else 0
  rw [he]
  have hrange : Icc 1 (4 * N / p) ⊆ Icc 1 (4 * N) := by
    intro m hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)⟩
  have hf (m : ℕ) : F (p * m) = A p * B m := by
    dsimp [F]
    rw [Nat.mul_div_cancel_left m hp0]
  have hexpand : (∑ m ∈ Icc 1 (4 * N / p), G (p * m)) =
      ∑ m ∈ Icc 1 (4 * N), G (p * m) := by
    apply sum_subset hrange
    intro m hm hout
    dsimp only [G]
    rw [Nat.mul_div_cancel_left m hp0]
    apply ite_eq_right
    intro hw
    have hpm := (mrt_coarse_window_support hδ (show (0 : ℝ) ≤ m by positivity)
      (hL p hp).1 (hL p hp).2 rfl hw).2
    have hmul : (p : ℝ) * m ≤ (4 * N : ℕ) := by
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      push_cast
      nlinarith
    have hnat : p * m ≤ 4 * N := by exact_mod_cast hmul
    exact hout (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (Nat.le_div_iff_mul_le hp0).mpr (by simpa only [Nat.mul_comm] using hnat)⟩)
  rw [hexpand]
  unfold mrtCofactorPolynomial
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  dsimp only [G]
  rw [Nat.mul_div_cancel_left m hp0]
  by_cases hw : (N : ℝ) < L p * m ∧ L p * m ≤ 2 * N
  · rw [ite_eq_left hw, ite_eq_left hw,
      mrt_dirichlet_atom_mul_of_product F A B hp0 (mem_Icc.mp hm).1 (hf m)]
    ring
  · simp only [ite_eq_right hw, mul_zero]

noncomputable def mrtPrimeExtractionError (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (C A B : ℕ → ℂ) : ℕ → ℂ :=
  mrtPrimeProductError P
    (fun p n => (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N)
    C A B

lemma mrt_prime_extraction_error_zero (P : Finset ℕ) (L : ℕ → ℝ)
    (hL : ∀ p ∈ P, L p ≤ p) (N : ℕ) (C A B : ℕ → ℂ)
    {n : ℕ} (hn : n ≤ N) : mrtPrimeExtractionError P L N C A B n = 0 := by
  unfold mrtPrimeExtractionError mrtPrimeProductError
  apply sum_eq_zero
  intro p hp
  apply ite_eq_right
  rintro ⟨hd, hlo, _⟩
  have hprod : L p * (n / p : ℕ) ≤ (n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (hL p hp) (show (0 : ℝ) ≤ (n / p : ℕ) by positivity)
    simpa only [← Nat.cast_mul, Nat.mul_div_cancel' hd] using hh
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn
  linarith

theorem mrt_general_prime_factorization (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (C A B : ℕ → ℂ) (t : ℝ) :
    mrtCoarsePolynomial P L N C t -
      (∑ p ∈ P, mrtDirichletAtom A p t * mrtCofactorPolynomial P B N (L p) t) =
      mrtExponentialPolynomial (Ioc N (4 * N))
        (fun n => mrtPrimeExtractionError P L N C A B n / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  have hex : (∑ p ∈ P, mrtDirichletAtom A p t * mrtCofactorPolynomial P B N (L p) t) =
      ∑ p ∈ P, ∑ n ∈ Icc 1 (4 * N), if p ∣ n then
        if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
          ((A p * B (n / p)) / (n : ℂ) *
            Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I)) /
              ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ)
        else 0
      else 0 := by
    apply sum_congr rfl
    intro p hp
    exact mrt_prime_cofactor_expansion P L N hδ hL hδ2 hp (hP p hp).pos A B t
  rw [mrt_coarse_polynomial_prime_sum, hex, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  unfold mrtExponentialPolynomial
  calc
    _ = ∑ n ∈ Icc 1 (4 * N),
        (mrtPrimeExtractionError P L N C A B n / (n : ℂ)) *
          Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
      apply sum_congr rfl
      intro n _
      unfold mrtPrimeExtractionError mrtPrimeProductError
      rw [sum_div, sum_mul]
      apply sum_congr rfl
      intro p _
      by_cases hd : p ∣ n
      · by_cases hw : (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N
        · simp only [hd, hw, ite_true, and_self, mrtDirichletAtom]
          ring
        · simp only [hd, hw, ite_true, ite_false, and_false, sub_self, zero_div, zero_mul]
      · simp only [hd, false_and, ite_false, sub_self, zero_div, zero_mul]
    _ = _ := by
      symm
      apply sum_subset
      · intro n hn
        exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩
      · intro n hn hnot
        have hnN : n ≤ N := by
          by_contra h
          exact hnot (mem_Ioc.mpr ⟨by omega, (mem_Icc.mp hn).2⟩)
        dsimp only
        rw [mrt_prime_extraction_error_zero P L (fun p hp => (hL p hp).1) N C A B hnN]
        simp

theorem mrt_general_prime_factorization_mean (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (C A B : ℕ → ℂ) (hC : OneBounded C) (hA : OneBounded A) (hB : OneBounded B)
    (hproduct : ∀ p ∈ P, ∀ m, 0 < m → ¬p ∣ m → C (p * m) = A p * B m)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtCoarsePolynomial P L N C t -
      (∑ p ∈ P, mrtDirichletAtom A p t * mrtCofactorPolynomial P B N (L p) t)‖ ^ 2) ≤
      512 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  simp_rw [mrt_general_prime_factorization P hP L N hδ hδ2 hL C A B]
  apply mrt_prime_square_broad_mean P hP _ hN _ hT
  intro n hn
  exact mrt_prime_product_error_bound P hP _ C A B hC hA hB hproduct
    (hN.trans (mem_Ioc.mp hn).1)

end TwoPointCorrelations

end OAI
end U36_12

section U36_13
namespace OAI

namespace TwoPointCorrelations

open Filter Problem337

lemma sieve_pair_scale_algebra {C x L l S n : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hL : 0 < L) (hl : 0 < l)
    (hS : 1 ≤ S) (_hn : 0 ≤ n) (hnx : n ≤ 4 * x) (hLl : L ≤ 16 * l) :
    C * n * S / l ^ 2 + x / L ^ 2 ≤ (1024 * C + 1) * x * S / L ^ 2 := by
  have hS0 : 0 ≤ S := by linarith
  have hLsq : L ^ 2 ≤ 256 * l ^ 2 := by nlinarith
  have hratio : 1 / l ^ 2 ≤ 256 / L ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hl) (sq_pos_of_pos hL)).mpr
    nlinarith
  have hnS : C * n * S ≤ 4 * C * x * S := by
    nlinarith [mul_le_mul_of_nonneg_right hnx (mul_nonneg hC hS0)]
  have hxS : x ≤ x * S := by nlinarith
  calc
    _ = (C * n * S) * (1 / l ^ 2) + x / L ^ 2 := by ring
    _ ≤ (4 * C * x * S) * (256 / L ^ 2) + (x * S) / L ^ 2 := by
      apply add_le_add
      · exact mul_le_mul hnS hratio (by positivity) (by positivity)
      · exact div_le_div_of_nonneg_right hxS (sq_nonneg _)
    _ = _ := by ring

theorem sieve_goldbach_pairs_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      1 ≤ x ∧ 1 ≤ Real.log x ∧ ∀ N : ℕ, N ≠ 0 → 2 ∣ N → (N : ℝ) ≤ 4 * x →
        ((PrimePairSieve.primePairs N).card : ℝ) ≤
          C * x * sieveSingularFactor N / Real.log x ^ 2 := by
  obtain ⟨C, hC, hpairs⟩ := sieve_goldbach_pairs_finite
  refine ⟨1024 * C + 1, by positivity, ?_⟩
  filter_upwards [sieve_power_cutoff_eventually (8 * (halaszMertensConstant + Real.log 2))]
    with x hx
  obtain ⟨hx1, hxlog, hz2, hzscale, hzlog, hzerr⟩ := hx
  refine ⟨hx1, hxlog, ?_⟩
  intro N hN0 hN hNx
  let z := ⌊x ^ (1 / 8 : ℝ)⌋₊
  have hzlogpos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have he := hpairs N z hN hN0 hz2 hzscale
  have halg := sieve_pair_scale_algebra hC.le (by linarith : 0 ≤ x)
    (by linarith : 0 < Real.log x) hzlogpos (sieve_singular_factor_one_le N)
    (Nat.cast_nonneg N) hNx hzlog
  linarith

end TwoPointCorrelations

end OAI
end U36_13

section U36_14
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma halasz_eventually_correction_scale (X₀ : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      let W := ⌈Real.log x ^ 4⌉₊
      2 ≤ W ∧ X₀ ≤ (W : ℝ) ∧ (W : ℝ) ^ 2 ≤ x ∧
      (W : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / Real.log x ∧
      2 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 8)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 X₀))
  have hll := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall, hlog, hll] with x hx hs hl hll
  let ℓ := Real.log x
  let W := ⌈ℓ ^ 4⌉₊
  have hℓ2 : 2 ≤ ℓ := (le_max_left _ _).trans hl
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hp : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
  have hlow : ℓ ^ 4 ≤ (W : ℝ) := Nat.le_ceil _
  have hhigh : (W : ℝ) ≤ 2 * ℓ ^ 4 := by
    have hh : (W : ℝ) < ℓ ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hℓle : ℓ ≤ ℓ ^ 4 := le_self_pow₀ hℓ1 (by norm_num : (4 : ℕ) ≠ 0)
  have hW2 : 2 ≤ W := by exact_mod_cast hℓ2.trans (hℓle.trans hlow)
  have hWX : X₀ ≤ (W : ℝ) := ((le_max_right _ _).trans hl).trans (hℓle.trans hlow)
  dsimp only [id] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hℓ0.le 8),
    Real.norm_eq_abs, abs_of_pos hx] at hs
  have hWs : (W : ℝ) ^ 2 ≤ x := by
    calc
      _ ≤ (2 * ℓ ^ 4) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hhigh 2
      _ = 4 * ℓ ^ 8 := by ring
      _ ≤ x := by linarith
  have htail : (W : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / ℓ := by
    calc
      _ ≤ (ℓ ^ 4) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hℓ0 4) hlow (by norm_num)
      _ = 1 / ℓ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
        norm_num
        rw [Real.rpow_neg_one]
  exact ⟨hW2, hWX, hWs, htail, hℓ2, hll⟩

lemma halasz_correction_quotient {N W d : ℕ} (hW : 2 ≤ W) (hd : 0 < d)
    (hdW : d ≤ W) (hWN : W ^ 2 ≤ N) :
    W ≤ N / d ∧ N / d ≤ N ∧ N ≤ (N / d) ^ 3 := by
  have hWpos : 0 < W := by omega
  have hWd : W * d ≤ N := (Nat.mul_le_mul_left W hdW).trans (by simpa [pow_two] using hWN)
  have hWq : W ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr hWd
  have hq : 2 ≤ N / d := hW.trans hWq
  have hdq : d ≤ N / d := hdW.trans hWq
  have hn := Nat.lt_mul_div_succ N hd
  refine ⟨hWq, Nat.div_le_self N d, ?_⟩
  have htwo : N / d + 1 ≤ (N / d) ^ 2 := by nlinarith
  calc
    N ≤ d * (N / d + 1) := hn.le
    _ ≤ (N / d) * ((N / d) ^ 2) := Nat.mul_le_mul hdq htwo
    _ = (N / d) ^ 3 := by ring

end TwoPointCorrelations

end OAI
end U36_14

section U36_15
namespace OAI

namespace TwoPointCorrelations

lemma halasz_numerical_errors {N m : ℕ} {C H : ℝ}
    (hN : 3 ≤ N) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hlog : 1 ≤ Real.log (N : ℝ)) (hm : 0 < m)
    (hml : (m : ℝ) ≤ 2 * ((N : ℝ) / Real.log (N : ℝ) ^ 4))
    (hmu : ((N : ℝ) + 1 / 2) / m ≤ 2 * Real.log (N : ℝ) ^ 4) :
    C * N * (H * Real.log N) * Real.log N /
        (((m : ℝ) / ((N : ℝ) + 1 / 2)) * Real.log N ^ 8) +
      C * m * Real.log (3 * N) ^ 2 ≤ (2 * C * H + 8 * C) * N := by
  let ℓ := Real.log (N : ℝ)
  have hℓ : 1 ≤ ℓ := hlog
  have hℓ0 : 0 < ℓ := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfac : ℓ ^ 2 * (((N : ℝ) + 1 / 2) / m) ≤ 2 * ℓ ^ 8 := by
    calc
      _ ≤ ℓ ^ 2 * (2 * ℓ ^ 4) := mul_le_mul_of_nonneg_left hmu (sq_nonneg _)
      _ = 2 * ℓ ^ 6 := by ring
      _ ≤ 2 * ℓ ^ 8 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hℓ (by norm_num : (6 : ℕ) ≤ 8)) (by norm_num)
  have hfacdiv : ℓ ^ 2 * (((N : ℝ) + 1 / 2) / m) / ℓ ^ 8 ≤ 2 :=
    (div_le_iff₀ (pow_pos hℓ0 8)).mpr hfac
  have htail : C * N * (H * ℓ) * ℓ /
      (((m : ℝ) / ((N : ℝ) + 1 / 2)) * ℓ ^ 8) ≤ 2 * C * H * N := by
    calc
      _ = (C * N * H) * (ℓ ^ 2 * (((N : ℝ) + 1 / 2) / m) / ℓ ^ 8) := by
        field_simp
      _ ≤ (C * N * H) * 2 := mul_le_mul_of_nonneg_left hfacdiv (by positivity)
      _ = _ := by ring
  have hlog3 : 0 ≤ Real.log (3 * (N : ℝ)) := by
    apply Real.log_nonneg
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlog3u : Real.log (3 * (N : ℝ)) ≤ 2 * ℓ := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    have : Real.log 3 ≤ ℓ := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    linarith
  have hboundary : C * m * Real.log (3 * (N : ℝ)) ^ 2 ≤ 8 * C * N := by
    calc
      _ ≤ C * (2 * ((N : ℝ) / ℓ ^ 4)) * (2 * ℓ) ^ 2 := by gcongr
      _ = 8 * C * N / ℓ ^ 2 := by field_simp; ring
      _ ≤ 8 * C * N := div_le_self (by positivity) (one_le_pow₀ hℓ)
  change C * N * (H * ℓ) * ℓ /
      (((m : ℝ) / ((N : ℝ) + 1 / 2)) * ℓ ^ 8) +
      C * m * Real.log (3 * (N : ℝ)) ^ 2 ≤ _
  linarith

end TwoPointCorrelations

end OAI
end U36_15

section U36_16
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical 

lemma mrt_character_shifted_factor {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t eps : ℝ) {p : ℕ} (hp : p≠0) :
    χ p*(p:ℂ)^(-(1+(eps:ℂ)-(t:ℂ)*Complex.I)) =
      (characterTwist χ t p/(p:ℂ))*(Real.exp (-eps*Real.log (p:ℝ)):ℂ) := by
  have hpC : (p:ℂ)≠0 := by exact_mod_cast hp
  have he : -(1+(eps:ℂ)-(t:ℂ)*Complex.I) =
      -1+(-(eps:ℂ)+(t:ℂ)*Complex.I) := by ring
  rw [he,Complex.cpow_add _ _ hpC,Complex.cpow_neg_one,
    Complex.cpow_def_of_ne_zero hpC,← Complex.natCast_log]
  have hs : (Real.log (p:ℝ):ℂ)*(-(eps:ℂ)+(t:ℂ)*Complex.I) =
      (-eps*Real.log (p:ℝ):ℝ)+((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [hs,Complex.exp_add,← Complex.ofReal_exp]
  unfold characterTwist
  ring

theorem mrt_character_shifted_euler_limit {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {eps : ℝ} (heps : 0<eps) :
    Tendsto (fun N : ℕ => mrtCharacterShiftedEuler χ t eps (primesUpTo N)) atTop
      (nhds (LSeries (fun n : ℕ => (χ n : ℂ)) (1+(eps:ℂ)-(t:ℂ)*Complex.I))) := by
  have hs : 1<(1+(eps:ℂ)-(t:ℂ)*Complex.I).re := by
    simpa using heps
  have hh := χ.LSeries_eulerProduct hs
  have hN : Tendsto (fun N : ℕ => N+1) atTop atTop := tendsto_add_atTop_nat 1
  convert hh.comp hN using 1
  funext N
  change (∏ p ∈ primesUpTo N,
    (1-(characterTwist χ t p/(p:ℂ))*(Real.exp (-eps*Real.log (p:ℝ)):ℂ))⁻¹) = _
  change _ = ∏ p ∈ primesUpTo N,
    (1-χ p*(p:ℂ)^(-(1+(eps:ℂ)-(t:ℂ)*Complex.I)))⁻¹
  apply prod_congr rfl
  intro p hp
  rw [mrt_character_shifted_factor χ t eps (mem_filter.mp hp).2.ne_zero]

theorem mrt_character_LSeries_log_norm {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    Summable (fun p : Nat.Primes => -Complex.log (1-χ p*(p:ℂ)^(-s))) ∧
    Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) s‖ =
      ∑' p : Nat.Primes, -(Complex.log (1-χ p*(p:ℂ)^(-s))).re := by
  have hsum := (summable_dirichletSummand χ hs).of_norm.clog_one_sub.neg.subtype Nat.Prime
  have heq : (fun p : Nat.Primes =>
      -Complex.log (1-dirichletSummandHom χ (Complex.ne_zero_of_one_lt_re hs) p)) =
      (fun p : Nat.Primes => -Complex.log (1-χ p*(p:ℂ)^(-s))) := rfl
  change Summable (fun p : Nat.Primes =>
    -Complex.log (1-dirichletSummandHom χ (Complex.ne_zero_of_one_lt_re hs) p)) at hsum
  rw [heq] at hsum
  refine ⟨hsum,?_⟩
  rw [← χ.LSeries_eulerProduct_exp_log hs,Complex.norm_exp,Real.log_exp,
    Complex.re_tsum hsum]
  congr 1

end TwoPointCorrelations

end OAI
end U36_16

section U36_17
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_finite_exp_sum (S : Finset ℕ) :
    (∑ k ∈ S, Real.exp (-(k:ℝ)))≤2 := by
  let r : ℝ := Real.exp (-1)
  have hr0 : 0≤r := (Real.exp_pos _).le
  have hr1 : r<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr2 : r≤1/2 := by
    dsimp only [r]
    rw [Real.exp_neg,inv_eq_one_div]
    exact (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith [Real.add_one_le_exp 1])
  have he (k : ℕ) : Real.exp (-(k:ℝ))=r^k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  calc
    _ ≤ ∑' k : ℕ, r^k :=
      (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum S (by intros; positivity)
    _ = (1-r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
    _ ≤ 2 := by
      rw [inv_eq_one_div]
      exact (div_le_iff₀ (by linarith : 0<1-r)).mpr (by linarith)

theorem mrt_character_prime_tail_bound {X : ℕ} (hX : 1≤Real.log (X:ℝ))
    (S : Finset ℕ) (hS : ∀ p∈S, p.Prime ∧ X<p) :
    (∑ p ∈ S, Real.exp (-Real.log (p:ℝ)/Real.log (X:ℝ))/(p:ℝ)) ≤
      4+4*halaszMertensConstant := by
  let L : ℝ := Real.log (X:ℝ)
  let bin : ℕ → ℕ := fun p => ⌊Real.log (p:ℝ)/L⌋₊
  let K := S.image bin
  have hL : 1≤L := hX
  have hL0 : 0<L := by linarith
  have hC : 0≤halaszMertensConstant := halaszMertensConstant_nonneg
  have hpdata (p : ℕ) (hp : p∈S) :
      0<(p:ℝ) ∧ L<Real.log (p:ℝ) ∧
      (bin p:ℝ)*L≤Real.log (p:ℝ) ∧
      Real.log (p:ℝ)<((bin p:ℝ)+1)*L ∧ 1≤bin p := by
    have hp0 : (0:ℝ)<p := by exact_mod_cast (hS p hp).1.pos
    have hXp : (X:ℝ)<p := by exact_mod_cast (hS p hp).2
    have hX0 : (0:ℝ)<X := by
      by_contra hh
      have hx : X=0 := by exact_mod_cast (le_antisymm (le_of_not_gt hh) (Nat.cast_nonneg X))
      norm_num [hx] at hX
    have hlog : L<Real.log (p:ℝ) := Real.strictMonoOn_log hX0 hp0 hXp
    have hratio : 1<Real.log (p:ℝ)/L := (lt_div_iff₀ hL0).mpr (by simpa using hlog)
    have hlo := Nat.floor_le (show 0≤Real.log (p:ℝ)/L by linarith)
    have hhi := Nat.lt_floor_add_one (Real.log (p:ℝ)/L)
    refine ⟨hp0,hlog,?_,?_,?_⟩
    · exact (le_div_iff₀ hL0).mp hlo
    · exact (div_lt_iff₀ hL0).mp hhi
    · exact (Nat.one_le_floor_iff _).mpr hratio.le
  have hbin (k : ℕ) (hk : k∈K) :
      (∑ p ∈ S.filter (fun p => bin p=k), Real.log (p:ℝ)/(p:ℝ))≤
        2*L+2*halaszMertensConstant := by
    obtain ⟨p,hp,hpk⟩ := mem_image.mp hk
    have hk1 : (1:ℝ)≤k := by exact_mod_cast (hpk ▸ (hpdata p hp).2.2.2.2)
    have ha : 1≤Real.exp (((k:ℝ)-1)*L) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hL0.le)
    have hab : Real.exp (((k:ℝ)-1)*L)≤Real.exp (((k:ℝ)+1)*L) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsub : S.filter (fun p => bin p=k) ⊆
        mrtPrimeBand (Real.exp (((k:ℝ)-1)*L)) (Real.exp (((k:ℝ)+1)*L)) := by
      intro p hp
      obtain ⟨hp,hpk⟩ := mem_filter.mp hp
      obtain ⟨hp0,_,hlo,hhi,_⟩ := hpdata p hp
      rw [hpk] at hlo hhi
      have hlow : Real.exp (((k:ℝ)-1)*L)<(p:ℝ) := by
        rw [← Real.exp_log hp0]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      have hupp : (p:ℝ)≤Real.exp (((k:ℝ)+1)*L) := by
        rw [← Real.exp_log hp0]
        exact Real.exp_le_exp.mpr hhi.le
      apply mem_sdiff.mpr
      constructor
      · exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hupp),
          (hS p hp).1⟩
      · intro hh
        have hh' := (Nat.le_floor_iff (Real.exp_pos _).le).mp
          (mem_Iic.mp (mem_filter.mp hh).1)
        linarith
    calc
      _ ≤ ∑ p ∈ mrtPrimeBand (Real.exp (((k:ℝ)-1)*L))
          (Real.exp (((k:ℝ)+1)*L)), Real.log (p:ℝ)/(p:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (by
          intro p hp _
          have hp1 : (1:ℝ)≤p := by exact_mod_cast (mrtPrimeBand_prime hp).one_le
          exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p))
      _ ≤ _ := by
        have hh := halasz_prime_band_mass_le ha hab
        rw [Real.log_exp,Real.log_exp] at hh
        nlinarith
  have hterm (p : ℕ) (hp : p∈S) :
      Real.exp (-Real.log (p:ℝ)/L)/(p:ℝ)≤
        (Real.exp (-(bin p:ℝ))/L)*(Real.log (p:ℝ)/(p:ℝ)) := by
    obtain ⟨hp0,hlog,hlo,_,_⟩ := hpdata p hp
    have he : Real.exp (-Real.log (p:ℝ)/L)≤Real.exp (-(bin p:ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact (div_le_iff₀ hL0).mpr (by nlinarith)
    have hr : 1≤Real.log (p:ℝ)/L :=
      (le_div_iff₀ hL0).mpr (by simpa only [one_mul] using hlog.le)
    calc
      _ ≤ Real.exp (-(bin p:ℝ))/(p:ℝ) := div_le_div_of_nonneg_right he hp0.le
      _ ≤ (Real.exp (-(bin p:ℝ))/(p:ℝ))*(Real.log (p:ℝ)/L) :=
        le_mul_of_one_le_right (by positivity) hr
      _ = _ := by ring
  have hmap : ∀p∈S,bin p∈K := fun p hp => mem_image.mpr ⟨p,hp,rfl⟩
  calc
    _ ≤ ∑ p ∈ S, (Real.exp (-(bin p:ℝ))/L)*(Real.log (p:ℝ)/(p:ℝ)) :=
      sum_le_sum hterm
    _ = ∑ k ∈ K, (Real.exp (-(k:ℝ))/L)*
        ∑ p ∈ S.filter (fun p => bin p=k), Real.log (p:ℝ)/(p:ℝ) := by
      rw [← sum_fiberwise_of_maps_to hmap]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ ≤ ∑ k ∈ K, (Real.exp (-(k:ℝ))/L)*(2*L+2*halaszMertensConstant) :=
      sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hbin k hk) (by positivity))
    _ = ((2*L+2*halaszMertensConstant)/L)*∑ k ∈ K, Real.exp (-(k:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ ((2*L+2*halaszMertensConstant)/L)*2 :=
      mul_le_mul_of_nonneg_left (mrt_finite_exp_sum K) (by positivity)
    _ ≤ 4+4*halaszMertensConstant := by
      have hh : 2*L+2*halaszMertensConstant≤
          (2+2*halaszMertensConstant)*L := by
        nlinarith [halaszMertensConstant_nonneg]
      have hd := (div_le_iff₀ hL0).mpr hh
      nlinarith

end TwoPointCorrelations

end OAI
end U36_17

section U36_18
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem minor_arc_prime_difference_kernel (P : Finset ℕ) (N : ℕ)
    (hP : ∀ p ∈ P, p ≤ N) (α V : ℝ) (hV : 0 ≤ V) :
    (∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
      minorArcGeometricBound V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄))) ≤
      (Finset.addEnergy P P : ℝ) *
        ∑ n ∈ Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)),
          minorArcGeometricBound V (α * (n : ℝ)) := by
  let S := (P ×ˢ P) ×ˢ (P ×ˢ P)
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℤ := fun v =>
    ((v.1.1 : ℤ) + v.1.2) - ((v.2.1 : ℤ) + v.2.2)
  have hmap : ∀ v ∈ S, f v ∈ Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) := by
    rintro ⟨⟨p, q⟩, ⟨r, s⟩⟩ hv
    obtain ⟨hpq, hrs⟩ := mem_product.mp hv
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    obtain ⟨hr, hs⟩ := mem_product.mp hrs
    have := hP p hp
    have := hP q hq
    have := hP r hr
    have := hP s hs
    apply mem_Icc.mpr
    dsimp [f]
    omega
  have he := minor_arc_fiber_sum S (Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))) f
    (fun n => minorArcGeometricBound V (α * (n : ℝ)))
    (Finset.addEnergy P P : ℝ) hmap
    (fun n _ => minor_arc_geometric_nonneg hV _)
    (fun n _ => by
      have hh := (Nat.cast_le (α := ℝ)).mpr (minor_arc_prime_shifted_fiber P n)
      simpa only [S, f] using hh)
  convert he using 1
  dsimp [S, f]
  simp only [sum_product]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  congr 1
  push_cast
  ring

theorem minor_arc_prime_kernel_rational (P : Finset ℕ) (N : ℕ)
    (hP : ∀ p ∈ P, p ≤ N) (α V : ℝ) (hV : 0 ≤ V)
    (a : ℤ) (q : ℕ) (hq : 2 ≤ q) (hcop : IsCoprime (q : ℤ) a)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
      minorArcGeometricBound V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄))) ≤
      (Finset.addEnergy P P : ℝ) *
        (2 * (3 * (2 * (N : ℝ) + 1) / q + 1) *
          (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  have he := minor_arc_prime_difference_kernel P N hP α V hV
  have hk := minor_arc_signed_kernel (2 * N) q α V a hq hV hcop happrox
  have hs : (∑ n ∈ Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)),
      minorArcGeometricBound V (α * (n : ℝ))) =
      ∑ n ∈ Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ),
        minorArcGeometricBound V ((n : ℝ) * α) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_comm α]
  rw [hs] at he
  apply he.trans
  have hm := mul_le_mul_of_nonneg_left hk
    (Nat.cast_nonneg (Finset.addEnergy P P) : (0 : ℝ) ≤ _)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm

end TwoPointCorrelations

end OAI
end U36_18

section U36_19
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Set

theorem mrt_short_kernel_linear_height (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {C N T ε A : ℝ} (hC : ∀ t, F t ≤ C)
    (hN : 0 < N) (hT : 0 < T) (hTN : T ≤ N) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hsmall : ∀ v, T ≤ v → v ≤ N →
      (∫ t in -v..v, F t) ≤ ε*(v/T+1))
    (hglobal : ∀ v, N ≤ v → (∫ t in -v..v, F t) ≤ A*(v/N+1)) :
    (∫ t : ℝ, mrtShortKernel T t * F t) ≤ 6*ε+4*A*(T/N)^2 := by
  let G : ℝ → ℝ := fun t => mrtShortKernel T t * (F t+F (-t))
  have hKi := mrt_bounded_kernel_integrable F hF hFn hC T
  have hGi : Integrable G := by
    have he : G = fun t => mrtShortKernel T t*F t +
        (fun t => mrtShortKernel T t*F t) (-t) := by
      funext t
      simp only [G, mrtShortKernel, neg_sq]
      ring
    rw [he]
    exact hKi.add hKi.comp_neg
  have hGe : (∫ t : ℝ, mrtShortKernel T t * F t) = ∫ t in Ioi (0:ℝ), G t := by
    rw [mrt_integral_symmetric_halves _ hKi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [G, mrtShortKernel, neg_sq]
    ring
  have hGcont : Continuous G := (mrt_short_kernel_continuous T).mul
    (hF.add (hF.comp continuous_neg))
  have hlow : (∫ t in (0:ℝ)..T, G t) ≤ 2*ε := by
    have hfi : IntervalIntegrable (fun t => F t+F (-t)) volume 0 T :=
      (hF.add (hF.comp continuous_neg)).intervalIntegrable _ _
    have hm := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (hGcont.intervalIntegrable _ _) hfi
      (fun t _ => mul_le_of_le_one_left (add_nonneg (hFn _) (hFn _)) (min_le_left _ _))
    rw [mrt_symmetric_prefix F hF T] at hm
    apply hm.trans ((hsmall T le_rfl hTN).trans _)
    rw [div_self hT.ne']
    ring_nf
    exact le_rfl
  have hmid : (∫ t in T..N, G t) ≤ 4*ε := by
    have hratio := mrt_frequency_tail_finite F hF hFn hT le_rfl hTN hε hsmall
    have hct : ContinuousOn (fun t => (F t+F (-t))/t^2) (uIcc T N) := by
      apply (hF.add (hF.comp continuous_neg)).continuousOn.div
        (continuous_id.pow 2).continuousOn
      intro t ht
      rw [uIcc_of_le hTN] at ht
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hT ht.1))
    have hwi : IntervalIntegrable (fun t => T^2*((F t+F (-t))/t^2)) volume T N :=
      (hct.const_mul (T^2)).intervalIntegrable
    have hm := intervalIntegral.integral_mono_on (μ := volume) hTN
      (hGcont.intervalIntegrable _ _) hwi (fun t ht => by
          have ht0 := hT.trans_le ht.1
          have hk : mrtShortKernel T t ≤ T^2/t^2 :=
            (min_le_right _ _).trans (div_le_div_of_nonneg_left (sq_nonneg T)
              (sq_pos_of_pos ht0) (by linarith))
          calc
            G t ≤ (T^2/t^2)*(F t+F (-t)) :=
              mul_le_mul_of_nonneg_right hk (add_nonneg (hFn t) (hFn (-t)))
            _ = _ := by ring)
    rw [intervalIntegral.integral_const_mul] at hm
    calc
      _ ≤ T^2*(4*ε/(T*T)) := hm.trans
        (mul_le_mul_of_nonneg_left hratio (sq_nonneg _))
      _ = _ := by field_simp
  have htaili := mrt_bounded_square_tail_integrable F hF hFn hC hN
  have htail := mrt_frequency_tail_infinite F hF hFn hN le_rfl hA hglobal htaili
  have hhigh : (∫ t in Ioi N, G t) ≤ 4*A*(T/N)^2 := by
    have hm := setIntegral_mono_on hGi.integrableOn (htaili.const_mul (T^2))
      measurableSet_Ioi (fun t ht => by
        have ht0 := hN.trans ht
        have hk : mrtShortKernel T t ≤ T^2/t^2 :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_left (sq_nonneg T)
            (sq_pos_of_pos ht0) (by linarith))
        calc
          G t ≤ (T^2/t^2)*(F t+F (-t)) :=
            mul_le_mul_of_nonneg_right hk (add_nonneg (hFn t) (hFn (-t)))
          _ = _ := by ring)
    rw [integral_const_mul] at hm
    calc
      _ ≤ T^2*(4*A/(N*N)) := hm.trans (mul_le_mul_of_nonneg_left htail (sq_nonneg _))
      _ = _ := by ring
  rw [hGe, ← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := N)
    hGi.integrableOn hGi.integrableOn,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hGcont.intervalIntegrable 0 T) (hGcont.intervalIntegrable T N)]
  linarith

lemma mrt_linear_prefix_two_slopes {N T Q v A B : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hTN : T ≤ N) (hQ : 0 ≤ Q)
    (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A*(v/N+1)+B*(v*Q/N+1) ≤
      (A+B*(1+T*Q/N))*(v/T+1) := by
  have hdiv : v/N ≤ v/T := div_le_div_of_nonneg_left hv hT hTN
  have he : (1+T*Q/N)*(v/T+1)-(v*Q/N+1) = v/T+T*Q/N := by
    field_simp
    ring
  have hlin : v*Q/N+1 ≤ (1+T*Q/N)*(v/T+1) := by
    have hn : 0 ≤ v/T+T*Q/N := by positivity
    linarith
  calc
    _ ≤ A*(v/T+1)+B*((1+T*Q/N)*(v/T+1)) := add_le_add (mul_le_mul_of_nonneg_left (by linarith) hA)
        (mul_le_mul_of_nonneg_left hlin hB)
    _ = _ := by ring

theorem mrt_dyadic_kernel_linear_height (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Finset.Ioc N (2*N), ‖b n‖ ≤ 1)
    {T ε : ℝ} (hT : 0 < T) (hTN : T ≤ N) (hε : 0 ≤ ε)
    (hsmall : ∀ v, T ≤ v → v ≤ N →
      (∫ t in -v..v, ‖mrtDyadicPolynomial b N t‖^2) ≤ ε*(v/T+1)) :
    (∫ t : ℝ, mrtShortKernel T t * ‖mrtDyadicPolynomial b N t‖^2) ≤
      6*ε+64*Real.exp 1*(T/N)^2 := by
  let C : ℝ := (∑ n ∈ Finset.Ioc N (2*N), ‖b n‖*Real.exp (-Real.log (n:ℝ)))^2
  have he (t : ℝ) : mrtLogDirichlet (Finset.Ioc N (2*N)) b t =
      mrtDyadicPolynomial b N t :=
    mrt_log_dirichlet_polynomial _ (fun n hn =>
      lt_trans hN (Finset.mem_Ioc.mp hn).1) b t
  have hFc : Continuous (fun t => ‖mrtDyadicPolynomial b N t‖^2) :=
    (mrtExponentialPolynomial_continuous _ _ _).norm.pow 2
  have hbound (t : ℝ) : ‖mrtDyadicPolynomial b N t‖^2 ≤ C := by
    rw [← he]
    exact pow_le_pow_left₀ (norm_nonneg _) (mrt_log_dirichlet_norm _ _ t) 2
  have hm := mrt_short_kernel_linear_height _ hFc (fun _ => sq_nonneg _)
    hbound (by exact_mod_cast hN) hT hTN hε
    (by positivity : 0 ≤ 16*Real.exp 1) hsmall (fun v hv =>
      mrt_dyadic_mean_square b hN hb (lt_of_lt_of_le (by exact_mod_cast hN) hv))
  simpa only [show (4:ℝ)*(16*Real.exp 1) = 64*Real.exp 1 by ring] using hm

end TwoPointCorrelations

end OAI
end U36_19

section U36_20
namespace OAI

namespace J970

section

open Set
open scoped ComplexConjugate
namespace ErdosComplexCurveFactors
open ErdosCriticalGeometry ErdosImplicitCurvature ErdosAlgebraicCurve ErdosMarkedStrips

theorem nonreal_component_card_bound (F : MV ℂ) (hF : Irreducible F)
    (hdeg : 1 < F.totalDegree) (hreal : ¬RealScalable F) (S : ℝ) :
    (complexSquarePoints F S).card ≤ 2*F.totalDegree^3 := by
  have hnd := nonreal_not_dvd_conjugate F hF hreal
  obtain ⟨hfinite,hcard⟩ := irreducible_intersection_bound F (conjugate F) hF hdeg hnd
  have hmap : ∀ p ∈ (complexSquarePoints F S : Set (ℤ × ℤ)),
      complexIntPoint p ∈ intersectionPoints F (conjugate F) := by
    intro p hp
    have hz := ((mem_complexSquarePoints F S p).mp hp).2
    change MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0 ∧
      MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] (conjugate F) = 0
    refine ⟨hz,?_⟩
    simpa only [Complex.ofReal_intCast,hz,map_zero] using eval_conjugate_real F p.1 p.2
  have hc := ncard_le_ncard_of_injOn complexIntPoint hmap complexIntPoint_injective.injOn hfinite
  simp only [ncard_coe_finset] at hc
  calc
    _ ≤ _ := hc
    _ ≤ _ := hcard
    _ = 2*F.totalDegree^3 := by rw [conjugate_totalDegree]; ring

theorem realScalable_component_bound (F : MV ℂ) (hF : Irreducible F)
    (hdeg : 1 < F.totalDegree) (hreal : RealScalable F) (S : ℝ) (hS : 0 ≤ S) :
    ((complexSquarePoints F S).card : ℝ) ≤
      182*(F.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3)) := by
  obtain ⟨a,ha,R,rfl⟩ := hreal
  have hR := (scalar_irreducible_iff a ha (complexify R)).mp hF
  have hd : 1 < R.totalDegree := by
    simpa only [scalar_totalDegree a ha,complexify_totalDegree] using hdeg
  simpa only [complexSquare_scalar a ha,complexSquare_complexify,scalar_totalDegree a ha,
    complexify_totalDegree] using absolutely_irreducible_curve_lattice_bound R hR hd S hS

theorem irreducible_complex_curve_bound (F : MV ℂ) (hF : Irreducible F)
    (hdeg : 1 < F.totalDegree) (S : ℝ) (hS : 0 ≤ S) :
    ((complexSquarePoints F S).card : ℝ) ≤
      182*(F.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3)) := by
  by_cases hreal : RealScalable F
  · exact realScalable_component_bound F hF hdeg hreal S hS
  · have h := nonreal_component_card_bound F hF hdeg hreal S
    have hB : 1 ≤ 1+S^((2 : ℝ)/3) := le_add_of_nonneg_right (Real.rpow_nonneg hS _)
    calc
      ((complexSquarePoints F S).card : ℝ) ≤ 2*(F.totalDegree : ℝ)^3 := by exact_mod_cast h
      _ ≤ 182*(F.totalDegree : ℝ)^3 := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hB

end ErdosComplexCurveFactors

end

end J970

end OAI
end U36_20

section U36_21
namespace OAI

namespace TwoPointCorrelations

open Complex Finset
open scoped BigOperators Classical

noncomputable def modFivePhysicalPoint (t : ℝ) (z : ℂ) : ℂ :=
  (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z

noncomputable def modFiveRealDiskPoint (σ : ℝ) : ℂ :=
  (((2 / 3 : ℝ) * (σ - 2) : ℝ) : ℂ)

lemma modFivePhysicalPoint_real (σ t : ℝ) :
    modFivePhysicalPoint t (modFiveRealDiskPoint σ) =
      (σ : ℂ) + Complex.I * (t : ℂ) := by
  unfold modFivePhysicalPoint modFiveRealDiskPoint
  push_cast
  ring

lemma modFiveNormalizedLFunction_deriv (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) (z : ℂ) :
    deriv (modFiveNormalizedLFunction χ t) z =
      (deriv (DirichletCharacter.LFunction χ) (modFivePhysicalPoint t z) * (3 / 2 : ℂ)) /
        DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) := by
  have ha : HasDerivAt (modFivePhysicalPoint t) (3 / 2 : ℂ) z := by
    exact (hasDerivAt_const_mul (3 / 2 : ℂ)).const_add
      ((2 : ℂ) + Complex.I * (t : ℂ))
  exact (((DirichletCharacter.differentiable_LFunction hχ _).hasDerivAt.comp z ha).div_const
    (DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)))).deriv

lemma modFiveNormalized_logderiv_eq (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) (z : ℂ)
    (hn : DirichletCharacter.LFunction χ (modFivePhysicalPoint t z) ≠ 0) :
    deriv (modFiveNormalizedLFunction χ t) z / modFiveNormalizedLFunction χ t z =
      (3 / 2 : ℂ) *
        (deriv (DirichletCharacter.LFunction χ) (modFivePhysicalPoint t z) /
          DirichletCharacter.LFunction χ (modFivePhysicalPoint t z)) := by
  have hc : DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  rw [modFiveNormalizedLFunction_deriv χ hχ]
  change (_ / _) / (DirichletCharacter.LFunction χ (modFivePhysicalPoint t z) / _) = _
  field_simp [hn, hc]

lemma modFiveNormalizedZeros_physical_zero (χ : DirichletCharacter ℂ 5)
    (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    DirichletCharacter.LFunction χ (modFivePhysicalPoint t ρ) = 0 := by
  have hzero : modFiveNormalizedLFunction χ t ρ = 0 := hρ.2
  have hc : DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num)
  exact (div_eq_zero_iff.mp hzero).resolve_right hc

lemma modFiveNormalizedZeros_re (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    ρ.re < -(2 / 3 : ℝ) := by
  by_contra! h
  have hs : 1 ≤ (modFivePhysicalPoint t ρ).re := by
    norm_num [modFivePhysicalPoint, Complex.mul_re]
    linarith
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs
    (modFiveNormalizedZeros_physical_zero χ t hρ)

lemma modFiveRealDiskPoint_norm {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    ‖modFiveRealDiskPoint σ‖ ≤ 3 / 4 := by
  rw [modFiveRealDiskPoint, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith

lemma modFive_zeroTerm_re_nonneg (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {σ : ℝ} (hσ : 1 < σ)
    {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    0 ≤ (((analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat : ℂ) /
      (modFiveRealDiskPoint σ - ρ)).re := by
  have hr := modFiveNormalizedZeros_re χ hχ t hρ
  have hd : 0 ≤ (modFiveRealDiskPoint σ - ρ).re := by
    simp only [Complex.sub_re, modFiveRealDiskPoint, Complex.ofReal_re]
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)

theorem modFive_neg_logderiv_re_le (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (2 / 3 : ℝ) * modFiveLogDerivativeConstant *
          Real.log (8 * modFiveInverseConstant * (|t| + 4)) := by
  let z := modFiveRealDiskPoint σ
  have hp : DirichletCharacter.LFunction χ (modFivePhysicalPoint t z) ≠ 0 := by
    rw [modFivePhysicalPoint_real]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hσ.le)
  have hn : modFiveNormalizedLFunction χ t z ≠ 0 := by
    exact div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have he := modFiveNormalized_logderiv χ hχ t (modFiveRealDiskPoint_norm hσ hσ2) hn
  have hre := (Complex.abs_re_le_norm _).trans he
  have hs : 0 ≤ ∑ ρ ∈ (modFiveNormalizedZeros_finite χ hχ t).toFinset,
      (((analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat : ℂ) / (z - ρ)).re := by
    apply sum_nonneg
    intro ρ hρ
    exact modFive_zeroTerm_re_nonneg χ hχ t hσ
      ((modFiveNormalizedZeros_finite χ hχ t).mem_toFinset.mp hρ)
  rw [Complex.sub_re, Complex.re_sum] at hre
  have hlow := (abs_le.mp hre).1
  rw [modFiveNormalized_logderiv_eq χ hχ t z hp, modFivePhysicalPoint_real] at hlow
  norm_num [Complex.mul_re] at hlow
  simp only [neg_div, Complex.neg_re]
  nlinarith

lemma modFive_zero_multiplicity_pos (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    1 ≤ (analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat := by
  have hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (modFiveNormalizedLFunction χ t) z := by
    intro z _
    exact (modFiveNormalizedLFunction_differentiable χ hχ t).analyticAt z
  have hf0 : modFiveNormalizedLFunction χ t 0 ≠ 0 := by
    rw [modFiveNormalizedLFunction_zero]
    exact one_ne_zero
  have hfinite := Erdos970.lem_m_rho_is_nat (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (modFiveNormalizedLFunction χ t) hf hf0
    (by norm_num) ρ hρ
  have hpos := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (modFiveNormalizedLFunction χ t) hf hf0
    (by norm_num) ρ hρ
  simpa using ENat.toNat_le_toNat hpos hfinite

lemma modFive_real_zero_mem (χ : DirichletCharacter ℂ 5)
    (t : ℝ) {β : ℝ} (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    modFiveRealDiskPoint β ∈ modFiveNormalizedZeros χ t := by
  have hn : ‖modFiveRealDiskPoint β‖ ≤ 7 / 8 := by
    rw [modFiveRealDiskPoint, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  refine ⟨by simpa using hn, ?_⟩
  change DirichletCharacter.LFunction χ
    (modFivePhysicalPoint t (modFiveRealDiskPoint β)) / _ = 0
  rw [modFivePhysicalPoint_real, hzero, zero_div]

lemma modFive_zero_sum_lower (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (t : ℝ) {σ β : ℝ} (hσ : 1 < σ) (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (3 / 2 : ℝ) / (σ - β) ≤
      ∑ ρ ∈ (modFiveNormalizedZeros_finite χ hχ t).toFinset,
        (((analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat : ℂ) /
          (modFiveRealDiskPoint σ - ρ)).re := by
  let w := modFiveRealDiskPoint β
  have hw := modFive_real_zero_mem χ t hβ hβ1 hzero
  have hm := modFive_zero_multiplicity_pos χ hχ t hw
  have hd0 : 0 < σ - β := by linarith
  have hd : 0 < (2 / 3 : ℝ) * (σ - β) := mul_pos (by norm_num) hd0
  have hdiff : modFiveRealDiskPoint σ - w =
      (((2 / 3 : ℝ) * (σ - β) : ℝ) : ℂ) := by
    dsimp [w, modFiveRealDiskPoint]
    push_cast
    ring
  have hterm : (3 / 2 : ℝ) / (σ - β) ≤
      (((analyticOrderAt (modFiveNormalizedLFunction χ t) w).toNat : ℂ) /
        (modFiveRealDiskPoint σ - w)).re := by
    rw [hdiff]
    change (3 / 2 : ℝ) / (σ - β) ≤
      ((((analyticOrderAt (modFiveNormalizedLFunction χ t) w).toNat : ℝ) : ℂ) /
        (((2 / 3 : ℝ) * (σ - β) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]
    calc
      _ = 1 / ((2 / 3 : ℝ) * (σ - β)) := by field_simp [ne_of_gt hd0]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hm) hd.le
  exact hterm.trans (single_le_sum
    (fun ρ hρ => modFive_zeroTerm_re_nonneg χ hχ t hσ
      ((modFiveNormalizedZeros_finite χ hχ t).mem_toFinset.mp hρ))
    ((modFiveNormalizedZeros_finite χ hχ t).mem_toFinset.mpr hw))

set_option maxHeartbeats 1600000 in
theorem modFive_neg_logderiv_re_le_of_zero (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {σ β : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2)
    (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (2 / 3 : ℝ) * modFiveLogDerivativeConstant *
          Real.log (8 * modFiveInverseConstant * (|t| + 4)) - 1 / (σ - β) := by
  let z := modFiveRealDiskPoint σ
  have hp : DirichletCharacter.LFunction χ (modFivePhysicalPoint t z) ≠ 0 := by
    rw [modFivePhysicalPoint_real]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hσ.le)
  have hn : modFiveNormalizedLFunction χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have he := modFiveNormalized_logderiv χ hχ t (modFiveRealDiskPoint_norm hσ hσ2) hn
  have hre := (Complex.abs_re_le_norm _).trans he
  have hs := modFive_zero_sum_lower χ hχ t hσ hβ hβ1 hzero
  have hfrac : (3 / 2 : ℝ) / (σ - β) = (3 / 2 : ℝ) * (1 / (σ - β)) := by ring
  rw [hfrac] at hs
  rw [Complex.sub_re, Complex.re_sum] at hre
  have hlow := (abs_le.mp hre).1
  rw [modFiveNormalized_logderiv_eq χ hχ t z hp, modFivePhysicalPoint_real] at hlow
  norm_num [Complex.mul_re] at hlow
  simp only [neg_div, Complex.neg_re]
  nlinarith

end TwoPointCorrelations

end OAI
end U36_21

section U36_22
namespace OAI

namespace TwoPointCorrelations

open Complex Finset ArithmeticFunction
open scoped BigOperators

lemma modFive_smoothed_scale (χ : DirichletCharacter ℂ 5) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * modFiveSmoothedPsi χ x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n * ((x - (n : ℝ) : ℝ) : ℂ) := by
  rw [modFiveSmoothedPsi, mul_sum]
  apply sum_congr rfl
  intro n hn
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast
  field_simp

lemma modFive_smoothed_difference (χ : DirichletCharacter ℂ 5) {x : ℝ}
    (hx : 0 < x) (m : ℕ) :
    (((x + m : ℝ) : ℂ) * modFiveSmoothedPsi χ (x + m) -
      (x : ℂ) * modFiveSmoothedPsi χ x) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n) +
        ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
          modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
  rw [modFive_smoothed_scale χ (by positivity), modFive_smoothed_scale χ hx.ne',
    Nat.floor_add_natCast hx.le]
  have hsplit (f : ℕ → ℂ) :
      (∑ n ∈ Icc 1 (⌊x⌋₊ + m), f n) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, f n) + (∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), f n) := by
    simpa only [Ico_add_one_right_eq_Icc] using
      (sum_Ico_consecutive f (by omega : 1 ≤ ⌊x⌋₊ + 1)
        (by omega : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ + m) + 1)).symm
  rw [hsplit]
  have hmain :
      (∑ n ∈ Icc 1 ⌊x⌋₊,
        modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)) -
      (∑ n ∈ Icc 1 ⌊x⌋₊,
        modFiveMangoldtTwist χ n * ((x - (n : ℝ) : ℝ) : ℂ)) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n) := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro n hn
    push_cast
    ring
  linear_combination hmain

lemma modFive_mangoldt_norm_le_log (χ : DirichletCharacter ℂ 5) (n : ℕ) : ‖modFiveMangoldtTwist χ n‖ ≤ Real.log (n : ℝ) := by
  unfold modFiveMangoldtTwist
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) vonMangoldt_nonneg).trans
    (by simpa using (vonMangoldt_le_log (n := n)))

lemma modFive_smoothed_remainder (χ : DirichletCharacter ℂ 5) {x : ℝ}
    (hx : 0 < x) (m : ℕ) :
    ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
      modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
        (m : ℝ) ^ 2 * Real.log (x + m) := by
  have hy : 0 < x + (m : ℝ) := by positivity
  have hpoint (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
        Real.log (x + m) * m := by
    obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hnx : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hnlo)
    have hny : (n : ℝ) ≤ x + m := by
      have hb := Nat.floor_le hx.le
      have hc : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast hnhi
      linarith
    have hwt : 0 ≤ x + m - (n : ℝ) := by linarith
    have hwtm : x + m - (n : ℝ) ≤ (m : ℝ) := by linarith
    have hlog : ‖modFiveMangoldtTwist χ n‖ ≤ Real.log (x + m) :=
      (modFive_mangoldt_norm_le_log χ n).trans
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hny)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwt]
    exact mul_le_mul hlog hwtm hwt (le_trans (norm_nonneg _) hlog)
  have hc : #(Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) = m := by
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        ‖modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), Real.log (x + m) * m :=
      sum_le_sum hpoint
    _ = _ := by rw [sum_const, hc, nsmul_eq_mul]; ring

lemma modFive_twistedPsi_sum (χ : DirichletCharacter ℂ 5) (x : ℝ) :
    modFiveTwistedPsi χ x = ∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n := by
  have he : (∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n) =
      ∑ n ∈ Icc 0 ⌊x⌋₊, modFiveMangoldtTwist χ n := by
    apply sum_subset
    · intro n hn
      obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨by omega, hnN⟩
    · intro n hn hnot
      have hn0 : n = 0 := by
        have := mem_Icc.mp hn
        have hn1 : ¬1 ≤ n := by
          intro hn1
          exact hnot (mem_Icc.mpr ⟨hn1, this.2⟩)
        omega
      subst n
      simp [modFiveMangoldtTwist]
  rw [he, modFiveTwistedPsi]
  apply sum_congr rfl
  intro n hn
  simp only [modFiveMangoldtTwist, mul_comm]

theorem modFive_unsmoothing_bound (χ : DirichletCharacter ℂ 5) {x : ℝ}
    (hx : 0 < x) {m : ℕ} (hm : 0 < m) :
    ‖modFiveTwistedPsi χ x‖ ≤
      ((x + m) * ‖modFiveSmoothedPsi χ (x + m)‖ +
        x * ‖modFiveSmoothedPsi χ x‖ + (m : ℝ) ^ 2 * Real.log (x + m)) / m := by
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have he := modFive_smoothed_difference χ hx m
  have halg : (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n) =
      (((x + m : ℝ) : ℂ) * modFiveSmoothedPsi χ (x + m) -
        (x : ℂ) * modFiveSmoothedPsi χ x) -
      ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
    linear_combination -he
  rw [modFive_twistedPsi_sum]
  apply (le_div_iff₀ hmp).mpr
  calc
    _ = ‖(m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n)‖ := by
      rw [norm_mul, Complex.norm_natCast]
      ring
    _ ≤ ‖((x + m : ℝ) : ℂ) * modFiveSmoothedPsi χ (x + m) -
        (x : ℂ) * modFiveSmoothedPsi χ x‖ +
      ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := by
      rw [halg]
      exact norm_sub_le _ _
    _ ≤ (‖((x + m : ℝ) : ℂ) * modFiveSmoothedPsi χ (x + m)‖ +
        ‖(x : ℂ) * modFiveSmoothedPsi χ x‖) + (m : ℝ) ^ 2 * Real.log (x + m) := add_le_add (norm_sub_le _ _) (modFive_smoothed_remainder χ hx m)
    _ = _ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx,
        abs_of_pos (by positivity : 0 < x + (m : ℝ))]

end TwoPointCorrelations

end OAI
end U36_22
