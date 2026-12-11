import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FunProp
import Conjectures.Erdos.EpsMrtShortExponential.P002
import Conjectures.Erdos.EpsMrtShortExponential.P007
import Conjectures.Erdos.EpsMrtShortExponential.P008
import Conjectures.Erdos.EpsMrtShortExponential.P009
import Conjectures.Erdos.EpsMrtShortExponential.P013
import Conjectures.Erdos.EpsMrtShortExponential.P015
import Conjectures.Erdos.EpsMrtShortExponential.P019
import Conjectures.Erdos.EpsMrtShortExponential.P020
import Conjectures.Erdos.EpsMrtShortExponential.P021
import Conjectures.Erdos.EpsMrtShortExponential.P024
import Conjectures.Erdos.EpsMrtShortExponential.P025

section U26_0
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_finite_weighted_power {ι : Type*} (S : Finset ι)
    (w f : ι → ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i)
    {s : ℕ} (hs : 1≤s) :
    (∑ i∈S, w i*f i)^s ≤ (∑ i∈S,w i)^(s-1)*(∑ i∈S,w i*(f i)^s) := by
  have hsR : (1:ℝ)≤s := by exact_mod_cast hs
  have hs0 : (s:ℝ)≠0 := by exact_mod_cast (by omega : s≠0)
  have h := Real.inner_le_weight_mul_Lp_of_nonneg S hsR w f hw hf
  have hp := pow_le_pow_left₀ (sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))) h s
  have hW : 0≤∑ i∈S,w i := sum_nonneg (fun i _ => hw i)
  have hF : 0≤∑ i∈S,w i*(f i)^(s:ℝ) := sum_nonneg (fun i _ =>
    mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _))
  have he : (1-(s:ℝ)⁻¹)*(s:ℝ)=((s-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hs,Nat.cast_one]
    field_simp
  rw [mul_pow,← Real.rpow_mul_natCast hW,← Real.rpow_mul_natCast hF,
    he,inv_mul_cancel₀ hs0,Real.rpow_one,Real.rpow_natCast] at hp
  simpa only [Real.rpow_natCast] using hp

theorem halasz_finite_weighted_holder {ι : Type*} (S : Finset ι)
    (w f : ι → ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i)
    {s : ℕ} (hs : 1≤s) :
    (∑ i∈S,w i*f i)^(2*s) ≤
      (∑ i∈S,w i)^(2*s-2)*(∑ i∈S,(w i)^2)*(∑ i∈S,(f i)^(2*s)) := by
  have h := halasz_finite_weighted_power S w f hw hf hs
  have hp := pow_le_pow_left₀ (pow_nonneg
    (sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))) s) h 2
  have hc := sum_mul_sq_le_sq_mul_sq S w (fun i => (f i)^s)
  rw [mul_pow,← pow_mul,← pow_mul] at hp
  rw [show s*2=2*s by omega,show (s-1)*2=2*s-2 by omega] at hp
  simp only [← pow_mul,show s*2=2*s by omega] at hc
  exact hp.trans (by
    have hh := mul_le_mul_of_nonneg_left hc (pow_nonneg
      (sum_nonneg (s := S) (fun i _ => hw i)) (2*s-2))
    simpa only [mul_assoc] using hh)

lemma halasz_complex_sum_power {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    {r : ℕ} (hr : 1≤r) :
    ‖∑ i∈S,z i‖^r≤(S.card:ℝ)^(r-1)*(∑ i∈S,‖z i‖^r) := by
  have hh := halasz_finite_weighted_power S (fun _ => (1:ℝ)) (fun i => ‖z i‖)
    (fun _ => zero_le_one) (fun _ => norm_nonneg _) hr
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S z) r
  exact hn.trans (by simpa using hh)

end TwoPointCorrelations

end OAI
end U26_0

section U26_1
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical ComplexConjugate

lemma halasz_synthesis_pair_sum {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (a : ι → ℂ)
    (ha : ∀ i∈S, ‖a i‖≤1) :
    ‖∑ i∈S,a i • v i‖^2≤∑ i∈S,∑ j∈S,‖inner ℂ (v i) (v j)‖ := by
  calc
    _ = (inner ℂ (∑ i∈S,a i • v i) (∑ i∈S,a i • v i)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ ≤ ‖inner ℂ (∑ i∈S,a i • v i) (∑ i∈S,a i • v i)‖ := re_le_norm _
    _ = ‖∑ i∈S,∑ j∈S,conj (a i)*a j*inner ℂ (v i) (v j)‖ := by
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i∈S,∑ j∈S,‖conj (a i)*a j*inner ℂ (v i) (v j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_mul,norm_conj]
      have hmul : ‖a i‖*‖a j‖≤1 := by
        calc
          _ ≤ 1*1 := mul_le_mul (ha i hi) (ha j hj) (norm_nonneg _) zero_le_one
          _ = 1 := mul_one _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

theorem halasz_synthesis_overlap {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (a : ι → ℂ)
    (R : ι → ι → Prop) {V : ℝ} (ha : ∀ i∈S,‖a i‖≤1)
    (hR : ∀ i∈S,∀ j∈S,‖inner ℂ (v i) (v j)‖ ≤ (if R i j then V else 0)) :
    ‖∑ i∈S,a i • v i‖^2≤V*(((S×ˢS).filter (fun p => R p.1 p.2)).card:ℝ) := by
  apply (halasz_synthesis_pair_sum S v a ha).trans
  calc
    _ ≤ ∑ i∈S,∑ j∈S,if R i j then V else 0 :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj => hR i hi j hj))
    _ = _ := by
      rw [← sum_product S S (fun p : ι×ι => if R p.1 p.2 then V else 0)]
      simp only [card_eq_sum_ones,Nat.cast_sum,sum_filter]
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      by_cases h : R p.1 p.2 <;> simp [h]

end TwoPointCorrelations

end OAI
end U26_1

section U26_2
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Finset
open scoped ComplexConjugate

lemma halasz_character_argument_add {k : ℕ} (m : Fin k → ℤ)
    (α β : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovCharacter m (α+β)=
      halaszVinogradovCharacter m α*halaszVinogradovCharacter m β := by
  simp only [halaszVinogradovCharacter,Pi.add_apply,fourier_apply,zsmul_add,
    AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]

lemma halasz_character_argument_neg {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovCharacter m (-α)=conj (halaszVinogradovCharacter m α) := by
  simp only [halaszVinogradovCharacter,Pi.neg_apply,fourier_apply,zsmul_neg,
    AddCircle.toCircle_neg,Circle.coe_inv_eq_conj,map_prod]

lemma halasz_torus_fourier_translation {k : ℕ}
    (g : (Fin k → AddCircle (1:ℝ)) → ℂ) (m : Fin k → ℤ)
    (β : Fin k → AddCircle (1:ℝ)) :
    (∫ α, conj (halaszVinogradovCharacter m α)*g (α+β) ∂halaszVinogradovHaar k) =
      halaszVinogradovCharacter m β*
        ∫ α, conj (halaszVinogradovCharacter m α)*g α ∂halaszVinogradovHaar k := by
  have : (halaszVinogradovHaar k).IsAddRightInvariant := by
    unfold halaszVinogradovHaar
    infer_instance
  rw [← integral_add_right_eq_self
    (fun α => conj (halaszVinogradovCharacter m α)*g (α+β)) (-β)]
  simp only [neg_add_cancel_right,halasz_character_argument_add,
    halasz_character_argument_neg,map_mul,Complex.conj_conj]
  simp_rw [show ∀ α, conj (halaszVinogradovCharacter m α)*
      halaszVinogradovCharacter m β*g α =
      halaszVinogradovCharacter m β*(conj (halaszVinogradovCharacter m α)*g α)
    from fun α => by ring]
  exact integral_const_mul _ _

end TwoPointCorrelations

end OAI
end U26_2

section U26_3
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_dirichlet_derivative_mass (N : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 N, ‖a n * (((-Real.log (n : ℝ)) : ℂ) * Complex.I)‖ ^ 2) ≤
      (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hn0 : 0 < n := (mem_Ioc.mp hn).1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hn).2
  have hlog0 := Real.log_nonneg hn1
  have hlogN := Real.log_le_log (by positivity : (0 : ℝ) < n) hnN
  simp only [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog0, mul_pow]
  calc
    _ ≤ ‖a n‖ ^ 2 * (Real.log (N : ℝ)) ^ 2 := by gcongr
    _ = _ := mul_comm _ _

theorem mrt_dirichlet_separated_samples (N : ℕ) (a : ℕ → ℂ)
    (S : Finset ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial (Ioc 0 N) a
      (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + 1 + N) * (2 + (Real.log (N : ℝ)) ^ 2) *
        ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by
  let q := mrtExponentialPolynomial (Ioc 0 N) a (fun n => -Real.log (n : ℝ))
  let q' := mrtExponentialPolynomial (Ioc 0 N)
    (fun n => a n * (((-Real.log (n : ℝ)) : ℂ) * Complex.I))
    (fun n => -Real.log (n : ℝ))
  have hq := mrtExponentialPolynomial_continuous (Ioc 0 N) a
    (fun n => -Real.log (n : ℝ))
  have hq' := mrtExponentialPolynomial_continuous (Ioc 0 N)
    (fun n => a n * (((-Real.log (n : ℝ)) : ℂ) * Complex.I))
    (fun n => -Real.log (n : ℝ))
  have hder (t : ℝ) : HasDerivAt q (q' t) t := by
    simpa only [q, q', Complex.ofReal_neg] using
      mrt_exponential_polynomial_deriv (Ioc 0 N) a (fun n => -Real.log (n : ℝ)) t
  have hs := mrt_separated_square_samples S q q' hq hq' hder hsep (-(T + 1)) (T + 1)
    (by linarith) (fun t ht => by
      have hh := abs_le.mp (hS t ht)
      constructor <;> linarith)
  have hm := mrt_dirichlet_mean_square N a (show 0 < T + 1 by linarith)
  have hm' := mrt_dirichlet_mean_square N
    (fun n => a n * (((-Real.log (n : ℝ)) : ℂ) * Complex.I))
    (show 0 < T + 1 by linarith)
  have hd := mrt_dirichlet_derivative_mass N a
  have hp : 0 ≤ 8 * Real.exp 1 * (T + 1 + N) := by positivity
  calc
    _ ≤ ∫ t in -(T + 1)..(T + 1), 2 * ‖q t‖ ^ 2 + ‖q' t‖ ^ 2 := hs
    _ = 2 * (∫ t in -(T + 1)..(T + 1), ‖q t‖ ^ 2) +
        ∫ t in -(T + 1)..(T + 1), ‖q' t‖ ^ 2 := by
      have hiq : IntervalIntegrable (fun t => 2 * ‖q t‖ ^ 2) volume (-(T + 1)) (T + 1) :=
        (continuous_const.mul (hq.norm.pow 2)).intervalIntegrable _ _
      have hiq' : IntervalIntegrable (fun t => ‖q' t‖ ^ 2) volume (-(T + 1)) (T + 1) :=
        (hq'.norm.pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hiq hiq', intervalIntegral.integral_const_mul]
    _ ≤ 2 * (8 * Real.exp 1 * (T + 1 + N) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2) +
        8 * Real.exp 1 * (T + 1 + N) *
          ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
        (hm'.trans (mul_le_mul_of_nonneg_left hd hp))
    _ = _ := by ring

theorem mrt_prime_separated_moment (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N)
    (S : Finset ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial P a (fun p => -Real.log (p : ℝ)) t‖ ^
      (2 * r)) ≤
      8 * Real.exp 1 * (T + 1 + (N ^ r : ℕ)) *
        (2 + (Real.log (N ^ r : ℕ)) ^ 2) *
        (r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r := by
  have he (t : ℝ) : ‖mrtExponentialPolynomial P a
      (fun p => -Real.log (p : ℝ)) t‖ ^ (2 * r) =
      ‖mrtExponentialPolynomial (Ioc 0 (N ^ r)) (mrtPrimePowerCoefficient P a r)
        (fun n => -Real.log (n : ℝ)) t‖ ^ 2 := by
    rw [← mrt_prime_polynomial_power P a N r hP hN t, norm_pow, ← pow_mul]
    rw [Nat.mul_comm]
  simp_rw [he]
  apply (mrt_dirichlet_separated_samples (N ^ r) (mrtPrimePowerCoefficient P a r)
    S hT hS hsep).trans
  calc
    _ ≤ (8 * Real.exp 1 * (T + 1 + (N ^ r : ℕ)) *
        (2 + (Real.log (N ^ r : ℕ)) ^ 2)) *
        ((r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r) := by
      apply mul_le_mul_of_nonneg_left (mrt_prime_power_coefficient_mass P a N r hP hN)
      positivity
    _ = _ := by ring

theorem mrt_prime_large_values (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N)
    (S : Finset ℝ) {T V : ℝ} (hT : 0 ≤ T) (hV : 0 < V)
    (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hlarge : ∀ t ∈ S,
      V ≤ ‖mrtExponentialPolynomial P a (fun p => -Real.log (p : ℝ)) t‖) :
    (S.card : ℝ) ≤
      (8 * Real.exp 1 * (T + 1 + (N ^ r : ℕ)) *
        (2 + (Real.log (N ^ r : ℕ)) ^ 2) *
        (r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r) / V ^ (2 * r) := by
  apply (le_div_iff₀ (pow_pos hV _)).mpr
  calc
    _ = ∑ _t ∈ S, V ^ (2 * r) := by simp
    _ ≤ ∑ t ∈ S, ‖mrtExponentialPolynomial P a
        (fun p => -Real.log (p : ℝ)) t‖ ^ (2 * r) := by
      apply sum_le_sum
      intro t ht
      exact pow_le_pow_left₀ hV.le (hlarge t ht) _
    _ ≤ _ := mrt_prime_separated_moment P a N r hP hN S hT hS hsep

theorem mrt_prime_large_values_geometric (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N)
    (S : Finset ℝ) {T V ρ : ℝ} (hT : 0 ≤ T) (hV : 0 < V)
    (hmass : (r : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ≤ ρ * V ^ 2)
    (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hlarge : ∀ t ∈ S,
      V ≤ ‖mrtExponentialPolynomial P a (fun p => -Real.log (p : ℝ)) t‖) :
    (S.card : ℝ) ≤
      (8 * Real.exp 1 * (T + 1 + (N ^ r : ℕ)) *
        (2 + (Real.log (N ^ r : ℕ)) ^ 2)) * ρ ^ r := by
  have hf : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by
    exact_mod_cast Nat.factorial_le_pow r
  have hmass0 : 0 ≤ ∑ p ∈ P, ‖a p‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hpow : (r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r ≤
      ρ ^ r * V ^ (2 * r) := by
    calc
      _ ≤ (r : ℝ) ^ r * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r :=
        mul_le_mul_of_nonneg_right hf (pow_nonneg hmass0 _)
      _ = ((r : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2)) ^ r := (mul_pow _ _ _).symm
      _ ≤ (ρ * V ^ 2) ^ r := pow_le_pow_left₀ (by positivity) hmass _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hconst : 0 ≤ 8 * Real.exp 1 * (T + 1 + (N ^ r : ℕ)) *
      (2 + (Real.log (N ^ r : ℕ)) ^ 2) := by positivity
  apply (mrt_prime_large_values P a N r hP hN S hT hV hS hsep hlarge).trans
  apply (div_le_iff₀ (pow_pos hV _)).mpr
  have hh := mul_le_mul_of_nonneg_left hpow hconst
  convert hh using 1 <;> ring

end TwoPointCorrelations

end OAI
end U26_3

section U26_4
namespace OAI

namespace TwoPointCorrelations

open Complex MeasureTheory FourierTransform Finset

lemma mrt_fourier_finsetSum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ S, Integrable (f i)) (t : ℝ) :
    𝓕 (fun x => ∑ i ∈ S, f i x) t = ∑ i ∈ S, 𝓕 (f i) t := by
  simp only [Real.fourier_eq, smul_sum]
  apply integral_finsetSum
  intro i hi
  exact (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
    (show Continuous (fun p : ℝ × ℝ => (innerₗ ℝ p.1) p.2) from continuous_inner) t).mpr
      (hf i hi)

lemma mrt_fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    𝓕 (fun x => c * f x) t = c * 𝓕 f t := by
  simpa only [Pi.smul_apply, smul_eq_mul] using! congrFun
    (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ ℝ) f c) t

noncomputable def mrtLogDirichlet (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, a n * Complex.exp (-((1 : ℂ) + (t : ℂ) * I) * Real.log (n : ℝ))

lemma mrt_log_window_integrable (S : Finset ℕ) (a : ℕ → ℂ) (v : ℝ) :
    Integrable (mrtLogWindow S a v) :=
  integrable_finsetSum S (fun n _ =>
    (mrtLogWindowAtom_integrable (Real.log (n : ℝ)) v).const_mul (a n))

lemma mrt_log_window_memLp (S : Finset ℕ) (a : ℕ → ℂ) (v : ℝ) :
    MemLp (mrtLogWindow S a v) 2 :=
  memLp_finsetSum S (fun n _ =>
    (mrtLogWindowAtom_memLp (Real.log (n : ℝ)) v 2).const_mul (a n))

theorem mrt_log_window_transform (S : Finset ℕ) (a : ℕ → ℂ)
    {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    𝓕 (mrtLogWindow S a v) t =
      mrtWindowMultiplier v (2 * Real.pi * t) * mrtLogDirichlet S a (2 * Real.pi * t) := by
  change 𝓕 (fun y => ∑ n ∈ S, a n * mrtLogWindowAtom (Real.log (n : ℝ)) v y) t = _
  rw [mrt_fourier_finsetSum S _ (fun n _ =>
    (mrtLogWindowAtom_integrable (Real.log (n : ℝ)) v).const_mul (a n))]
  simp only [mrt_fourier_const_mul, mrt_log_window_fourier _ hv,
    mrtLogDirichlet, mul_sum]
  apply sum_congr rfl
  intro n _
  ring

lemma mrt_log_window_fourier_memLp (S : Finset ℕ) (a : ℕ → ℂ)
    {v : ℝ} (hv : 0 ≤ v) : MemLp (𝓕 (mrtLogWindow S a v)) 2 := by
  have hh := memLp_finsetSum S (fun n _ =>
    (mrt_log_window_atom_fourier_memLp (Real.log (n : ℝ)) hv).const_mul (a n))
  convert hh using 1
  ext t
  change 𝓕 (fun y => ∑ n ∈ S, a n * mrtLogWindowAtom (Real.log (n : ℝ)) v y) t = _
  rw [mrt_fourier_finsetSum S _ (fun n _ =>
    (mrtLogWindowAtom_integrable (Real.log (n : ℝ)) v).const_mul (a n))]
  simp only [mrt_fourier_const_mul]

theorem mrt_log_window_plancherel (S : Finset ℕ) (a : ℕ → ℂ)
    {v : ℝ} (hv : 0 ≤ v) :
    (∫ y : ℝ, ‖mrtLogWindow S a v y‖ ^ 2) =
      ∫ t : ℝ, ‖mrtWindowMultiplier v (2 * Real.pi * t) *
        mrtLogDirichlet S a (2 * Real.pi * t)‖ ^ 2 := by
  have hh := (mrt_plancherel (mrt_log_window_integrable S a v)
    (mrt_log_window_memLp S a v) (mrt_log_window_fourier_memLp S a hv)).symm
  simpa only [mrt_log_window_transform S a hv] using hh

end TwoPointCorrelations

end OAI
end U26_4

section U26_5
namespace Erdos970

open Complex Topology Filter Interval Set Asymptotics

lemma ZetaNoZerosOn1Line' (t : ℝ) : riemannZeta (1 + t * Complex.I) ≠ 0 := by
  refine riemannZeta_ne_zero_of_one_le_re ?_
  simp

lemma ZetaCont' : ContinuousOn riemannZeta (univ \ {1}) := by
  apply continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
  apply DifferentiableAt.continuousAt (𝕜 := ℂ)
  convert differentiableAt_riemannZeta ?_
  simp only [Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and] at hx
  exact hx

lemma ZetaNoZerosInBox' (T : ℝ) :
    ∃ (σ : ℝ) (_ : σ < 1), ∀ (t : ℝ) (_ : |t| ≤ T)
    (σ' : ℝ) (_ : σ' ≥ σ), riemannZeta (σ' + t * Complex.I) ≠ 0 := by
  by_contra h
  push Not at h

  have hn (n : ℕ) := h (σ := 1 - 1 / (n + 1)) (sub_lt_self _ (by positivity))

  have : ∃ (tn : ℕ → ℝ) (σn : ℕ → ℝ), (∀ n, σn n ≤ 1) ∧
    (∀ n, (1 : ℝ) - 1 / (n + 1) ≤ σn n) ∧ (∀ n, |tn n| ≤ T) ∧
    (∀ n, riemannZeta (σn n + tn n * Complex.I) = 0) := by
    choose t ht σ' hσ' hζ using hn
    refine ⟨t, σ', ?_, hσ', ht, hζ⟩
    intro n
    by_contra hσn
    push Not at hσn
    have := riemannZeta_ne_zero_of_one_lt_re (s := σ' n + t n * Complex.I)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, ne_eq] at this
    exact this hσn (hζ n)

  choose t σ' hσ'_le hσ'_ge ht hζ using this

  have σTo1 : Filter.Tendsto σ' Filter.atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 1)) atTop (𝓝 1) := by
      simpa using! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hσ'_ge hσ'_le

  have : ∃ (t₀ : ℝ) (subseq : ℕ → ℕ),
      Filter.Tendsto (t ∘ subseq) Filter.atTop (𝓝 t₀) ∧
      Filter.Tendsto subseq Filter.atTop Filter.atTop := by
    refine (isCompact_Icc.isSeqCompact fun and => abs_le.1 (ht and)).imp fun and ⟨x, A, B, _⟩ => ?_
    use A, by valid, B.tendsto_atTop

  obtain ⟨t₀, subseq, tTendsto, subseqTendsto⟩ := this

  have σTo1 : Filter.Tendsto (σ' ∘ subseq) Filter.atTop (𝓝 1) :=
    σTo1.comp subseqTendsto

  have (n : ℕ) : riemannZeta (σ' (subseq n) + Complex.I * (t (subseq n))) = 0 := by
    convert hζ (subseq n) using 3
    ring

  have ToOneT0 : Filter.Tendsto (fun n ↦ (σ' (subseq n) : ℂ) + Complex.I * (t (subseq n))) Filter.atTop
      (𝓝[≠]((1 : ℂ) + Complex.I * t₀)) := by
    simp_rw [tendsto_nhdsWithin_iff, Function.comp_def] at tTendsto ⊢
    constructor
    · exact (σTo1.ofReal.add (tTendsto.ofReal.const_mul _)).trans (by simp)
    · filter_upwards with n
      apply ne_of_apply_ne riemannZeta
      rw [this]
      apply Ne.symm
      apply riemannZeta_ne_zero_of_one_le_re
      simp only [add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_self, add_zero, le_refl]

  by_cases ht₀ : t₀ = 0
  · have ZetaBlowsUp : ∀ᶠ s in 𝓝[≠](1 : ℂ), ‖riemannZeta s‖ ≥ 1 := by
      have hprod : Tendsto (fun s : ℂ => ‖(s - 1) * riemannZeta s‖) (𝓝[≠] 1) (𝓝 1) := by
        simpa only [norm_one] using! riemannZeta_residue_one.norm
      have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hdist : Tendsto (fun s : ℂ => ‖s - 1‖) (𝓝[≠] 1) (𝓝 0) := by
        simpa only [sub_self, norm_zero] using! (hid.sub_const 1).norm
      filter_upwards [hprod.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
        hdist.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with s hp hs
      by_contra h
      have hlt : ‖riemannZeta s‖ < 1 := lt_of_not_ge h
      have hm := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg (s - 1))
      rw [norm_mul] at hp
      rw [mul_one] at hm
      linarith

    have ZetaNonZ : ∀ᶠ s in 𝓝[≠](1 : ℂ), riemannZeta s ≠ 0 := by
      filter_upwards [ZetaBlowsUp]
      intro s hs hfalse
      rw [hfalse] at hs
      simp only [norm_zero, ge_iff_le] at hs
      linarith

    rw [ht₀] at ToOneT0
    simp only [ofReal_zero, mul_zero, add_zero] at ToOneT0
    rcases (ToOneT0.eventually ZetaNonZ).exists with ⟨n, hn⟩
    exact hn (this n)

  · have zetaIsZero : riemannZeta (1 + Complex.I * t₀) = 0 := by
      have hpoint : (1 + Complex.I * t₀ : ℂ) ≠ 1 := by
        intro heq
        have him := congrArg Complex.im heq
        have htzero : t₀ = 0 := by simpa using him
        exact ht₀ htzero
      have hcont := (differentiableAt_riemannZeta hpoint).continuousAt
      have hlim : Tendsto (fun n : ℕ => riemannZeta (σ' (subseq n) + Complex.I * t (subseq n))) atTop
          (𝓝 (riemannZeta (1 + Complex.I * t₀))) := by
        simpa only [Function.comp_def] using!
          hcont.tendsto.comp (ToOneT0.mono_right nhdsWithin_le_nhds)
      have hfun : (fun n : ℕ => riemannZeta (σ' (subseq n) + Complex.I * t (subseq n))) = (fun _ => 0) :=
        funext this
      rw [hfun] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds

    exact riemannZeta_ne_zero_of_one_le_re (s := 1 + Complex.I * t₀) (by simp) zetaIsZero

lemma LogDerivZetaHoloOn' {S : Set ℂ} (s_ne_one : 1 ∉ S)
    (nonzero : ∀ s ∈ S, riemannZeta s ≠ 0) :
    HolomorphicOn (fun s ↦ (deriv riemannZeta) s / riemannZeta s) S := by
  apply DifferentiableOn.div _ _ nonzero <;> intro s hs <;> apply DifferentiableAt.differentiableWithinAt
  · apply differentiableAt_deriv_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
  · apply differentiableAt_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one

theorem LogDerivZetaHolcSmallT' :
    ∃ (σ₂ : ℝ) (_ : σ₂ < 1), HolomorphicOn (fun (s : ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
      (( [[ σ₂, 2 ]] ×ℂ [[ -3, 3 ]]) \ {1}) := by
  obtain ⟨σ₂, hσ₂_lt_one, hζ_ne_zero⟩ := ZetaNoZerosInBox 3
  refine ⟨σ₂, hσ₂_lt_one, ?_⟩
  let U := ([[σ₂, 2]] ×ℂ [[-3, 3]]) \ {1}
  have s_in_U_im_le3 : ∀ s ∈ U, |s.im| ≤ 3 := by
    intro s hs
    rw [mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox, _hne⟩
    rcases hbox with ⟨hre, him⟩
    simp only [Set.mem_preimage] at him
    obtain ⟨him_lower, him_upper⟩ := him
    apply abs_le.2
    simp at him_lower
    simp at him_upper
    constructor
    · exact him_lower
    · exact him_upper

  have s_in_U_re_ges2 : ∀ s ∈ U, σ₂ ≤ s.re := by
    intro s hs
    rw [mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox, _hne⟩
    rcases hbox with ⟨hre, _him⟩
    simp only [Set.mem_preimage] at hre
    obtain ⟨hre_lower, hre_upper⟩ := hre
    have : min σ₂ 2 = σ₂ := by
      apply min_eq_left
      linarith [hσ₂_lt_one]
    rw[this] at hre_lower
    exact hre_lower

  apply LogDerivZetaHoloOn
  · exact notMem_sdiff_of_mem rfl
  · intro s hs
    rw[← re_add_im s]
    apply hζ_ne_zero
    apply s_in_U_im_le3 _ hs
    apply s_in_U_re_ges2 _ hs

theorem LogDerivZetaHolcLargeT' :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)), ∀ (T : ℝ) (_ : 3 ≤ T),
    HolomorphicOn (fun (s : ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
      (( (Icc ((1 : ℝ) - A / Real.log T ^ 1) 2)  ×ℂ (Icc (-T) T) ) \ {1}) := by
  obtain ⟨A, A_inter, restOfZetaZeroFree⟩ := ZetaZeroFree_p
  obtain ⟨σ₁, σ₁_lt_one, noZerosInBox⟩ := ZetaNoZerosInBox' 3
  let A₀ := min A ((1 - σ₁) * Real.log 3 ^ 1)
  refine ⟨A₀, ?_, ?_⟩
  · constructor
    · apply lt_min A_inter.1
      bound
    · exact le_trans (min_le_left _ _) A_inter.2
  intro T hT
  apply LogDerivZetaHoloOn
  · exact notMem_sdiff_of_mem rfl
  intro s hs
  rcases le_or_gt 1 s.re with one_le|lt_one
  · exact riemannZeta_ne_zero_of_one_le_re one_le
  rw [← re_add_im s]
  have := Complex.mem_reProdIm.mp hs.1
  rcases lt_or_ge 3 |s.im| with gt3|le3
  · apply restOfZetaZeroFree _ _ gt3
    refine ⟨?_, lt_one⟩
    calc
      _ ≤ 1 - A₀ / Real.log T ^ 1 := by
        gcongr
        · exact A_inter.1.le
        · bound
        · bound
        · bound
        · exact abs_le.mpr ⟨this.2.1, this.2.2⟩
      _ ≤ _:= by exact this.1.1

  · apply noZerosInBox _ le3
    calc
      _ ≥ 1 - A₀ / Real.log T ^ 1 := by exact this.1.1
      _ ≥ 1 - A₀ / Real.log 3 ^ 1 := by
        gcongr
        apply le_min A_inter.1.le
        bound
      _ ≥ 1 - (((1 - σ₁) * Real.log 3 ^ 1)) / Real.log 3 ^ 1:= by
        gcongr
        apply min_le_right
      _ = _ := by field_simp; ring

end Erdos970
end U26_5

section U26_6
namespace OAI

namespace J970

section

open Set
open scoped Topology
namespace ErdosGlobalFiberBranches
open ErdosImplicitCurvature ErdosLocalFiberGraphs

structure RegularDomain (Q : Bivariate) (x L U : ℝ) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  isPreconnected : IsPreconnected I
  base_mem : x ∈ I
  regular : I ⊆ regularParameters Q L U

namespace RegularDomain
variable {Q : Bivariate} {x L U : ℝ} {I : Set ℝ} (d : RegularDomain Q x L U I)
include d

theorem fiber_finite {t : ℝ} (ht : t ∈ I) : (boundedFiber Q t L U).Finite :=
  boundedFiber_finite Q t L U L (d.regular ht).1

noncomputable def transport (t : ℝ) (ht : t ∈ I) :
    boundedFiber Q x L U ≃o boundedFiber Q t L U := by
  letI := (d.fiber_finite d.base_mem).fintype
  letI := (d.fiber_finite ht).fintype
  exact orderIsoOfNatCardEq _ _ (fiber_card_eq_on_preconnected Q L U I
    d.isPreconnected d.regular d.base_mem ht)

noncomputable def branch (r : boundedFiber Q x L U) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ I then (d.transport t ht r : ℝ) else r

theorem branch_eq_transport (r : boundedFiber Q x L U) {t : ℝ} (ht : t ∈ I) :
    d.branch r t = (d.transport t ht r : ℝ) := by simp only [branch,dite_eq_left ht]

theorem transport_base : d.transport x d.base_mem = OrderIso.refl (boundedFiber Q x L U) := by
  let := (d.fiber_finite d.base_mem).fintype
  exact finite_orderIso_unique _ _

theorem branch_base (r : boundedFiber Q x L U) : d.branch r x = r := by
  rw [d.branch_eq_transport r d.base_mem,d.transport_base]
  rfl

theorem branch_mem (r : boundedFiber Q x L U) {t : ℝ} (ht : t ∈ I) :
    d.branch r t ∈ boundedFiber Q t L U := by
  rw [d.branch_eq_transport r ht]
  exact (d.transport t ht r).property

theorem branch_ordered {t : ℝ} (ht : t ∈ I) : StrictMono (fun r => d.branch r t) := by
  intro r s hrs
  change d.branch r t < d.branch s t
  rw [d.branch_eq_transport r ht,d.branch_eq_transport s ht]
  exact (d.transport t ht).strictMono hrs

theorem branch_coverage {t : ℝ} (ht : t ∈ I) :
    boundedFiber Q t L U = range (fun r => d.branch r t) := by
  ext y
  constructor
  · intro hy
    obtain ⟨r,hr⟩ := (d.transport t ht).surjective ⟨y,hy⟩
    refine ⟨r,?_⟩
    change d.branch r t = y
    rw [d.branch_eq_transport r ht]
    exact congrArg Subtype.val hr
  · rintro ⟨r,rfl⟩
    exact d.branch_mem r ht

theorem branch_interior (r : boundedFiber Q x L U) {t : ℝ} (ht : t ∈ I) :
    d.branch r t ∈ Ioo L U :=
  boundedFiber_interior Q t L U (d.regular ht).1 (d.regular ht).2.1 (d.branch_mem r ht)

end RegularDomain

end ErdosGlobalFiberBranches

end

section

open Set Filter
open scoped Topology ContDiff
namespace ErdosGlobalFiberBranches
open ErdosImplicitCurvature ErdosLocalFiberGraphs
namespace RegularDomain
variable {Q : Bivariate} {x L U : ℝ} {I : Set ℝ} (d : RegularDomain Q x L U I)

theorem transport_chart {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I)
    (c : FiberCharts Q t L U) (hsc : s ∈ Ioo c.a c.b) :
    d.transport s hs = (d.transport t ht).trans (chartOrderIso c s hsc) := by
  let := (d.fiber_finite d.base_mem).fintype
  exact finite_orderIso_unique _ _

theorem branch_eq_chart (r : boundedFiber Q x L U) {t s : ℝ}
    (ht : t ∈ I) (hs : s ∈ I) (c : FiberCharts Q t L U) (hsc : s ∈ Ioo c.a c.b) :
    d.branch r s = c.graph (d.transport t ht r) s := by
  rw [d.branch_eq_transport r hs,d.transport_chart ht hs c hsc]
  exact chartOrderIso_val c s hsc (d.transport t ht r)

theorem branch_smooth (r : boundedFiber Q x L U) : ContDiffOn ℝ 2 (d.branch r) I := by
  apply d.isOpen.contDiffOn_iff.mpr
  intro t ht
  obtain ⟨c⟩ := exists_bounded_fiber_charts Q t L U
    (d.regular ht).1 (d.regular ht).2.1 (d.regular ht).2.2
  have hc : ContDiffAt ℝ 2 (c.graph (d.transport t ht r)) t :=
    (c.graph_smooth _).contDiffAt (isOpen_Ioo.mem_nhds ⟨c.left,c.right⟩)
  apply hc.congr_of_eventuallyEq
  filter_upwards [d.isOpen.mem_nhds ht,isOpen_Ioo.mem_nhds ⟨c.left,c.right⟩] with s hsI hsC
  exact d.branch_eq_chart r ht hsI c hsC

theorem branch_derivatives (r : boundedFiber Q x L U) {t : ℝ} (ht : t ∈ I) :
    deriv (d.branch r) t =
      -peval (partialX Q) t (d.branch r t)/peval (partialY Q) t (d.branch r t) ∧
    deriv (deriv (d.branch r)) t =
      -peval (inflectionPolynomial Q) t (d.branch r t)/(peval (partialY Q) t (d.branch r t))^3 :=
  implicit_derivatives Q (d.branch r) d.isOpen (d.branch_smooth r)
    (fun _ hs => (d.branch_mem r hs).2) ht ((d.regular ht).2.2 _ (d.branch_mem r ht))

end RegularDomain

end ErdosGlobalFiberBranches

end

section

open Set
open scoped Topology ContDiff
namespace ErdosGlobalFiberBranches
open ErdosImplicitCurvature ErdosLocalFiberGraphs

theorem global_finite_ordered_branches (Q : Bivariate) (x L U : ℝ) (I : Set ℝ)
    (hopen : IsOpen I) (hconn : IsPreconnected I) (hx : x ∈ I)
    (hregular : I ⊆ regularParameters Q L U) :
    ∃ n : ℕ, n = (boundedFiber Q x L U).ncard ∧ n ≤ Q.totalDegree ∧
      ∃ f : Fin n → ℝ → ℝ,
        (∀ i, ContDiffOn ℝ 2 (f i) I) ∧
        (∀ t ∈ I, StrictMono (fun i => f i t)) ∧
        (∀ i, ∀ t ∈ I, f i t ∈ Ioo L U ∧ peval Q t (f i t) = 0 ∧
          peval (partialY Q) t (f i t) ≠ 0) ∧
        (∀ t ∈ I, boundedFiber Q t L U = range (fun i => f i t)) := by
  classical
  let d : RegularDomain Q x L U I := ⟨hopen,hconn,hx,hregular⟩
  let := (d.fiber_finite hx).fintype
  let n := (boundedFiber Q x L U).ncard
  let e : Fin n ≃o boundedFiber Q x L U :=
    Fintype.orderIsoFinOfCardEq _ (fintypeCard_eq_ncard _)
  refine ⟨n,rfl,boundedFiber_card_le_degree Q x L U L (hregular hx).1,
    (fun i => d.branch (e i)),(fun i => d.branch_smooth (e i)),?_,?_,?_⟩
  · exact fun t ht => (d.branch_ordered ht).comp e.strictMono
  · intro i t ht
    exact ⟨d.branch_interior (e i) ht,(d.branch_mem (e i) ht).2,
      (hregular ht).2.2 _ (d.branch_mem (e i) ht)⟩
  · intro t ht
    rw [d.branch_coverage ht]
    ext y
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨i,rfl⟩ := e.surjective r
      exact ⟨i,hr⟩
    · rintro ⟨i,hi⟩
      exact ⟨e i,hi⟩

theorem global_branches_on_regular_domain (Q : Bivariate) (L U : ℝ) (I : Set ℝ)
    (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hregular : I ⊆ regularParameters Q L U) :
    ∃ n ≤ Q.totalDegree, ∃ f : Fin n → ℝ → ℝ,
      (∀ i, ContDiffOn ℝ 2 (f i) I) ∧
      (∀ t ∈ I, StrictMono (fun i => f i t)) ∧
      (∀ i, ∀ t ∈ I, f i t ∈ Ioo L U ∧ peval Q t (f i t) = 0 ∧
        peval (partialY Q) t (f i t) ≠ 0) ∧
      (∀ t ∈ I, boundedFiber Q t L U = range (fun i => f i t)) := by
  classical
  by_cases hI : I.Nonempty
  · obtain ⟨x,hx⟩ := hI
    obtain ⟨n,_,hn,f,hf⟩ := global_finite_ordered_branches Q x L U I hopen hconn hx hregular
    exact ⟨n,hn,f,hf⟩
  · have hempty : I = ∅ := not_nonempty_iff_eq_empty.mp hI
    subst I
    refine ⟨0,Nat.zero_le _,Fin.elim0,?_,?_,?_,?_⟩
    · exact fun i => Fin.elim0 i
    · simp
    · simp
    · simp

end ErdosGlobalFiberBranches

end

end J970

end OAI
end U26_6

section U26_7
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_prime_log_approximation (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 1 ≤ M) :
    ‖(∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
      halaszPrimeConvolution f M‖ ≤ (halaszPrimePowerConstant + 1) * (M : ℝ) := by
  have he := halasz_logarithmic_sum_error f hf M hM
  have hp := halasz_log_sum_prime_error f hf hmul M
  have ht := norm_add_le
    ((∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
      ∑ n ∈ Icc 1 M, f n * (Real.log (n : ℝ) : ℂ))
    ((∑ n ∈ Icc 1 M, f n * (Real.log (n : ℝ) : ℂ)) -
      halaszPrimeConvolution f M)
  rw [sub_add_sub_cancel] at ht
  linarith

lemma halasz_prime_inner_approximation (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 2 ≤ M) :
    ‖(∑ n ∈ Icc 1 M, f n) - halaszPrimeConvolution f M / (Real.log (M : ℝ) : ℂ)‖ ≤
      (halaszPrimePowerConstant + 1) * (M : ℝ) / Real.log (M : ℝ) := by
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hc : (Real.log (M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hlog
  have he : (∑ n ∈ Icc 1 M, f n) -
      halaszPrimeConvolution f M / (Real.log (M : ℝ) : ℂ) =
      ((∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
        halaszPrimeConvolution f M) / (Real.log (M : ℝ) : ℂ) := by
    field_simp
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
  exact div_le_div_of_nonneg_right (halasz_prime_log_approximation f hf hmul M (by omega))
    (le_of_lt hlog)

noncomputable def halaszInnerErrorConstant : ℝ :=
  halaszPrimePowerConstant + 1 + Real.log 2

lemma halaszInnerErrorConstant_nonneg : 0 ≤ halaszInnerErrorConstant := by
  unfold halaszInnerErrorConstant
  have hC := halaszPrimePowerConstant_nonneg
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith

lemma halasz_real_log_approximation (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 1 ≤ M) {x : ℝ} (hMx : (M : ℝ) ≤ x) (hxM : x ≤ 2 * M) :
    ‖(∑ n ∈ Icc 1 M, f n) * (Real.log x : ℂ) -
      halaszPrimeConvolution f M‖ ≤ halaszInnerErrorConstant * x := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hx0 : 0 < x := hM0.trans_le hMx
  have hlog0 : 0 ≤ Real.log x - Real.log (M : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hM0 hMx)
  have hlog2 : Real.log x - Real.log (M : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_log hx0 hxM
    rw [Real.log_mul (by norm_num) hM0.ne'] at h
    linarith
  have he : (∑ n ∈ Icc 1 M, f n) * (Real.log x : ℂ) -
      halaszPrimeConvolution f M =
      (∑ n ∈ Icc 1 M, f n) * ((Real.log x - Real.log (M : ℝ) : ℝ) : ℂ) +
      ((∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
        halaszPrimeConvolution f M) := by push_cast; ring
  rw [he]
  calc
    _ ≤ ‖(∑ n ∈ Icc 1 M, f n) * ((Real.log x - Real.log (M : ℝ) : ℝ) : ℂ)‖ +
        ‖(∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
          halaszPrimeConvolution f M‖ := norm_add_le _ _
    _ ≤ (M : ℝ) * Real.log 2 + (halaszPrimePowerConstant + 1) * M := by
      apply add_le_add _ (halasz_prime_log_approximation f hf hmul M hM)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
      exact mul_le_mul (halasz_bounded_prefix_norm f hf M) hlog2 hlog0 (Nat.cast_nonneg _)
    _ = halaszInnerErrorConstant * (M : ℝ) := by unfold halaszInnerErrorConstant; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hMx halaszInnerErrorConstant_nonneg

lemma halasz_real_inner_approximation (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 1 ≤ M) {x : ℝ} (hx : 1 < x)
    (hMx : (M : ℝ) ≤ x) (hxM : x ≤ 2 * M) :
    ‖(∑ n ∈ Icc 1 M, f n) - halaszPrimeConvolution f M / (Real.log x : ℂ)‖ ≤
      halaszInnerErrorConstant * x / Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hc : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hlog
  have he : (∑ n ∈ Icc 1 M, f n) - halaszPrimeConvolution f M / (Real.log x : ℂ) =
      ((∑ n ∈ Icc 1 M, f n) * (Real.log x : ℂ) -
        halaszPrimeConvolution f M) / (Real.log x : ℂ) := by field_simp
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
  exact div_le_div_of_nonneg_right (halasz_real_log_approximation f hf hmul M hM hMx hxM)
    hlog.le

end TwoPointCorrelations

end OAI
end U26_7

section U26_8
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma sievePrimesUpTo_eq_Ioc (x : ℝ) :
    sievePrimesUpTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [sievePrimesUpTo, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.pos, hp⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨hp, hprime⟩

theorem primeReciprocalInput : PrimeReciprocalInput := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.sum_prime_div_eq_log_log
  refine ⟨C, fun x hx => ?_⟩
  rw [sievePrimesUpTo_eq_Ioc]
  exact hC x hx

end TwoPointCorrelations

end OAI
end U26_8

section U26_9
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical Topology

def ModFivePrime (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1

noncomputable def modFiveDensity (one : Bool) : ℝ := if one then 1 / 4 else 3 / 4

noncomputable def modFivePrimesUpTo (one : Bool) (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)

noncomputable def modFiveLogWeight (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0

noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, modFiveLogWeight one p

noncomputable def deletedModFivePrimes (E : Finset ℕ) (one : Bool) (x : ℝ) : Finset ℕ :=
  modFivePrimesUpTo one x \ E

noncomputable def deletedModFiveTheta (E : Finset ℕ) (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ deletedModFivePrimes E one x, Real.log p

def ModFiveThetaInput : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |modFiveTheta one x - modFiveDensity one * x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))

lemma modFiveTheta_eq_sum (one : Bool) (x : ℝ) :
    modFiveTheta one x = ∑ p ∈ modFivePrimesUpTo one x, Real.log p := by
  simp [modFiveTheta, modFivePrimesUpTo, modFiveLogWeight, sum_filter]

lemma modFivePrimesUpTo_prime {one : Bool} {x : ℝ} {p : ℕ}
    (hp : p ∈ modFivePrimesUpTo one x) : p.Prime :=
  (mem_filter.mp hp).2.1

lemma modFivePrimesUpTo_le {one : Bool} {x : ℝ} (hx : 0 ≤ x) {p : ℕ}
    (hp : p ∈ modFivePrimesUpTo one x) : (p : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (mem_Icc.mp (mem_filter.mp hp).1).2

lemma modFivePrimesUpTo_mono (one : Bool) {x y : ℝ} (hxy : x ≤ y) :
    modFivePrimesUpTo one x ⊆ modFivePrimesUpTo one y := by
  intro p hp
  obtain ⟨hp, hsel⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp).1,
    (mem_Icc.mp hp).2.trans (Nat.floor_le_floor hxy)⟩, hsel⟩

lemma modFivePrimesUpTo_disjoint (x y : ℝ) :
    Disjoint (modFivePrimesUpTo true x) (modFivePrimesUpTo false y) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hp' := (mem_filter.mp hp).2.2
  have hq' := (mem_filter.mp hq).2.2
  change p % 5 = 1 at hp'
  change p % 5 ≠ 1 at hq'
  exact hq' hp'

lemma log_nat_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  by_cases hp : p = 0
  · simp [hp]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)

lemma deletedModFiveTheta_error (E : Finset ℕ) (one : Bool) (x : ℝ) :
    |deletedModFiveTheta E one x - modFiveTheta one x| ≤
      ∑ p ∈ E, Real.log p := by
  rw [modFiveTheta_eq_sum]
  have he : deletedModFiveTheta E one x -
      (∑ p ∈ modFivePrimesUpTo one x, Real.log p) =
      -(∑ p ∈ modFivePrimesUpTo one x ∩ E, Real.log p) := by
    unfold deletedModFiveTheta deletedModFivePrimes
    have hs := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ))
      (inter_subset_left : modFivePrimesUpTo one x ∩ E ⊆ modFivePrimesUpTo one x)
    rw [sdiff_inter_self_left] at hs
    linarith
  rw [he, abs_neg, abs_of_nonneg (sum_nonneg (fun p _ => log_nat_nonneg p))]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => log_nat_nonneg p)

theorem ModFiveThetaInput.deleted_error (hP : ModFiveThetaInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (E : Finset ℕ) (one : Bool) (x : ℝ), 2 ≤ x →
      |deletedModFiveTheta E one x - modFiveDensity one * x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) + ∑ p ∈ E, Real.log p := by
  obtain ⟨c, C, hc, hC, h⟩ := hP
  refine ⟨c, C, hc, hC, fun E one x hx => ?_⟩
  calc
    _ = |(modFiveTheta one x - modFiveDensity one * x) +
        (deletedModFiveTheta E one x - modFiveTheta one x)| := by congr 1; ring
    _ ≤ |modFiveTheta one x - modFiveDensity one * x| +
        |deletedModFiveTheta E one x - modFiveTheta one x| := abs_add_le _ _
    _ ≤ _ := add_le_add (h one x hx) (deletedModFiveTheta_error E one x)

end TwoPointCorrelations

end OAI
end U26_9

section U26_10
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem finite_interval_sieve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hs : ∀ i, (s i : ℝ) ≤ Y) :
    (uniformFiniteLaw (Fin N)).probability
      (avoidsEvents univ (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))) ≤
      (∏ i, (1 - (uniformZModLaw (s i)).probability (E i))) +
        elementarySymmetric univ (fun i => (uniformZModLaw (s i)).probability (E i))
          (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r) := by
  have hh := finite_independent_sieve_bound (uniformFiniteLaw (Fin N))
    (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))
    (fun i => uniformZModLaw (s i)) E r
    (fun S => 1 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ)) (fun S _ _ => by
      exact (sieve_one_intersection s hcop A N E S).trans_eq (by ring))
  apply hh.trans
  gcongr
  simpa only [card_univ] using sieveIntersectionError_crude univ (fun i => (s i : ℝ))
    Y 1 hY zero_le_one (fun i _ => ⟨Nat.cast_nonneg _, hs i⟩) N (2 * r)

theorem finite_cube_sieve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ℕ × ℕ × ℕ) (N : ℕ) [NeZero N]
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hs : ∀ i, (s i : ℝ) ≤ Y) :
    (uniformFiniteLaw (Fin N × Fin N × Fin N)).probability
      (avoidsEvents univ (fun i (j : Fin N × Fin N × Fin N) => E i
        (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
          ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i))))) ≤
      (∏ i, (1 - (uniformResidueCubeLaw (s i)).probability (E i))) +
        elementarySymmetric univ
          (fun i => (uniformResidueCubeLaw (s i)).probability (E i)) (2 * r + 1) +
        3 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r) := by
  have hh := finite_independent_sieve_bound (uniformFiniteLaw (Fin N × Fin N × Fin N))
    (fun i (j : Fin N × Fin N × Fin N) => E i
      (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
        ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i))))
    (fun i => uniformResidueCubeLaw (s i)) E r
    (fun S => 3 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ))
    (fun S _ _ => sieve_cube_intersection s hcop A N E S)
  apply hh.trans
  gcongr
  simpa only [card_univ] using sieveIntersectionError_crude univ (fun i => (s i : ℝ))
    Y 3 hY (by norm_num) (fun i _ => ⟨Nat.cast_nonneg _, hs i⟩) N (2 * r)

end TwoPointCorrelations

end OAI
end U26_10

section U26_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_fiber_energy_image {α β γ : Type*} (F : Finset α)
    (g : α → β) (hg : Set.InjOn g F) (f : β → γ) :
    halaszFiberEnergy (F.image g) f = halaszFiberEnergy F (fun x => f (g x)) := by
  rw [halasz_fiber_energy_rows,halasz_fiber_energy_rows,sum_image hg]
  apply sum_congr rfl
  intro x _
  rw [filter_image]
  exact card_image_of_injOn (hg.mono (filter_subset _ _))

lemma halasz_fiber_energy_natCast {α : Type*} {k : ℕ} (F : Finset α)
    (f : α → Fin k → ℕ) :
    halaszFiberEnergy F (fun x j => (f x j : ℤ)) = halaszFiberEnergy F f := by
  apply halasz_fiber_energy_congr
  intro x _ y _
  constructor
  · intro h
    funext j
    exact_mod_cast congrFun h j
  · intro h
    exact congrArg (fun v j => (v j : ℤ)) h

lemma halasz_fiber_energy_transfer {α β γ : Type*} (F : Finset α)
    (g : α → β) (hg : Set.InjOn g F) (u : α → γ) (v : β → γ)
    (hv : ∀ x∈F, v (g x)=u x) :
    halaszFiberEnergy F u = halaszFiberEnergy (F.image g) v := by
  rw [halasz_fiber_energy_image F g hg v]
  apply halasz_fiber_energy_congr
  intro x hx y hy
  rw [hv x hx,hv y hy]

end TwoPointCorrelations

end OAI
end U26_11

section U26_12
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical ComplexConjugate

noncomputable def halaszFinitePhase {ι : Type*} {k : ℕ} (F : Finset ι)
    (f : ι → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∑ x∈F, halaszVinogradovCharacter (f x) α

lemma halasz_finite_phase_continuous {ι : Type*} {k : ℕ}
    (F : Finset ι) (f : ι → Fin k → ℤ) : Continuous (halaszFinitePhase F f) := by
  exact continuous_finsetSum F (fun x _ => halasz_vinogradov_character_continuous (f x))

lemma halasz_torus_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (f : (Fin k → AddCircle (1:ℝ)) → E) (hf : Continuous f) :
    Integrable f (halaszVinogradovHaar k) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem halasz_finite_phase_energy {ι : Type*} {k : ℕ} (F : Finset ι)
    (f : ι → Fin k → ℤ) :
    (∫ α, ‖halaszFinitePhase F f α‖^2 ∂halaszVinogradovHaar k) =
      (halaszFiberEnergy F f : ℝ) := by
  have hi (x y : ι) : Integrable (fun α =>
      halaszVinogradovCharacter (f x) α * conj (halaszVinogradovCharacter (f y) α))
      (halaszVinogradovHaar k) := by
    simp_rw [← halasz_vinogradov_character_neg,← halasz_vinogradov_character_add]
    exact halasz_vinogradov_character_integrable _
  have hc : (∫ α, halaszFinitePhase F f α * conj (halaszFinitePhase F f α)
      ∂halaszVinogradovHaar k) = (halaszFiberEnergy F f : ℂ) := by
    unfold halaszFinitePhase
    simp_rw [map_sum,sum_mul,mul_sum]
    rw [integral_finsetSum F (fun x _ => integrable_finsetSum F (fun y _ => hi x y))]
    simp_rw [integral_finsetSum F (fun y _ => hi _ y),halasz_vinogradov_character_inner]
    rw [halasz_fiber_energy_rows,Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    simp only [sum_boole]
    congr 2
    ext y
    simp only [mem_filter]
    exact and_congr_right (fun _ => eq_comm)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [Complex.mul_conj',Complex.ofReal_pow,Complex.ofReal_natCast] using hc

lemma halasz_finite_phase_product {ι κ : Type*} {k : ℕ} (F : Finset ι) (G : Finset κ)
    (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) :
    halaszFinitePhase (F×ˢG) (fun x => f x.1+g x.2) α =
      halaszFinitePhase F f α * halaszFinitePhase G g α := by
  simp only [halaszFinitePhase,sum_product,halasz_vinogradov_character_add,sum_mul,mul_sum]
  rw [sum_comm]

lemma halasz_finite_phase_power {ι : Type*} {k : ℕ} (F : Finset ι)
    (f : ι → Fin k → ℤ) (s : ℕ) (α : Fin k → AddCircle (1:ℝ)) :
    halaszFinitePhase (Fintype.piFinset (fun _ : Fin s => F))
        (fun x => ∑ i, f (x i)) α = (halaszFinitePhase F f α)^s := by
  rw [halaszFinitePhase,halaszFinitePhase,sum_pow']
  apply sum_congr rfl
  intro x _
  exact halasz_vinogradov_character_sum univ (fun i => f (x i)) α

theorem halasz_finite_mixed_moment {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) (s : ℕ) :
    (∫ α, ‖halaszFinitePhase F f α‖^2 * ‖halaszFinitePhase G g α‖^(2*s)
      ∂halaszVinogradovHaar k) =
      (halaszFiberEnergy (F×ˢFintype.piFinset (fun _ : Fin s => G))
        (fun x => f x.1+∑ i, g (x.2 i)) : ℝ) := by
  rw [← halasz_finite_phase_energy]
  apply integral_congr_ae
  filter_upwards [] with α
  rw [halasz_finite_phase_product F (Fintype.piFinset (fun _ : Fin s => G)) f
    (fun x => ∑ i, g (x i)),halasz_finite_phase_power,norm_mul,mul_pow,norm_pow]
  congr 1
  rw [← pow_mul,Nat.mul_comm s 2]

end TwoPointCorrelations

end OAI
end U26_12

section U26_13
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_congruence_exponent_sum {r k : ℕ} (hrk : r≤k) :
    (∑ j∈range k, (r-min (j+1) r)) = r*(r-1)/2 := by
  have hcut : (∑ j∈range r, (r-min (j+1) r)) =
      ∑ j∈range k, (r-min (j+1) r) := by
    apply sum_subset (range_mono hrk)
    intro j _ hj
    have hh : r≤j := Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))
    rw [Nat.min_eq_right (by omega),Nat.sub_self]
  rw [← hcut]
  calc
    _ = ∑ j∈range r, (r-1-j) := by
      apply sum_congr rfl
      intro j hj
      have hjr := mem_range.mp hj
      omega
    _ = ∑ j∈range r, j := sum_range_reflect (fun j => j) r
    _ = _ := sum_range_id r

theorem halasz_congruence_digit_product {p r k : ℕ} (hrk : r≤k) :
    (∏ j : Fin k, p^(r-min (j.val+1) r)) = p^(r*(r-1)/2) := by
  rw [prod_pow_eq_pow_sum]
  congr 1
  simpa only [← Fin.sum_univ_eq_sum_range] using halasz_congruence_exponent_sum hrk

end TwoPointCorrelations

end OAI
end U26_13

section U26_14
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma reciprocal_smooth_tail (P A : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (K : ℝ) (hK : 0 < K) (hA : ∀ a ∈ A, a ∈ Nat.factoredNumbers P)
    (hlarge : ∀ a ∈ A, K ≤ (a : ℝ)) :
    (∑ a ∈ A, 1 / (a : ℝ)) ≤
      K ^ (-(1 / 2) : ℝ) * smoothReciprocalProduct P (1 / 2 : ℝ) := by
  calc
    _ ≤ ∑ a ∈ A, K ^ (-(1 / 2) : ℝ) * (a : ℝ) ^ (-(1 / 2) : ℝ) := by
      apply sum_le_sum
      intro a ha
      have hap : (0 : ℝ) < a := hK.trans_le (hlarge a ha)
      have he : 1 / (a : ℝ) = (a : ℝ) ^ (-(1 / 2) : ℝ) *
          (a : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_add hap]
        norm_num [Real.rpow_neg_one]
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hK (hlarge a ha) (by norm_num)) (by positivity)
    _ = K ^ (-(1 / 2) : ℝ) * ∑ a ∈ A, (a : ℝ) ^ (-(1 / 2) : ℝ) :=
      (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (smooth_reciprocal_sum_le P A hP (1 / 2) (by norm_num) hA) (by positivity)

lemma smooth_part_tail_density (q K N : ℕ) (hK : 0 < K) :
    (∑ v ∈ range N, if K < primeSmoothPart q.primeFactors (v + 1)
      then (1 : ℝ) else 0) ≤
      (N : ℝ) * (K : ℝ) ^ (-(1 / 2) : ℝ) *
        smoothReciprocalProduct q.primeFactors (1 / 2 : ℝ) := by
  let A := (Icc (K + 1) N).filter (fun a => a.primeFactors ⊆ q.primeFactors)
  have hA (a : ℕ) (ha : a ∈ A) : 0 < a := by
    have hh := (mem_Icc.mp (mem_filter.mp ha).1).1
    omega
  have hsum : (∑ v ∈ range N, if K < primeSmoothPart q.primeFactors (v + 1)
      then (1 : ℝ) else 0) ≤ ∑ a ∈ A, ((N / a : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ v ∈ range N, ∑ a ∈ A, if a ∣ v + 1 then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro v hv
        apply (smoothPart_tail_indicator q (v + 1) K (by omega)).trans
        apply sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨ha, hs⟩ := mem_filter.mp ha
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
            (mem_Icc.mp ha).2.trans (by have hv' := mem_range.mp hv; omega)⟩, hs⟩
        · intro a _ _
          split_ifs <;> positivity
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        have hh := congrArg (fun n : ℕ => (n : ℝ)) (Nat.card_multiples N a)
        simpa only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero] using hh
  have hmass := reciprocal_smooth_tail q.primeFactors A
    (fun p hp => Nat.prime_of_mem_primeFactors hp) (K : ℝ)
    (by exact_mod_cast hK)
    (fun a ha => Nat.mem_factoredNumbers_of_primeFactors_subset (hA a ha).ne'
      (mem_filter.mp ha).2)
    (fun a ha => by exact_mod_cast (show K ≤ a by
      have hh := (mem_Icc.mp (mem_filter.mp ha).1).1; omega))
  calc
    _ ≤ ∑ a ∈ A, ((N / a : ℕ) : ℝ) := hsum
    _ ≤ ∑ a ∈ A, (N : ℝ) / a := sum_le_sum (fun _ _ => Nat.cast_div_le)
    _ = (N : ℝ) * ∑ a ∈ A, 1 / (a : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N)).trans_eq (by ring)

end TwoPointCorrelations

end OAI
end U26_14

section U26_15
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtPrimeSquareCount (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ^ 2 ∣ n then 1 else 0

lemma mrtPrimeSquareCount_nonneg (P : Finset ℕ) (n : ℕ) :
    0 ≤ mrtPrimeSquareCount P n := by
  unfold mrtPrimeSquareCount
  exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma mrt_prime_square_joint_count (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ Icc 1 N, (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
      (if q ^ 2 ∣ n then (1 : ℝ) else 0)) ≤
      (N : ℝ) * ((if p = q then 1 / (p : ℝ) ^ 2 else 0) +
        (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2)) := by
  by_cases hpq : p = q
  · subst q
    have he (n : ℕ) : (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
        (if p ^ 2 ∣ n then (1 : ℝ) else 0) =
        (if p ^ 2 ∣ n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    simp_rw [he]
    rw [mrt_count_multiples (pow_pos hp.pos 2)]
    simp only [ite_true]
    calc
      _ ≤ (N : ℝ) / (p ^ 2 : ℕ) := Nat.cast_div_le
      _ = (N : ℝ) * (1 / (p : ℝ) ^ 2) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (Nat.cast_nonneg N)
  · have hc : Nat.Coprime (p ^ 2) (q ^ 2) := ((Nat.coprime_primes hp hq).mpr hpq).pow 2 2
    have hd (n : ℕ) : p ^ 2 * q ^ 2 ∣ n ↔ p ^ 2 ∣ n ∧ q ^ 2 ∣ n := by
      constructor
      · intro h
        exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
      · rintro ⟨h1, h2⟩
        exact hc.mul_dvd_of_dvd_of_dvd h1 h2
    have he (n : ℕ) : (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
        (if q ^ 2 ∣ n then (1 : ℝ) else 0) =
        (if p ^ 2 * q ^ 2 ∣ n then (1 : ℝ) else 0) := by
      simp only [hd]
      split_ifs <;> simp_all
    simp_rw [he]
    rw [mrt_count_multiples (Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hq.pos 2)),
      ite_eq_right hpq, zero_add]
    convert (Nat.cast_div_le (m := N) (n := p ^ 2 * q ^ 2) :
      ((N / (p ^ 2 * q ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) / (p ^ 2 * q ^ 2 : ℕ)) using 1
    push_cast
    ring

theorem mrt_prime_square_count_second_moment (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (mrtPrimeSquareCount P n) ^ 2) ≤
      (N : ℝ) * ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
        (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have he (n : ℕ) : (mrtPrimeSquareCount P n) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
        (if q ^ 2 ∣ n then (1 : ℝ) else 0) := by
    unfold mrtPrimeSquareCount
    rw [pow_two, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
  simp_rw [he]
  rw [sum_comm (s := Icc 1 N) (t := P)]
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Icc 1 N,
        (if p ^ 2 ∣ n then (1 : ℝ) else 0) *
        (if q ^ 2 ∣ n then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro p _
      exact sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (N : ℝ) *
        ((if p = q then 1 / (p : ℝ) ^ 2 else 0) +
          (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2)) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      exact mrt_prime_square_joint_count N p q (hP p hp) (hP q hq)
    _ = _ := by
      simp_rw [← mul_sum]
      congr 1
      simp only [sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro p hp
        simp [hp]
      · calc
          _ = ∑ p ∈ P, (1 / (p : ℝ) ^ 2) * (∑ q ∈ P, 1 / (q : ℝ) ^ 2) := by
            apply sum_congr rfl
            intro p _
            exact (mul_sum _ _ _).symm
          _ = _ := by rw [← sum_mul, pow_two]

theorem mrt_prime_square_coefficient_mass (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ≤ mrtPrimeSquareCount P n) :
    (∑ n ∈ Ioc N (2 * N), ‖b n / (n : ℂ)‖ ^ 2) ≤
      (2 / (N : ℝ)) * ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
        (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (2 * N), ((mrtPrimeSquareCount P n) / (N : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro n hn
      rw [norm_div, Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div₀ (mrtPrimeSquareCount_nonneg P n) (hb n hn) hNr
        (by exact_mod_cast (mem_Ioc.mp hn).1.le)
    _ = (N : ℝ)⁻¹ ^ 2 * ∑ n ∈ Ioc N (2 * N), (mrtPrimeSquareCount P n) ^ 2 := by
      simp_rw [div_eq_mul_inv, mul_pow]
      rw [← sum_mul, mul_comm]
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ∑ n ∈ Icc 1 (2 * N), (mrtPrimeSquareCount P n) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ((2 * N : ℕ) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mrt_prime_square_count_second_moment P hP (2 * N))
        (by positivity)
    _ = _ := by
      push_cast
      field_simp

theorem mrt_prime_square_dyadic_mean (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ≤ mrtPrimeSquareCount P n)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtDyadicPolynomial b N t‖ ^ 2) ≤
      32 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := mrt_dirichlet_mean_square_subset (Ioc N (2 * N)) (N := 2 * N)
    (by intro n hn; exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega,
      (mem_Ioc.mp hn).2⟩) (fun n => b n / (n : ℂ)) hT
  apply hm.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + (2 * N : ℕ)) * ((2 / (N : ℝ)) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mrt_prime_square_coefficient_mass P hP b hN hb)
        (by positivity)
    _ = 16 * Real.exp 1 * (T / (N : ℝ) + 2) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
      push_cast
      field_simp; ring
    _ ≤ _ := by
      have hc : 0 ≤ (∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 := by positivity
      nlinarith [mul_nonneg (Real.exp_pos 1).le hc,
        mul_nonneg (div_nonneg hT.le hNr.le) (mul_nonneg (Real.exp_pos 1).le hc)]

end TwoPointCorrelations

end OAI
end U26_15

section U26_16
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtRamareWeight (P : Finset ℕ) (n p : ℕ) : ℝ :=
  if p ∣ n then 1 / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℝ) else 0

lemma mrtRamareWeight_nonneg (P : Finset ℕ) (n p : ℕ) :
    0 ≤ mrtRamareWeight P n p := by
  unfold mrtRamareWeight
  split_ifs <;> positivity

lemma mrt_ramare_weight_le_count (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p n : ℕ} (hp : p ∈ P) (hpn : p ∣ n) :
    mrtRamareWeight P n p ≤ 1 / (finitePrimeDivisorCount P n : ℝ) := by
  have hcount := mrt_prime_divisor_count_mul P hP hp (n / p)
  rw [Nat.mul_div_cancel' hpn] at hcount
  have hc : finitePrimeDivisorCount P n ≤ finitePrimeDivisorCount P (n / p) + 1 := by
    rw [hcount]
    split_ifs <;> omega
  have hpos : (0 : ℝ) < finitePrimeDivisorCount P n := by
    exact_mod_cast finitePrimeDivisorCount_pos_of_mem hp hpn
  rw [mrtRamareWeight, ite_eq_left hpn]
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast hc)

theorem mrt_ramare_weight_sum_le_one (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (∑ p ∈ P, mrtRamareWeight P n p) ≤ 1 := by
  by_cases hc : finitePrimeDivisorCount P n = 0
  · have hz : ∀ p ∈ P, ¬p ∣ n := by
      intro p hp hpn
      have := finitePrimeDivisorCount_pos_of_mem hp hpn
      omega
    have hs : (∑ p ∈ P, mrtRamareWeight P n p) = 0 := by
      apply sum_eq_zero
      intro p hp
      simp only [mrtRamareWeight, ite_eq_right (hz p hp)]
    rw [hs]
    norm_num
  · calc
      _ ≤ ∑ p ∈ P, if p ∣ n then 1 / (finitePrimeDivisorCount P n : ℝ) else 0 := by
        apply sum_le_sum
        intro p hp
        by_cases hpn : p ∣ n
        · rw [ite_eq_left hpn]
          exact mrt_ramare_weight_le_count P hP hp hpn
        · simp only [mrtRamareWeight, ite_eq_right hpn, le_refl]
      _ = 1 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← finitePrimeDivisorCount_eq_card]
        exact mul_one_div_cancel (by exact_mod_cast hc)

theorem mrt_ramare_weighted_contraction (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ p ∈ P, ‖z p‖ ≤ 1) :
    ‖∑ p ∈ P, (mrtRamareWeight P n p : ℂ) * z p‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P, mrtRamareWeight P n p := by
      apply sum_le_sum
      intro p hp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mrtRamareWeight_nonneg P n p)]
      exact (mul_le_mul_of_nonneg_left (hz p hp) (mrtRamareWeight_nonneg P n p)).trans_eq
        (mul_one _)
    _ ≤ 1 := mrt_ramare_weight_sum_le_one P hP n

end TwoPointCorrelations

end OAI
end U26_16

section U26_17
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical BigOperators

def mrtPrimeAvoids (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n

noncomputable def mrtPrimeMask (P : Finset ℕ) (n : ℕ) : ℝ :=
  if mrtPrimeAvoids P n then 1 else 0

def mrtTypical {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) : Prop :=
  ∀ j ∈ J, ∃ p ∈ P j, p ∣ n

lemma mrtPrimeMask_bounds (P : Finset ℕ) (n : ℕ) :
    0 ≤ mrtPrimeMask P n ∧ mrtPrimeMask P n ≤ 1 := by
  unfold mrtPrimeMask
  split_ifs <;> norm_num

lemma mrtPrimeAvoids_union (P Q : Finset ℕ) (n : ℕ) :
    mrtPrimeAvoids (P ∪ Q) n ↔ mrtPrimeAvoids P n ∧ mrtPrimeAvoids Q n := by
  simp only [mrtPrimeAvoids, mem_union]
  aesop

lemma mrtPrimeMask_union (P Q : Finset ℕ) (n : ℕ) :
    mrtPrimeMask (P ∪ Q) n = mrtPrimeMask P n * mrtPrimeMask Q n := by
  simp only [mrtPrimeMask, mrtPrimeAvoids_union]
  by_cases hp : mrtPrimeAvoids P n <;> by_cases hq : mrtPrimeAvoids Q n <;> simp [hp, hq]

lemma mrtPrimeAvoids_mul (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m n : ℕ) :
    mrtPrimeAvoids P (m * n) ↔ mrtPrimeAvoids P m ∧ mrtPrimeAvoids P n := by
  simp only [mrtPrimeAvoids]
  constructor
  · intro h
    exact ⟨fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n),
      fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩
  · rintro ⟨hm, hn⟩ p hp hdiv
    exact ((hP p hp).dvd_mul.mp hdiv).elim (hm p hp) (hn p hp)

lemma mrtPrimeMask_mul (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m n : ℕ) :
    mrtPrimeMask P (m * n) = mrtPrimeMask P m * mrtPrimeMask P n := by
  simp only [mrtPrimeMask, mrtPrimeAvoids_mul P hP]
  by_cases hm : mrtPrimeAvoids P m <;> by_cases hn : mrtPrimeAvoids P n <;> simp [hm, hn]

lemma mrtPrimeMask_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    mrtPrimeMask P 1 = 1 := by
  unfold mrtPrimeMask
  apply ite_eq_left
  intro p hp hdiv
  exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one hdiv)

lemma mrtPrimeMask_prime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {p : ℕ} (hp : p.Prime) : mrtPrimeMask P p = if p ∈ P then 0 else 1 := by
  have he : mrtPrimeAvoids P p ↔ p ∉ P := by
    constructor
    · intro h hmem
      exact h p hmem (dvd_refl p)
    · intro h q hq hqp
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp hqp
      exact h (heq ▸ hq)
  simp only [mrtPrimeMask, he]
  split_ifs <;> simp_all

lemma mrtPrimeMask_biUnion {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) :
    mrtPrimeMask (J.biUnion P) n = ∏ j ∈ J, mrtPrimeMask (P j) n := by
  induction J using Finset.induction_on with
  | empty => simp [mrtPrimeMask, mrtPrimeAvoids]
  | @insert j J hj ih =>
    rw [biUnion_insert, mrtPrimeMask_union, prod_insert hj, ih]

lemma mrtTypical_prod {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) :
    (∏ j ∈ J, (1 - mrtPrimeMask (P j) n)) = if mrtTypical J P n then 1 else 0 := by
  induction J using Finset.induction_on with
  | empty => simp [mrtTypical]
  | @insert j J hj ih =>
    rw [prod_insert hj, ih]
    have he : mrtTypical (insert j J) P n ↔
        (¬ mrtPrimeAvoids (P j) n) ∧ mrtTypical J P n := by
      simp only [mrtTypical, mem_insert, mrtPrimeAvoids]
      push Not
      aesop
    rw [he]
    by_cases ha : mrtPrimeAvoids (P j) n <;> by_cases ht : mrtTypical J P n <;>
      simp [mrtPrimeMask, ha, ht]

theorem mrtTypical_inclusion_exclusion {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (n : ℕ) :
    (∑ I ∈ J.powerset, (-1 : ℝ) ^ I.card * mrtPrimeMask (I.biUnion P) n) =
      if mrtTypical J P n then 1 else 0 := by
  rw [← mrtTypical_prod, prod_sub]
  apply sum_congr rfl
  intro I _
  rw [prod_const_one, mul_one, mrtPrimeMask_biUnion]

lemma mrtPrimeAvoids_of_lt (P : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hP : ∀ p ∈ P, d < p) : mrtPrimeAvoids P d := by
  intro p hp hpd
  exact (not_le_of_gt (hP p hp)) (Nat.le_of_dvd hd hpd)

theorem mrtTypical_mul_of_avoids {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime) {d : ℕ}
    (hd : mrtPrimeAvoids (J.biUnion P) d) (n : ℕ) :
    mrtTypical J P (d * n) ↔ mrtTypical J P n := by
  constructor
  · intro h j hj
    obtain ⟨p, hp, hpdn⟩ := h j hj
    refine ⟨p, hp, ?_⟩
    exact ((hP j hj p hp).dvd_mul.mp hpdn).resolve_left
      (hd p (mem_biUnion.mpr ⟨j, hj, hp⟩))
  · intro h j hj
    obtain ⟨p, hp, hpn⟩ := h j hj
    exact ⟨p, hp, dvd_mul_of_dvd_right hpn d⟩

lemma mrtPrimeMask_complex_oneBounded (P : Finset ℕ) :
    OneBounded (fun n => (mrtPrimeMask P n : ℂ)) := by
  intro n _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mrtPrimeMask_bounds P n).1]
  exact (mrtPrimeMask_bounds P n).2

lemma mrtPrimeMask_complex_multiplicative (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Multiplicative (fun n => (mrtPrimeMask P n : ℂ)) := by
  intro m n _ _ _
  simp only [mrtPrimeMask_mul P hP, Complex.ofReal_mul]

end TwoPointCorrelations

end OAI
end U26_17

section U26_18
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def dilationSequence (a : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if a ∣ n then f (n / a) else 0

lemma additiveCharacter_nat_mul (α : ℝ) (a m : ℕ) :
    additiveCharacter α (a * m) = additiveCharacter (a * α) m := by
  unfold additiveCharacter
  congr 1
  push_cast
  ring

lemma shortExponentialSum_dilation (f : ℕ → ℂ) (a D v : ℕ)
    (ha : 0 < a) (α : ℝ) :
    shortExponentialSum (dilationSequence a f) D α v =
      shortExponentialSum f ((v + D) / a - v / a) (a * α) ((v / a : ℕ) : ℝ) := by
  have hle : v / a ≤ (v + D) / a := Nat.div_le_div_right (Nat.le_add_right _ _)
  rw [shortExponentialSum_at_nat, shortExponentialSum_at_nat,
    Nat.add_sub_of_le hle]
  have hleft : (∑ n ∈ Icc (v + 1) (v + D),
      dilationSequence a f n * additiveCharacter α n) =
      ∑ n ∈ (Icc (v + 1) (v + D)).filter (fun n => a ∣ n),
        f (n / a) * additiveCharacter α n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    unfold dilationSequence
    split_ifs <;> simp
  rw [hleft]
  symm
  apply sum_bij (fun m _ => a * m)
  · intro m hm
    obtain ⟨hm0, hm1⟩ := mem_Icc.mp hm
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right a m⟩
    · have ht : v < a * m := by
        have hh := (Nat.div_lt_iff_lt_mul ha).mp (show v / a < m by omega)
        simpa only [Nat.mul_comm] using hh
      omega
    · have hh := (Nat.le_div_iff_mul_le ha).mp hm1
      simpa only [Nat.mul_comm] using hh
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left ha he
  · intro n hn
    obtain ⟨hnI, hd⟩ := mem_filter.mp hn
    obtain ⟨hn0, hn1⟩ := mem_Icc.mp hnI
    refine ⟨n / a, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hn1⟩,
      Nat.mul_div_cancel' hd⟩
    have he : v < a * (n / a) := by rw [Nat.mul_div_cancel' hd]; omega
    have hh : v / a < n / a := (Nat.div_lt_iff_lt_mul ha).mpr (by
      simpa only [Nat.mul_comm] using he)
    omega
  · intro m _
    rw [Nat.mul_div_cancel_left _ ha, additiveCharacter_nat_mul]

lemma quotient_window_length (a D v : ℕ) (_ha : 0 < a) :
    (v + D) / a - v / a = D / a ∨ (v + D) / a - v / a = D / a + 1 := by
  have hlo : v / a + D / a ≤ (v + D) / a := Nat.div_add_div_le_add_div
  have hhi := Nat.add_div_le_div_add_div_add_one v D a
  generalize (v + D) / a = t at *
  generalize v / a = u at *
  generalize D / a = w at *
  omega

lemma norm_shortWindowSum_le_succ (f : ℕ → ℂ) (hf : OneBounded f)
    (D v : ℕ) (α : ℝ) :
    ‖shortWindowSum f D α v‖ ≤ ‖shortWindowSum f (D + 1) α v‖ + 1 := by
  have he : shortWindowSum f (D + 1) α v = shortWindowSum f D α v +
      f (v + D + 1) * additiveCharacter α (D + 1) := by
    simp only [shortWindowSum, sum_range_succ]
  have hn : ‖f (v + D + 1) * additiveCharacter α (D + 1)‖ ≤ 1 := by
    rw [norm_mul, norm_additiveCharacter, mul_one]
    exact hf _ (by omega)
  have ht := norm_sub_le (shortWindowSum f (D + 1) α v)
    (f (v + D + 1) * additiveCharacter α (D + 1))
  have ht' : ‖shortWindowSum f D α v‖ ≤
      ‖shortWindowSum f (D + 1) α v‖ +
        ‖f (v + D + 1) * additiveCharacter α (D + 1)‖ := by
    simpa only [he, add_sub_cancel_right] using ht
  linarith

lemma norm_shortExponentialSum_dilation_le (f : ℕ → ℂ) (hf : OneBounded f)
    (a D v : ℕ) (ha : 0 < a) (α : ℝ) :
    ‖shortExponentialSum (dilationSequence a f) D α v‖ ≤
      ‖shortWindowSum f (D / a + 1) (a * α) (v / a)‖ + 1 := by
  rw [shortExponentialSum_dilation f a D v ha α,
    norm_shortExponentialSum_eq_window]
  rcases quotient_window_length a D v ha with he | he
  · rw [he]
    exact norm_shortWindowSum_le_succ f hf _ _ _
  · rw [he]
    exact le_add_of_nonneg_right zero_le_one

lemma quotient_sample_sum_le (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (a Y : ℕ) (ha : 0 < a) :
    (∑ v ∈ range Y, F (v / a)) ≤
      (a : ℝ) * ∑ m ∈ range (Y / a + 1), F m := by
  have hb : (∑ v ∈ range Y, F (v / a)) ≤
      ∑ x ∈ range (Y / a + 1) ×ˢ range a, F x.1 := by
    apply sum_le_sum_of_injOn (fun v => (v / a, v % a))
    · intro v _ w _ he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      nlinarith [Nat.div_add_mod v a, Nat.div_add_mod w a]
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (by
        have hh : v / a ≤ Y / a := Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp hv))
        exact Nat.lt_succ_of_le hh),
        mem_range.mpr (Nat.mod_lt _ ha)⟩
    · intro v _
      exact le_rfl
    · intro x _ _
      exact hF x.1
  apply hb.trans_eq
  rw [sum_product]
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]

end TwoPointCorrelations

end OAI
end U26_18

section U26_19
namespace OAI

namespace TwoPointCorrelations

lemma minor_arc_circle_norm_le (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x (0 : ℤ)

lemma minor_arc_rational_norm {a q : ℤ} (hq : 0 < q) (hqa : ¬q ∣ a) :
    1 / (q : ℝ) ≤ ‖(((a : ℝ) / (q : ℝ)) : UnitAddCircle)‖ := by
  let j := round ((a : ℝ) / (q : ℝ))
  have hz : a - j * q ≠ 0 := by
    intro he
    apply hqa
    refine ⟨j, ?_⟩
    have hh : a = j * q := sub_eq_zero.mp he
    simpa only [mul_comm] using hh
  have hb : (1 : ℝ) ≤ |(a : ℝ) - (j : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs hz
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [UnitAddCircle.norm_eq]
  have he : |(a : ℝ) / (q : ℝ) - (j : ℝ)| = |(a : ℝ) - (j : ℝ) * q| / (q : ℝ) := by
    calc
      _ = |((a : ℝ) - (j : ℝ) * q) / (q : ℝ)| := by congr 1; field_simp
      _ = _ := by rw [abs_div, abs_of_pos hqr]
  change 1 / (q : ℝ) ≤ |(a : ℝ) / (q : ℝ) - (j : ℝ)|
  rw [he]
  exact div_le_div_of_nonneg_right hb hqr.le

lemma minor_arc_perturbed_rational {a q : ℤ} {x : ℝ} (hq : 0 < q) (hqa : ¬q ∣ a)
    (hx : |x - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ))) :
    1 / (2 * (q : ℝ)) ≤ ‖(x : UnitAddCircle)‖ := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrat := minor_arc_rational_norm hq hqa
  have herr := (minor_arc_circle_norm_le (x - (a : ℝ) / (q : ℝ))).trans hx
  rw [AddCircle.coe_sub] at herr
  have ht := norm_le_norm_add_norm_sub (x : UnitAddCircle) (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)
  have he : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by field_simp
  rw [he] at hrat
  linarith

lemma minor_arc_multiple_spacing {α : ℝ} {a q k : ℤ} (hq : 0 < q)
    (hqak : ¬q ∣ a * k) (hk : |(k : ℝ)| ≤ (q : ℝ) / 2)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    1 / (2 * (q : ℝ)) ≤ ‖(((k : ℝ) * α : ℝ) : UnitAddCircle)‖ := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  apply minor_arc_perturbed_rational hq hqak
  calc
    |(k : ℝ) * α - ((a * k : ℤ) : ℝ) / (q : ℝ)| =
        |(k : ℝ)| * |α - (a : ℝ) / (q : ℝ)| := by
      rw [← abs_mul]
      congr 1
      push_cast
      ring
    _ ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) :=
      mul_le_mul hk happrox (abs_nonneg _) (by positivity)
    _ = 1 / (2 * (q : ℝ)) := by field_simp

lemma minor_arc_pair_spacing {α : ℝ} {a q m n : ℤ} (hq : 0 < q)
    (hcop : IsCoprime q a) (hmn : m ≠ n)
    (hshort : |((m - n : ℤ) : ℝ)| ≤ (q : ℝ) / 2)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    1 / (2 * (q : ℝ)) ≤ dist (((m : ℝ) * α : ℝ) : UnitAddCircle)
      (((n : ℝ) * α : ℝ) : UnitAddCircle) := by
  have hk : m - n ≠ 0 := sub_ne_zero.mpr hmn
  have hnot : ¬q ∣ a * (m - n) := by
    intro hh
    have hd := hcop.dvd_of_dvd_mul_left hh
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hle := Int.natAbs_le_of_dvd_ne_zero hd hk
    have hlei : |q| ≤ |m - n| := by
      rw [← Int.natCast_natAbs q, ← Int.natCast_natAbs (m - n)]
      exact_mod_cast hle
    rw [abs_of_pos hq] at hlei
    have hler : (q : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by exact_mod_cast hlei
    linarith
  have h := minor_arc_multiple_spacing hq hnot hshort happrox
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  convert h using 1
  congr 2
  push_cast
  ring

end TwoPointCorrelations

end OAI
end U26_19

section U26_20
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped ComplexConjugate

lemma minor_arc_phase_four (α x₁ x₂ x₃ x₄ : ℝ) (m : ℕ) :
    additiveCharacter (α * x₁) m * additiveCharacter (α * x₂) m *
      conj (additiveCharacter (α * x₃) m) * conj (additiveCharacter (α * x₄) m) =
      additiveCharacter (α * (x₁ + x₂ - x₃ - x₄)) m := by
  simp only [additiveCharacter, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem minor_arc_prime_fourth (P : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) (α : ℝ) (a b : ℕ) :
    (∑ m ∈ Ico a b, ‖∑ p ∈ P, c p * additiveCharacter (α * p) m‖ ^ 4) ≤
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        minorArcGeometricBound ((b - a : ℕ) : ℝ)
          (α * ((p₁ : ℝ) + p₂ - p₃ - p₄)) := by
  apply (minor_arc_fourth_moment_bound P (Ico a b)
    (fun p m => c p * additiveCharacter (α * p) m)).trans
  apply sum_le_sum
  intro p₁ hp₁
  apply sum_le_sum
  intro p₂ hp₂
  apply sum_le_sum
  intro p₃ hp₃
  apply sum_le_sum
  intro p₄ hp₄
  let d := c p₁ * c p₂ * conj (c p₃) * conj (c p₄)
  have hd : ‖d‖ ≤ 1 := by
    dsimp [d]
    simp only [norm_mul, norm_conj]
    calc
      ‖c p₁‖ * ‖c p₂‖ * ‖c p₃‖ * ‖c p₄‖ ≤ 1 * 1 * 1 * 1 := by
        gcongr <;> first | exact hc _ hp₁ | exact hc _ hp₂ | exact hc _ hp₃ | exact hc _ hp₄
      _ = 1 := by norm_num
  have he : (∑ m ∈ Ico a b,
      (c p₁ * additiveCharacter (α * p₁) m) * (c p₂ * additiveCharacter (α * p₂) m) *
      conj (c p₃ * additiveCharacter (α * p₃) m) *
      conj (c p₄ * additiveCharacter (α * p₄) m)) =
      d * ∑ m ∈ Ico a b, additiveCharacter (α * ((p₁ : ℝ) + p₂ - p₃ - p₄)) m := by
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    rw [← minor_arc_phase_four]
    dsimp [d]
    simp only [map_mul]
    ring
  rw [he, norm_mul]
  calc
    _ ≤ 1 * ‖∑ m ∈ Ico a b, additiveCharacter (α * ((p₁ : ℝ) + p₂ - p₃ - p₄)) m‖ :=
      mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using
      minor_arc_geometric_bound (α * ((p₁ : ℝ) + p₂ - p₃ - p₄)) a b

end TwoPointCorrelations

end OAI
end U26_20

section U26_21
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma minor_arc_origin_interval_card (c H : ℕ) :
    (Icc (c - H) (c + 2 * H)).card ≤ 3 * H + 1 := by
  rw [Nat.card_Icc]
  omega

theorem minor_arc_origin_quadruples (X H A B C D : ℕ) (hA : 0 < A)
    (hB : B ≤ 2 * A) (hC : C ≤ 2 * A) (hD : D ≤ 2 * A)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT : ∀ v ∈ T, v.1.1 < X ∧ ∃ m : ℕ,
      (v.1.1 < A * m ∧ A * m ≤ v.1.1 + H) ∧
      (v.1.2 < B * m ∧ B * m ≤ v.1.2 + H) ∧
      (v.2.1 < C * m ∧ C * m ≤ v.2.1 + H) ∧
      (v.2.2 < D * m ∧ D * m ≤ v.2.2 + H)) :
    T.card ≤ X * (3 * H + 1) ^ 3 := by
  let box := fun k =>
    ({k} ×ˢ Icc ((B * k) / A - H) ((B * k) / A + 2 * H)) ×ˢ
      (Icc ((C * k) / A - H) ((C * k) / A + 2 * H) ×ˢ
        Icc ((D * k) / A - H) ((D * k) / A + 2 * H))
  have hsub : T ⊆ (range X).biUnion box := by
    rintro ⟨⟨k, l⟩, ⟨r, s⟩⟩ hv
    obtain ⟨hkX, m, hk, hl, hr, hs⟩ := hT _ hv
    apply mem_biUnion.mpr
    refine ⟨k, mem_range.mpr hkX, ?_⟩
    dsimp [box]
    simp only [mem_product, mem_singleton, mem_Icc]
    exact ⟨⟨True.intro, minor_arc_origin_bounds A B H k l m hA hB hk hl⟩,
      minor_arc_origin_bounds A C H k r m hA hC hk hr,
      minor_arc_origin_bounds A D H k s m hA hD hk hs⟩
  have hbox (k : ℕ) : (box k).card ≤ (3 * H + 1) ^ 3 := by
    dsimp [box]
    simp only [card_product, card_singleton, one_mul]
    have h₁ := minor_arc_origin_interval_card ((B * k) / A) H
    have h₂ := minor_arc_origin_interval_card ((C * k) / A) H
    have h₃ := minor_arc_origin_interval_card ((D * k) / A) H
    calc
      _ ≤ (3 * H + 1) * ((3 * H + 1) * (3 * H + 1)) :=
        Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)
      _ = _ := by ring
  calc
    T.card ≤ ((range X).biUnion box).card := card_le_card hsub
    _ ≤ ∑ k ∈ range X, (box k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range X, (3 * H + 1) ^ 3 := sum_le_sum (fun k _ => hbox k)
    _ = X * (3 * H + 1) ^ 3 := by simp

end TwoPointCorrelations

end OAI
end U26_21

section U26_22
namespace OAI

namespace TwoPointCorrelations

open Finset

def minorArcWindowInterval (M A k H : ℕ) : Finset ℕ :=
  Ico (k / A + 1) (min M ((k + H) / A + 1))

lemma mem_minorArcWindowInterval (M A k H m : ℕ) (hA : 0 < A) :
    m ∈ minorArcWindowInterval M A k H ↔
      m < M ∧ k < A * m ∧ A * m ≤ k + H := by
  unfold minorArcWindowInterval
  rw [mem_Ico, lt_min_iff]
  have hlow : k / A < m ↔ k < A * m := by
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hA : k / A < m ↔ k < m * A)
  have hhigh : m ≤ (k + H) / A ↔ A * m ≤ k + H := by
    simpa only [Nat.mul_comm] using
      (Nat.le_div_iff_mul_le hA : m ≤ (k + H) / A ↔ m * A ≤ k + H)
  omega

lemma minor_arc_interval_length (A k H a b : ℕ) (hA : 0 < A)
    (hwindow : ∀ m ∈ Ico a b, k < A * m ∧ A * m ≤ k + H) :
    ((b - a : ℕ) : ℝ) ≤ (H : ℝ) / A + 1 := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  by_cases hab : a < b
  · have ha := (hwindow a (mem_Ico.mpr ⟨le_rfl, hab⟩)).1
    have hb := (hwindow (b - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)).2
    have haR : (k : ℝ) < (A : ℝ) * a := by exact_mod_cast ha
    have hbR : (A : ℝ) * (b - 1 : ℕ) ≤ (k : ℝ) + H := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hbR
    rw [Nat.cast_sub (by omega : a ≤ b)]
    rw [show (H : ℝ) / A + 1 = ((H : ℝ) + A) / A by field_simp [hA0.ne']]
    apply (le_div_iff₀ hA0).mpr
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (by omega : b ≤ a), Nat.cast_zero]
    positivity

lemma minor_arc_geometric_mono {L V : ℝ} (h : L ≤ V) (α : ℝ) :
    minorArcGeometricBound L α ≤ minorArcGeometricBound V α := by
  unfold minorArcGeometricBound
  split_ifs
  · exact h
  · exact min_le_min h le_rfl

lemma minor_arc_geometric_window (A k H a b : ℕ) (hA : 0 < A)
    (hwindow : ∀ m ∈ Ico a b, k < A * m ∧ A * m ≤ k + H) (α : ℝ) :
    ‖∑ m ∈ Ico a b, additiveCharacter α m‖ ≤
      minorArcGeometricBound ((H : ℝ) / A + 1) α :=
  (minor_arc_geometric_bound α a b).trans
    (minor_arc_geometric_mono (minor_arc_interval_length A k H a b hA hwindow) α)

lemma minor_arc_four_window_kernel (M A B C D k l r s H : ℕ)
    (hA : 0 < A) (α : ℝ) :
    ‖∑ m ∈ (minorArcWindowInterval M A k H ∩ minorArcWindowInterval M B l H) ∩
        (minorArcWindowInterval M C r H ∩ minorArcWindowInterval M D s H),
      additiveCharacter α m‖ ≤ minorArcGeometricBound ((H : ℝ) / A + 1) α := by
  unfold minorArcWindowInterval
  rw [Ico_inter_Ico, Ico_inter_Ico, Ico_inter_Ico]
  apply minor_arc_geometric_window A k H _ _ hA
  intro m hm
  have hm' := mem_Ico.mp hm
  have hlow : k / A + 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm'.1
  have hhigh : m < (k + H) / A + 1 :=
    lt_of_lt_of_le hm'.2 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hmlow : k < A * m := by
    have hh : k / A < m := by omega
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hA).mp hh
  have hmhigh : A * m ≤ k + H := by
    have hh : m ≤ (k + H) / A := by omega
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hA).mp hh
  exact ⟨hmlow, hmhigh⟩

end TwoPointCorrelations

end OAI
end U26_22

section U26_23
namespace OAI

namespace TwoPointCorrelations

open Finset Complex

noncomputable def halaszLogTaylor (k : ℕ) (z h : ℝ) : ℝ :=
  ∑ i∈range k,(-1:ℝ)^i*(h/z)^(i+1)/(i+1)

lemma halasz_log_taylor_remainder (k : ℕ) {z h : ℝ}
    (hz : 0<z) (hh : 0≤h) (hhz : h≤z/2) :
    |Real.log (z+h)-Real.log z-halaszLogTaylor k z h|≤2*(h/z)^(k+1) := by
  have hu : 0≤h/z := div_nonneg hh hz.le
  have hu2 : h/z≤1/2 := (div_le_iff₀ hz).mpr (by linarith)
  have hu1 : |-(h/z)|<1 := by rw [abs_neg,abs_of_nonneg hu]; linarith
  have hl := Real.abs_log_sub_add_sum_range_le hu1 k
  have he : (∑ i∈range k, (-(h/z))^(i+1)/((i+1:ℕ):ℝ)) =
      -halaszLogTaylor k z h := by
    rw [halaszLogTaylor,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [neg_eq_neg_one_mul,mul_pow,pow_succ (-1:ℝ)]
    push_cast
    ring
  simp only [Nat.cast_add,Nat.cast_one] at he
  rw [he,sub_neg_eq_add,abs_neg,abs_of_nonneg hu] at hl
  have hlog : Real.log (z+h)=Real.log z+Real.log (1+h/z) := by
    rw [← Real.log_mul hz.ne' (by linarith : 1+h/z≠0)]
    congr 1
    field_simp
  rw [hlog]
  have hden : (h/z)^(k+1)/(1-h/z)≤2*(h/z)^(k+1) := by
    apply (div_le_iff₀ (by linarith : 0<1-h/z)).mpr
    nlinarith [pow_nonneg hu (k+1)]
  convert hl.trans hden using 1
  congr 1
  ring

lemma halasz_exp_phase_lipschitz (x y : ℝ) :
    ‖Complex.exp (Complex.I*(x:ℂ))-Complex.exp (Complex.I*(y:ℂ))‖≤|x-y| := by
  have he : Complex.exp (Complex.I*(x:ℂ))-Complex.exp (Complex.I*(y:ℂ))=
      Complex.exp (Complex.I*(y:ℂ))*
        (Complex.exp (Complex.I*((x-y:ℝ):ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y))

lemma halasz_log_taylor_phase (k : ℕ) {z h : ℝ} (t : ℝ)
    (hz : 0<z) (hh : 0≤h) (hhz : h≤z/2) :
    ‖Complex.exp (Complex.I*((t*Real.log (z+h):ℝ):ℂ))-
      Complex.exp (Complex.I*((t*(Real.log z+halaszLogTaylor k z h):ℝ):ℂ))‖≤
      2*|t| *(h/z)^(k+1) := by
  have hp := halasz_exp_phase_lipschitz (t*Real.log (z+h))
    (t*(Real.log z+halaszLogTaylor k z h))
  have he : t*Real.log (z+h)-t*(Real.log z+halaszLogTaylor k z h)=
      t*(Real.log (z+h)-Real.log z-halaszLogTaylor k z h) := by ring
  rw [he,abs_mul] at hp
  exact hp.trans (by
    have hh := mul_le_mul_of_nonneg_left (halasz_log_taylor_remainder k hz hh hhz)
      (abs_nonneg t)
    nlinarith)

end TwoPointCorrelations

end OAI
end U26_23

section U26_24
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_fiber_norm_sum {α β : Type*} (F : Finset α) (f : α → β) (z : β → ℂ) :
    ‖∑ a∈F,z (f a)‖≤∑ c∈F.image f,((F.filter (fun a => f a=c)).card:ℝ)*‖z c‖ := by
  apply (norm_sum_le _ _).trans_eq
  rw [← sum_fiberwise_of_maps_to (s := F) (t := F.image f) (g := f)
    (fun a ha => mem_image_of_mem f ha)]
  apply sum_congr rfl
  intro c _
  calc
    _ = ∑ _a∈F.filter (fun a => f a=c), ‖z c‖ := by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ = _ := by simp

theorem halasz_fiber_holder {α β : Type*} (F : Finset α) (f : α → β)
    (z : β → ℂ) {s : ℕ} (hs : 1≤s) :
    ‖∑ a∈F,z (f a)‖^(2*s) ≤ (F.card:ℝ)^(2*s-2)*
      (halaszFiberEnergy F f:ℝ)*(∑ c∈F.image f,‖z c‖^(2*s)) := by
  have h := halasz_finite_weighted_holder (F.image f)
    (fun c => ((F.filter (fun a => f a=c)).card:ℝ)) (fun c => ‖z c‖)
    (fun _ => Nat.cast_nonneg _) (fun _ => norm_nonneg _) hs
  have hcard : (∑ c∈F.image f,((F.filter (fun a => f a=c)).card:ℝ))=(F.card:ℝ) := by
    exact_mod_cast (card_eq_sum_card_image f F).symm
  have henergy : (∑ c∈F.image f,((F.filter (fun a => f a=c)).card:ℝ)^2)=
      (halaszFiberEnergy F f:ℝ) := by
    simp only [halaszFiberEnergy,Nat.cast_sum,Nat.cast_pow]
  rw [hcard,henergy] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (halasz_fiber_norm_sum F f z) _).trans h

end TwoPointCorrelations

end OAI
end U26_24

section U26_25
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_short_shift_error (f : ℕ → ℂ) (hf : ∀ n,‖f n‖≤1) (N d : ℕ) :
    ‖(∑ n∈range N,f (n+d))-(∑ n∈range N,f n)‖≤2*d := by
  have he : (∑ n∈range N,f (n+d))-(∑ n∈range N,f n)=
      (∑ n∈range d,f (n+N))-(∑ n∈range d,f n) := by
    have h1 := sum_range_add f N d
    have h2 := sum_range_add f d N
    rw [Nat.add_comm d N] at h2
    have hh := h1.symm.trans h2
    simp_rw [Nat.add_comm] at hh ⊢
    linear_combination -hh
  rw [he]
  have h1 : ‖∑ n∈range d,f (n+N)‖≤d := by
    calc
      _ ≤ ∑ n∈range d,‖f (n+N)‖ := norm_sum_le _ _
      _ ≤ ∑ _n∈range d,(1:ℝ) := sum_le_sum (fun _ _ => hf _)
      _ = _ := by simp
  have h2 : ‖∑ n∈range d,f n‖≤d := by
    calc
      _ ≤ ∑ n∈range d,‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n∈range d,(1:ℝ) := sum_le_sum (fun _ _ => hf _)
      _ = _ := by simp
  exact (norm_sub_le _ _).trans (by linarith)

theorem halasz_double_shift_averaging (f : ℕ → ℂ) (hf : ∀ n,‖f n‖≤1)
    (N M₁ M₂ : ℕ) (B : ℝ)
    (hB : ∀ n∈range N, ‖∑ a : Fin M₁,∑ b : Fin M₂,
      f (n+(a.val+1)*(b.val+1))‖≤B) :
    ((M₁*M₂:ℕ):ℝ)*‖∑ n∈range N,f n‖≤(N:ℝ)*B+2*((M₁*M₂:ℕ):ℝ)^2 := by
  let S := ∑ n∈range N,f n
  let T := ∑ a : Fin M₁,∑ b : Fin M₂,∑ n∈range N,f (n+(a.val+1)*(b.val+1))
  have he : T=∑ n∈range N,∑ a : Fin M₁,∑ b : Fin M₂,
      f (n+(a.val+1)*(b.val+1)) := by
    calc
      _ = ∑ a : Fin M₁,∑ n∈range N,∑ b : Fin M₂,f (n+(a.val+1)*(b.val+1)) := by
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
      _ = _ := sum_comm
  have hT : ‖T‖≤(N:ℝ)*B := by
    rw [he]
    apply (norm_sum_le _ _).trans
    exact (sum_le_sum hB).trans_eq (by simp)
  have herror : ‖T-((M₁*M₂:ℕ):ℂ)*S‖≤2*((M₁*M₂:ℕ):ℝ)^2 := by
    have he' : T-((M₁*M₂:ℕ):ℂ)*S=
        ∑ a : Fin M₁,∑ b : Fin M₂,((∑ n∈range N,
          f (n+(a.val+1)*(b.val+1)))-S) := by
      simp only [T,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_mul]
      ring
    rw [he']
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    calc
      _ ≤ ∑ _a : Fin M₁,∑ _b : Fin M₂,2*((M₁*M₂:ℕ):ℝ) := by
        apply sum_le_sum
        intro a _
        apply sum_le_sum
        intro b _
        have hh := halasz_short_shift_error f hf N ((a.val+1)*(b.val+1))
        have hab : (a.val+1)*(b.val+1)≤M₁*M₂ := Nat.mul_le_mul (by omega) (by omega)
        exact hh.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hab)
      _ = _ := by simp [pow_two]; ring
  calc
    _ = ‖((M₁*M₂:ℕ):ℂ)*S‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = ‖T+(((M₁*M₂:ℕ):ℂ)*S-T)‖ := by congr 1; ring
    _ ≤ ‖T‖+‖((M₁*M₂:ℕ):ℂ)*S-T‖ := norm_add_le _ _
    _ = ‖T‖+‖T-((M₁*M₂:ℕ):ℂ)*S‖ := by rw [norm_sub_rev]
    _ ≤ _ := add_le_add hT herror

end TwoPointCorrelations

end OAI
end U26_25

section U26_26
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Finset Set Metric
open scoped Classical ComplexConjugate

noncomputable def halaszTorusWindow {k : ℕ} (δ : Fin k → ℝ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  (Set.univ.pi (fun j => closedBall 0 (δ j))).indicator (fun _ => 1) α

lemma halasz_torus_window_measurable_set {k : ℕ} (δ : Fin k → ℝ) :
    MeasurableSet (Set.univ.pi (fun j => closedBall (0:AddCircle (1:ℝ)) (δ j))) := by
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_closedBall)

lemma halasz_torus_window_product {k : ℕ} (δ : Fin k → ℝ)
    (α : Fin k → AddCircle (1:ℝ)) :
    halaszTorusWindow δ α=∏ j,halaszCircleWindow (δ j) (α j) := by
  simp [halaszTorusWindow,halaszCircleWindow,Set.indicator,Finset.prod_boole]

lemma halasz_torus_window_memLp {k : ℕ} (δ : Fin k → ℝ) :
    MemLp (halaszTorusWindow δ) 2 (halaszVinogradovHaar k) :=
  (memLp_const (1:ℂ)).indicator (halasz_torus_window_measurable_set δ).nullMeasurableSet

lemma halasz_torus_window_norm_square {k : ℕ} (δ : Fin k → ℝ)
    (α : Fin k → AddCircle (1:ℝ)) :
    ‖halaszTorusWindow δ α‖^2=
      ∏ j,(closedBall (0:AddCircle (1:ℝ)) (δ j)).indicator (fun _ => (1:ℝ)) (α j) := by
  rw [halasz_torus_window_product,norm_prod,← Finset.prod_pow]
  apply prod_congr rfl
  intro j _
  by_cases h : α j∈closedBall (0:AddCircle (1:ℝ)) (δ j) <;>
    simp [halaszCircleWindow,h]

lemma halasz_torus_window_square_integral {k : ℕ} (δ : Fin k → ℝ)
    (hδ : ∀ j, 0≤δ j) (hδhalf : ∀ j,δ j≤1/2) :
    (∫ α, ‖halaszTorusWindow δ α‖^2 ∂halaszVinogradovHaar k)=∏ j,2*δ j := by
  simp_rw [halasz_torus_window_norm_square]
  unfold halaszVinogradovHaar
  rw [integral_fintype_prod_eq_prod]
  apply prod_congr rfl
  intro j _
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one,
    halasz_circle_window_volume (hδ j) (hδhalf j)]

lemma halasz_torus_window_coefficient {k : ℕ} (δ : Fin k → ℝ) (m : Fin k → ℤ)
    (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (hphase : ∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)≤‖∫ α,conj (halaszVinogradovCharacter m α)*halaszTorusWindow δ α
      ∂halaszVinogradovHaar k‖ := by
  simp_rw [halasz_torus_window_product,halaszVinogradovCharacter,map_prod,← prod_mul_distrib]
  unfold halaszVinogradovHaar
  change (∏ j,δ j)≤‖∫ α,∏ j,(fun x : AddCircle (1:ℝ) =>
    conj (fourier (m j) x)*halaszCircleWindow (δ j) x) (α j)
      ∂Measure.pi (fun _ : Fin k => AddCircle.haarAddCircle)‖
  have hi := integral_fintype_prod_eq_prod
    (E := fun _ : Fin k => AddCircle (1:ℝ))
    (μ := fun _ : Fin k => AddCircle.haarAddCircle)
    (fun j x => conj (fourier (m j) x)*halaszCircleWindow (δ j) x)
  rw [hi,norm_prod]
  apply prod_le_prod₀ (fun j _ => hδ j)
  intro j _
  exact halasz_circle_window_coefficient (hδ j) (hδhalf j) (hphase j)

end TwoPointCorrelations

end OAI
end U26_26

section U26_27
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_bounded_square_set_energy (G : ℝ → ℂ) (hG : Continuous G)
    {T B : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : MeasurableSet E)
    (hET : E ⊆ Set.Ioc (-T) T) (hbound : ∀ t ∈ E, ‖G t‖^2 ≤ B) :
    (∫ t in E, ‖G t‖^2) ≤ B*(∫ _t in E, (1:ℝ)) := by
  have hi1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) E := by
    have hh := mrt_continuous_square_integrable
      (F := fun _ : ℝ => (1:ℂ)) continuous_const hT hET
    simpa only [norm_one, one_pow] using hh
  calc
    _ ≤ ∫ t in E, B*(1:ℝ) :=
      setIntegral_mono_on (mrt_continuous_square_integrable hG hT hET)
        (hi1.const_mul _) hE (fun t ht => by simpa only [mul_one] using hbound t ht)
    _ = _ := integral_const_mul _ _

theorem mrt_prime_large_set_measure (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N)
    {T V : ℝ} (hT : 0 < T) (hV : 0 < V) {E : Set ℝ}
    (hE : MeasurableSet E) (hET : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤
      ‖mrtExponentialPolynomial P a (fun p => -Real.log (p:ℝ)) t‖) :
    (∫ _t in E, (1:ℝ)) ≤
      (8*Real.exp 1*(T+(N^r:ℕ))*(r.factorial:ℝ)*(∑ p ∈ P, ‖a p‖^2)^r)/V^(2*r) := by
  let f := mrtExponentialPolynomial P a (fun p => -Real.log (p:ℝ))
  have hf : Continuous f := mrtExponentialPolynomial_continuous _ _ _
  have hi : IntegrableOn (fun t => ‖f t‖^(2*r)) (Set.Ioc (-T) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((hf.norm.pow _).intervalIntegrable _ _)
  have hi1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) E := by
    have hh := mrt_continuous_square_integrable
      (F := fun _ : ℝ => (1:ℂ)) continuous_const hT.le hET
    simpa only [norm_one, one_pow] using hh
  apply (le_div_iff₀ (pow_pos hV _)).mpr
  calc
    _ = ∫ t in E, V^(2*r)*(1:ℝ) := by rw [integral_const_mul]; ring
    _ ≤ ∫ t in E, ‖f t‖^(2*r) := by
      apply setIntegral_mono_on (hi1.const_mul _) (hi.mono_set hET) hE
      intro t ht
      simpa only [mul_one] using pow_le_pow_left₀ hV.le (hlarge t ht) _
    _ ≤ ∫ t in -T..T, ‖f t‖^(2*r) := by
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      exact setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => by positivity))
        (Filter.Eventually.of_forall hET)
    _ ≤ _ := mrt_prime_polynomial_moment P a N r hP hN hT

theorem mrt_prime_large_set_weighted_energy (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N)
    {T V B : ℝ} (hT : 0 < T) (hV : 0 < V) (hB : 0 ≤ B)
    {E : Set ℝ} (hE : MeasurableSet E) (hET : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤
      ‖mrtExponentialPolynomial P a (fun p => -Real.log (p:ℝ)) t‖)
    (G : ℝ → ℂ) (hG : Continuous G) (hbound : ∀ t ∈ E, ‖G t‖^2 ≤ B) :
    (∫ t in E, ‖G t‖^2) ≤ B *
      ((8*Real.exp 1*(T+(N^r:ℕ))*(r.factorial:ℝ)*(∑ p ∈ P, ‖a p‖^2)^r)/V^(2*r)) := by
  have hi1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) E := by
    have hh := mrt_continuous_square_integrable
      (F := fun _ : ℝ => (1:ℂ)) continuous_const hT.le hET
    simpa only [norm_one, one_pow] using hh
  calc
    _ ≤ ∫ t in E, B*(1:ℝ) :=
      setIntegral_mono_on (mrt_continuous_square_integrable hG hT.le hET)
        (hi1.const_mul _) hE (fun t ht => by simpa only [mul_one] using hbound t ht)
    _ = B*(∫ _t in E, (1:ℝ)) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mrt_prime_large_set_measure P a N r hP hN hT hV hE hET hlarge) hB

end TwoPointCorrelations

end OAI
end U26_27

section U26_28
namespace OAI

namespace TwoPointCorrelations

open Complex MeasureTheory Set

lemma mrt_window_multiplier_integral (a t : ℝ) :
    mrtWindowMultiplier a t =
      ∫ y in (0 : ℝ)..a, Complex.exp (((1 : ℂ) + (t : ℂ) * I) * y) := by
  rw [integral_exp_mul_complex (mrt_one_add_imaginary_ne_zero t)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mrtWindowMultiplier]

lemma mrt_window_multiplier_small {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ‖mrtWindowMultiplier a t‖ ≤ a * Real.exp a := by
  rw [mrt_window_multiplier_integral]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := a) (C := Real.exp a)
    (f := fun y : ℝ => Complex.exp (((1 : ℂ) + (t : ℂ) * I) * y)) (fun y hy => ?_)
  · simpa only [sub_zero, abs_of_nonneg ha, mul_comm] using hh
  · rw [uIoc_of_le ha] at hy
    have he : ‖Complex.exp (((1 : ℂ) + (t : ℂ) * I) * y)‖ = Real.exp y := by
      rw [Complex.norm_exp]
      simp
    rw [he]
    exact Real.exp_le_exp.mpr hy.2

theorem mrt_relative_window_multiplier {u : ℝ} (hu : 0 ≤ u) (hu3 : u ≤ 3) (t : ℝ) :
    ‖mrtWindowMultiplier (Real.log (1 + u)) t‖ ^ 2 ≤
      min (16 * u ^ 2) (25 / (1 + t ^ 2)) := by
  have hu0 : 0 < 1 + u := by linarith
  have hlog : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have hlogu : Real.log (1 + u) ≤ u := by
    have hh := Real.log_le_sub_one_of_pos hu0
    linarith
  have hsmall : ‖mrtWindowMultiplier (Real.log (1 + u)) t‖ ≤ 4 * u := by
    apply (mrt_window_multiplier_small hlog t).trans
    rw [Real.exp_log hu0]
    nlinarith [mul_le_mul_of_nonneg_right hlogu hu0.le]
  have hlarge := mrt_window_multiplier_sq (Real.log (1 + u)) t
  rw [Real.exp_log hu0] at hlarge
  apply le_min
  · have hh := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
    nlinarith
  · apply hlarge.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith

theorem mrt_log_window_energy_angular (S : Finset ℕ) (a : ℕ → ℂ)
    {v : ℝ} (hv : 0 ≤ v) :
    (∫ y : ℝ, ‖mrtLogWindow S a v y‖ ^ 2) =
      (2 * Real.pi)⁻¹ *
        ∫ t : ℝ, ‖mrtWindowMultiplier v t * mrtLogDirichlet S a t‖ ^ 2 := by
  rw [mrt_log_window_plancherel S a hv]
  simpa only [abs_of_pos (inv_pos.mpr (show (0 : ℝ) < 2 * Real.pi by positivity)),
    smul_eq_mul] using Measure.integral_comp_mul_left
      (fun t : ℝ => ‖mrtWindowMultiplier v t * mrtLogDirichlet S a t‖ ^ 2)
      (2 * Real.pi)

end TwoPointCorrelations

end OAI
end U26_28
