import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Conjectures.Erdos.EpsMrtShortExponential.P007
import Conjectures.Erdos.EpsMrtShortExponential.P019
import Conjectures.Erdos.EpsMrtShortExponential.P020

section U21_0
namespace OAI

namespace TwoPointCorrelations

open Finset Complex

lemma additiveCharacter_pow (α : ℝ) (n : ℕ) :
    additiveCharacter α n = additiveCharacter α 1 ^ n := by
  induction n with
  | zero => simp [additiveCharacter]
  | succ n ih => rw [additiveCharacter_nat_add, ih, pow_succ]

lemma minor_arc_unit_geometric {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ico a b, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
  by_cases hab : a ≤ b
  · have he := congrArg norm (geom_sum_Ico_mul z hab)
    rw [norm_mul] at he
    have hnorm : ‖z ^ b - z ^ a‖ ≤ 2 := by
      simpa only [norm_pow, hz, one_pow, one_add_one_eq_two] using norm_sub_le (z ^ b) (z ^ a)
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))).mpr (he.trans_le hnorm)
  · simp [Ico_eq_empty_of_le (le_of_not_ge hab)]
    positivity

noncomputable def minorArcGeometricBound (L α : ℝ) : ℝ :=
  if additiveCharacter α 1 = 1 then L
  else min L (2 / ‖additiveCharacter α 1 - 1‖)

lemma minor_arc_geometric_bound (α : ℝ) (a b : ℕ) :
    ‖∑ n ∈ Ico a b, additiveCharacter α n‖ ≤
      minorArcGeometricBound ((b - a : ℕ) : ℝ) α := by
  have htriv : ‖∑ n ∈ Ico a b, additiveCharacter α n‖ ≤ ((b - a : ℕ) : ℝ) := by
    apply (norm_sum_le _ _).trans
    simp only [norm_additiveCharacter, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    exact le_rfl
  unfold minorArcGeometricBound
  split_ifs with hz
  · exact htriv
  · apply le_min htriv
    have h := minor_arc_unit_geometric (norm_additiveCharacter α 1) hz a b
    have he : (∑ n ∈ Ico a b, additiveCharacter α n) =
        ∑ n ∈ Ico a b, additiveCharacter α 1 ^ n :=
      sum_congr rfl (fun n _ => additiveCharacter_pow α n)
    rw [← he] at h
    exact h

end TwoPointCorrelations

end OAI
end U21_0

section U21_1
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma minor_arc_short_sum_trivial (F : ℕ → ℂ) (hF : OneBounded F)
    (H k : ℕ) (α : ℝ) : ‖shortExponentialSum F H α k‖ ≤ H := by
  rw [shortExponentialSum_at_nat]
  calc
    _ ≤ ∑ n ∈ Icc (k + 1) (k + H), ‖F n * additiveCharacter α n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (k + 1) (k + H), (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul, norm_additiveCharacter, mul_one]
      exact hF n (by have hh := (mem_Icc.mp hn).1; omega)
    _ = H := by
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      congr 1
      omega

lemma minor_arc_short_integral_trivial (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) (α : ℝ) : shortExponentialIntegral F X H α ≤ (X : ℝ) * H := by
  rw [shortExponentialIntegral_eq_sum]
  calc
    _ ≤ ∑ _k ∈ range X, (H : ℝ) :=
      sum_le_sum (fun k _ => minor_arc_short_sum_trivial F hF H k α)
    _ = _ := by simp

end TwoPointCorrelations

end OAI
end U21_1

section U21_2
namespace OAI

namespace TwoPointCorrelations

open Complex Finset
open scoped Classical

lemma mrt_euler_block_bound {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1 / 2) :
    ‖∏ i ∈ S, (1 - z i)⁻¹‖ ≤
      Real.sqrt ‖∏ i ∈ S, (1 - z i)⁻¹‖ *
        Real.exp ((∑ i ∈ S, (‖z i‖ + ‖z i‖ ^ 2)) / 2) := by
  let L : ℂ := ∑ i ∈ S, Complex.log (1 - z i)⁻¹
  have he : Complex.exp L = ∏ i ∈ S, (1 - z i)⁻¹ := mrt_euler_block_exp S z hz
  have hnorm : ‖∏ i ∈ S, (1 - z i)⁻¹‖ = Real.exp L.re := by
    rw [← he, Complex.norm_exp]
  have hL : L.re ≤ ∑ i ∈ S, (‖z i‖ + ‖z i‖ ^ 2) :=
    (Complex.re_le_norm L).trans ((norm_sum_le _ _).trans
      (sum_le_sum fun i hi => mrt_local_euler_log_bound (hz i hi)))
  rw [hnorm, ← Real.exp_half, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem mrt_band_product_bound {ι κ : Type*} (R : Finset ι) (J : Finset κ)
    (P : κ → Finset ι) (z : ι → ℂ)
    (hR : ∀ i ∈ R, ‖z i‖ ≤ 1 / 2)
    (hP : ∀ j ∈ J, ∀ i ∈ P j, ‖z i‖ ≤ 1 / 2) :
    ‖(∏ i ∈ R, (1 - z i)⁻¹) *
        ∏ j ∈ J, ((∏ i ∈ P j, (1 - z i)⁻¹) - 1)‖ ≤
      Real.sqrt ‖(∏ i ∈ R, (1 - z i)⁻¹) * ∏ j ∈ J, ∏ i ∈ P j, (1 - z i)⁻¹‖ *
        Real.exp (((∑ i ∈ R, (‖z i‖ + ‖z i‖ ^ 2)) +
          ∑ j ∈ J, ∑ i ∈ P j, (‖z i‖ + ‖z i‖ ^ 2)) / 2) := by
  have hb := mrt_euler_block_bound R z hR
  have hp := prod_le_prod₀
    (fun j (_ : j ∈ J) => norm_nonneg ((∏ i ∈ P j, (1 - z i)⁻¹) - 1))
    (fun j hj => mrt_euler_block_difference_bound (P j) z (hP j hj))
  rw [norm_mul, norm_prod (f := fun j => (∏ i ∈ P j, (1 - z i)⁻¹) - 1)]
  calc
    _ ≤ (Real.sqrt ‖∏ i ∈ R, (1 - z i)⁻¹‖ *
          Real.exp ((∑ i ∈ R, (‖z i‖ + ‖z i‖ ^ 2)) / 2)) *
        ∏ j ∈ J, (Real.sqrt ‖∏ i ∈ P j, (1 - z i)⁻¹‖ *
          Real.exp ((∑ i ∈ P j, (‖z i‖ + ‖z i‖ ^ 2)) / 2)) := by
      exact mul_le_mul hb hp (prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ = _ := by
      rw [prod_mul_distrib, ← Real.sqrt_prod J (fun _ _ => norm_nonneg _),
        ← Real.exp_sum, ← norm_prod, norm_mul, Real.sqrt_mul (norm_nonneg _),
        ← sum_div]
      rw [show ((∑ i ∈ R, (‖z i‖ + ‖z i‖ ^ 2)) +
          ∑ j ∈ J, ∑ i ∈ P j, (‖z i‖ + ‖z i‖ ^ 2)) / 2 =
          (∑ i ∈ R, (‖z i‖ + ‖z i‖ ^ 2)) / 2 +
          (∑ j ∈ J, ∑ i ∈ P j, (‖z i‖ + ‖z i‖ ^ 2)) / 2 by ring,
        Real.exp_add]
      ring

theorem mrt_partitioned_euler_bound {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (J : Finset κ)
    (P : κ → Finset ι) (z : ι → ℂ)
    (hsub : ∀ j ∈ J, P j ⊆ S) (hdis : Set.PairwiseDisjoint (J : Set κ) P)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1 / 2) :
    ‖(∏ i ∈ S \ J.biUnion P, (1 - z i)⁻¹) *
        ∏ j ∈ J, ((∏ i ∈ P j, (1 - z i)⁻¹) - 1)‖ ≤
      Real.sqrt ‖∏ i ∈ S, (1 - z i)⁻¹‖ *
        Real.exp ((∑ i ∈ S, (‖z i‖ + ‖z i‖ ^ 2)) / 2) := by
  have hU : J.biUnion P ⊆ S := by
    intro i hi
    obtain ⟨j, hj, hip⟩ := mem_biUnion.mp hi
    exact hsub j hj hip
  have hp := mrt_band_product_bound (S \ J.biUnion P) J P z
    (fun i hi => hz i (mem_sdiff.mp hi).1) (fun j hj i hi => hz i (hsub j hj hi))
  rw [← prod_biUnion hdis, prod_sdiff hU, ← sum_biUnion hdis, sum_sdiff hU] at hp
  exact hp

end TwoPointCorrelations

end OAI
end U21_2

section U21_3
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped ComplexConjugate Classical

noncomputable def halaszCharacterL2 {k : ℕ} (m : Fin k → ℤ) :
    Lp ℂ 2 (halaszVinogradovHaar k) :=
  ContinuousMap.toLp 2 (halaszVinogradovHaar k) ℂ
    ⟨halaszVinogradovCharacter m,halasz_vinogradov_character_continuous m⟩

lemma halasz_character_l2_coe {k : ℕ} (m : Fin k → ℤ) :
    (halaszCharacterL2 m : (Fin k → AddCircle (1:ℝ)) → ℂ) =ᵐ[halaszVinogradovHaar k]
      halaszVinogradovCharacter m :=
  ContinuousMap.coeFn_toAEEqFun (halaszVinogradovHaar k)
    ⟨halaszVinogradovCharacter m,halasz_vinogradov_character_continuous m⟩

lemma halasz_character_l2_inner {k : ℕ} (m n : Fin k → ℤ) :
    inner ℂ (halaszCharacterL2 m) (halaszCharacterL2 n) = if m=n then 1 else 0 := by
  rw [L2.inner_def]
  have hh : (∫ α, inner ℂ (halaszCharacterL2 m α) (halaszCharacterL2 n α)
      ∂halaszVinogradovHaar k) =
      ∫ α, halaszVinogradovCharacter n α*conj (halaszVinogradovCharacter m α)
        ∂halaszVinogradovHaar k := by
    apply integral_congr_ae
    filter_upwards [halasz_character_l2_coe m,halasz_character_l2_coe n] with α hm hn
    rw [hm,hn]
    simp only [RCLike.inner_apply',mul_comm]
  rw [hh,halasz_vinogradov_character_inner]
  simp only [eq_comm]

theorem halasz_torus_bessel {k : ℕ} (S : Finset (Fin k → ℤ))
    (U : (Fin k → AddCircle (1:ℝ)) → ℂ) (hU : MemLp U 2 (halaszVinogradovHaar k)) :
    (∑ m∈S, ‖∫ α, conj (halaszVinogradovCharacter m α)*U α
      ∂halaszVinogradovHaar k‖^2) ≤
      ∫ α, ‖U α‖^2 ∂halaszVinogradovHaar k := by
  let u := hU.toLp U
  have heval (m : Fin k → ℤ) : inner ℂ (halaszCharacterL2 m) u =
      ∫ α, conj (halaszVinogradovCharacter m α)*U α ∂halaszVinogradovHaar k := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [halasz_character_l2_coe m,hU.coeFn_toLp] with α hm hu
    change (halaszCharacterL2 m α)=_ at hm
    change u α=U α at hu
    rw [hm,hu]
    simp only [RCLike.inner_apply']
  have hnorm : ‖u‖^2=∫ α, ‖U α‖^2 ∂halaszVinogradovHaar k := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner u u)]
    apply integral_congr_ae
    filter_upwards [hU.coeFn_toLp] with α hu
    change u α=U α at hu
    rw [hu]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (U α)).symm
  have hh := mrt_gram_analysis S halaszCharacterL2 u (B := 1) (by norm_num)
    (fun m hm => by
      simp only [halasz_character_l2_inner,apply_ite norm,norm_one,norm_zero]
      simp [hm])
  simpa only [heval,hnorm,one_mul] using hh

end TwoPointCorrelations

end OAI
end U21_3

section U21_4
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical ComplexConjugate

theorem mrt_sparse_polynomial_energy {ι : Type*} (K : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (S : Finset ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ t ∈ S, ∑ s ∈ S,
      ‖mrtExponentialPolynomial K (fun _ => 1) freq (t-s)‖ ≤ B) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial K a freq t‖^2) ≤
      B * ∑ n ∈ K, ‖a n‖^2 := by
  let A := fun t n => Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I)
  have hp (t s : ℝ) : (∑ n ∈ K, A t n * conj (A s n)) =
      mrtExponentialPolynomial K (fun _ => 1) freq (t-s) := by
    apply sum_congr rfl
    intro n _
    dsimp only [A, mrtExponentialPolynomial]
    rw [mrt_phase_pair, one_mul]
    rw [show freq n*t-freq n*s = freq n*(t-s) by ring]
  have he (t : ℝ) : (∑ n ∈ K, A t n*a n) =
      mrtExponentialPolynomial K a freq t := by
    apply sum_congr rfl
    intro n _
    exact mul_comm _ _
  have hr : ∀ t ∈ S, ∑ s ∈ S, ‖∑ n ∈ K, A t n*conj (A s n)‖ ≤ B := by
    simpa only [hp] using hrow
  simpa only [he] using mrt_finite_matrix_gram S K A a hB hr

theorem mrt_sparse_weighted_polynomial_energy {ι : Type*} (K : Finset ι)
    (w freq : ι → ℝ) (a : ι → ℂ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (S : Finset ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ t ∈ S, ∑ s ∈ S,
      ‖mrtExponentialPolynomial K (fun n => (w n:ℂ)) freq (t-s)‖ ≤ B) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial K (fun n => (w n:ℂ)*a n) freq t‖^2) ≤
      B * ∑ n ∈ K, w n*‖a n‖^2 := by
  let A := fun t n => (Real.sqrt (w n):ℂ)*Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I)
  let b := fun n => (Real.sqrt (w n):ℂ)*a n
  have hs (n : ι) (hn : n ∈ K) : (Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ) = w n := by
    exact_mod_cast Real.mul_self_sqrt (hw n hn)
  have hp (t s : ℝ) : (∑ n ∈ K, A t n * conj (A s n)) =
      mrtExponentialPolynomial K (fun n => (w n:ℂ)) freq (t-s) := by
    apply sum_congr rfl
    intro n hn
    dsimp only [A, mrtExponentialPolynomial]
    rw [map_mul, conj_ofReal]
    calc
      _ = ((Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ)) *
          (Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I) *
            conj (Complex.exp (((freq n*s:ℝ):ℂ)*Complex.I))) := by ring
      _ = _ := by
        rw [hs n hn, mrt_phase_pair]
        rw [show freq n*t-freq n*s = freq n*(t-s) by ring]
  have he (t : ℝ) : (∑ n ∈ K, A t n*b n) =
      mrtExponentialPolynomial K (fun n => (w n:ℂ)*a n) freq t := by
    apply sum_congr rfl
    intro n hn
    dsimp only [A, b, mrtExponentialPolynomial]
    calc
      _ = ((Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ))*a n*
          Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I) := by ring
      _ = _ := by rw [hs n hn]
  have hm : (∑ n ∈ K, ‖b n‖^2) = ∑ n ∈ K, w n*‖a n‖^2 := by
    apply sum_congr rfl
    intro n hn
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw n hn)]
  have hr : ∀ t ∈ S, ∑ s ∈ S, ‖∑ n ∈ K, A t n*conj (A s n)‖ ≤ B := by
    simpa only [hp] using hrow
  simpa only [he, hm] using mrt_finite_matrix_gram S K A b hB hr

end TwoPointCorrelations

end OAI
end U21_4

section U21_5
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped RealInnerProductSpace

lemma mrt_value_le_unit_integral (F F' B : ℝ → ℝ)
    (hF : Continuous F) (hF' : ∀ t, HasDerivAt F (F' t) t)
    (hB : Continuous B) (hB0 : ∀ t, 0 ≤ B t)
    (hd : ∀ t, |F' t| ≤ B t) (a : ℝ) :
    F a ≤ ∫ t in a..(a + 1), F t + B t := by
  have hiB : IntervalIntegrable B volume a (a + 1) := hB.intervalIntegrable a (a + 1)
  have hp (y : ℝ) (hy : y ∈ Icc a (a + 1)) :
      F a ≤ F y + ∫ t in a..(a + 1), B t := by
    have hdiff : ‖F y - F a‖ ≤ ∫ t in a..y, B t := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le hy.1 hF.continuousOn
        (fun t _ => (hF' t).differentiableAt.differentiableWithinAt)
      · exact Filter.Eventually.of_forall fun t _ => by
          rw [(hF' t).deriv, Real.norm_eq_abs]
          exact hd t
      · exact hB.intervalIntegrable a y
    have hm : (∫ t in a..y, B t) ≤ ∫ t in a..(a + 1), B t :=
      intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        (Filter.Eventually.of_forall hB0) hiB
    have he : F a - F y ≤ ‖F y - F a‖ := by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_abs_self _
    linarith
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
    (continuous_const.intervalIntegrable a (a + 1))
    ((hF.add continuous_const).intervalIntegrable a (a + 1)) hp
  change (∫ t in a..(a + 1), F a) ≤
    ∫ t in a..(a + 1), F t + (∫ u in a..(a + 1), B u) at hi
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hF.intervalIntegrable a (a + 1))
    (continuous_const.intervalIntegrable a (a + 1)), intervalIntegral.integral_const] at hi
  have hlen : a + 1 - a = 1 := by ring
  simp only [hlen, one_smul] at hi
  rw [intervalIntegral.integral_add (hF.intervalIntegrable a (a + 1)) hiB]
  exact hi

lemma mrt_unit_intervals_disjoint (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    Set.Pairwise (S : Set ℝ) (fun x y => Disjoint (Set.Ioc x (x + 1))
      (Set.Ioc y (y + 1))) := by
  intro x hx y hy hne
  have h := hsep x hx y hy hne
  by_cases hxy : x ≤ y
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    exact Ioc_disjoint_Ioc_of_le (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy))] at h
    exact (Ioc_disjoint_Ioc_of_le (by linarith : y + 1 ≤ x)).symm

lemma mrt_sum_unit_integrals_le (S : Finset ℝ) (G : ℝ → ℝ)
    (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (a b : ℝ) (hab : a ≤ b)
    (hS : ∀ x ∈ S, a ≤ x ∧ x + 1 ≤ b) :
    (∑ x ∈ S, ∫ t in x..(x + 1), G t) ≤ ∫ t in a..b, G t := by
  have hint (x : ℝ) : (∫ t in x..(x + 1), G t) = ∫ t in Ioc x (x + 1), G t :=
    intervalIntegral.integral_of_le (by linarith)
  simp_rw [hint]
  rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc)
    (mrt_unit_intervals_disjoint S hsep)
    (fun x _ => (hG.intervalIntegrable x (x + 1)).1),
    intervalIntegral.integral_of_le hab]
  apply setIntegral_mono_set (hG.intervalIntegrable a b).1
    (Filter.Eventually.of_forall hG0)
  exact Filter.Eventually.of_forall fun t ht => by
    obtain ⟨x, hx, ht⟩ := mem_iUnion₂.mp ht
    exact ⟨lt_of_le_of_lt (hS x hx).1 ht.1, ht.2.trans (hS x hx).2⟩

theorem mrt_separated_square_samples (S : Finset ℝ) (q q' : ℝ → ℂ)
    (hq : Continuous q) (hq' : Continuous q')
    (hd : ∀ t, HasDerivAt q (q' t) t)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (a b : ℝ) (hab : a ≤ b) (hS : ∀ x ∈ S, a ≤ x ∧ x + 1 ≤ b) :
    (∑ x ∈ S, ‖q x‖ ^ 2) ≤ ∫ t in a..b, 2 * ‖q t‖ ^ 2 + ‖q' t‖ ^ 2 := by
  let F := fun t => ‖q t‖ ^ 2
  let B := fun t => ‖q t‖ ^ 2 + ‖q' t‖ ^ 2
  have hB : Continuous B := (hq.norm.pow 2).add (hq'.norm.pow 2)
  have hder (t : ℝ) : |2 * inner ℝ (q t) (q' t)| ≤ B t := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hi := abs_real_inner_le_norm (q t) (q' t)
    dsimp only [B]
    nlinarith [sq_nonneg (‖q t‖ - ‖q' t‖)]
  calc
    _ ≤ ∑ x ∈ S, ∫ t in x..(x + 1), F t + B t := by
      apply sum_le_sum
      intro x _
      exact mrt_value_le_unit_integral F (fun t => 2 * inner ℝ (q t) (q' t)) B
        (hq.norm.pow 2) (fun t => (hd t).norm_sq) hB
        (fun t => by dsimp only [B]; positivity) hder x
    _ ≤ ∫ t in a..b, F t + B t :=
      mrt_sum_unit_integrals_le S (fun t => F t + B t) ((hq.norm.pow 2).add hB)
        (fun t => by dsimp only [F, B]; positivity)
        hsep a b hab hS
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [F, B]
      ring

lemma mrt_exponential_polynomial_deriv {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) :
    HasDerivAt (mrtExponentialPolynomial S a freq)
      (mrtExponentialPolynomial S (fun i => a i * ((freq i : ℂ) * Complex.I)) freq t) t := by
  unfold mrtExponentialPolynomial
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (freq i : ℂ)).mul_const
    Complex.I).cexp.const_mul (a i)
  convert h using 1
  · funext y
    simp only [Complex.ofReal_mul, Complex.ofRealCLM_apply]
  · simp only [Complex.ofReal_mul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    ring

end TwoPointCorrelations

end OAI
end U21_5

section U21_6
namespace OAI

namespace TwoPointCorrelations

open Complex MeasureTheory FourierTransform

set_option maxHeartbeats 1600000 in
lemma mrtWindowMultiplier_continuous (a : ℝ) : Continuous (mrtWindowMultiplier a) := by
  unfold mrtWindowMultiplier
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact mrt_one_add_imaginary_ne_zero

lemma mrt_window_multiplier_sq (a t : ℝ) :
    ‖mrtWindowMultiplier a t‖ ^ 2 ≤ (Real.exp a + 1) ^ 2 / (1 + t ^ 2) := by
  have hn : ‖Complex.exp (((1 : ℂ) + (t : ℂ) * I) * a) - 1‖ ≤ Real.exp a + 1 := by
    apply (norm_sub_le _ _).trans
    simp [Complex.norm_exp, mul_re]
  have hd : ‖(1 : ℂ) + (t : ℂ) * I‖ ^ 2 = 1 + t ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  unfold mrtWindowMultiplier
  rw [norm_div, div_pow, hd]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity)

lemma mrt_log_window_atom_fourier_norm (b : ℝ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ‖𝓕 (mrtLogWindowAtom b a) t‖ ^ 2 =
      Real.exp (-b) ^ 2 * ‖mrtWindowMultiplier a (2 * Real.pi * t)‖ ^ 2 := by
  rw [mrt_log_window_fourier b ha, norm_mul, mul_pow]
  congr 1
  rw [Complex.norm_exp]
  congr 2
  simp

lemma mrt_log_window_atom_fourier_memLp (b : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    MemLp (𝓕 (mrtLogWindowAtom b a)) 2 := by
  have hc : Continuous (𝓕 (mrtLogWindowAtom b a)) := by
    convert (Continuous.mul
      (show Continuous (fun t : ℝ =>
        Complex.exp (-((1 : ℂ) + (2 * Real.pi * t : ℝ) * I) * b)) by fun_prop)
      ((mrtWindowMultiplier_continuous a).comp (by fun_prop :
        Continuous (fun t : ℝ => 2 * Real.pi * t)))) using 1
    ext t
    exact mrt_log_window_fourier b ha t
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hm := (integrable_inv_one_add_mul_sq
    (show (2 : ℝ) * Real.pi ≠ 0 by positivity)).const_mul
      (Real.exp (-b) ^ 2 * (Real.exp a + 1) ^ 2)
  apply hm.mono' (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards with t
  simp only [Pi.pow_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mrt_log_window_atom_fourier_norm b ha]
  have hh := mul_le_mul_of_nonneg_left (mrt_window_multiplier_sq a (2 * Real.pi * t))
    (sq_nonneg (Real.exp (-b)))
  convert hh using 1
  ring

end TwoPointCorrelations

end OAI
end U21_6
