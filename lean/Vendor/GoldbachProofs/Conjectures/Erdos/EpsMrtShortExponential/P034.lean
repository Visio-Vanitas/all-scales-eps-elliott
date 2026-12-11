import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Fintype.Sets
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P012
import Conjectures.Erdos.EpsMrtShortExponential.P026
import Conjectures.Erdos.EpsMrtShortExponential.P030
import Conjectures.Erdos.EpsMrtShortExponential.P031
import Conjectures.Erdos.EpsMrtShortExponential.P032
import Conjectures.Erdos.EpsMrtShortExponential.P033

section U34_0
namespace OAI

namespace TwoPointCorrelations

open Finset Complex

lemma halasz_log_taylor_phase_factor (k : ℕ) (t : ℝ) {z : ℝ} (hz : z≠0) (a b : ℕ) :
    Complex.exp (Complex.I*((t*(Real.log z+halaszLogTaylor k z ((a*b:ℕ):ℝ)):ℝ):ℂ))=
      Complex.exp (Complex.I*((t*Real.log z:ℝ):ℂ))*
        halaszVinogradovCharacter (fun j : Fin k => ((a^(j.val+1):ℕ):ℤ))
          (halaszScaledFrequency (halaszLogCoefficient t z)
            (fun j => ((b^(j.val+1):ℕ):ℤ))) := by
  rw [halasz_log_taylor_character k t hz,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem halasz_log_bilinear_taylor (k M₁ M₂ : ℕ) (t : ℝ) {z : ℝ}
    (hz : 0<z) (hM : ((M₁*M₂:ℕ):ℝ)≤z/2) :
    ‖∑ b : Fin M₂,∑ a : Fin M₁,
      Complex.exp (Complex.I*((t*Real.log (z+(a.val+1)*(b.val+1)):ℝ):ℂ))‖≤
      ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖+
        ((M₁*M₂:ℕ):ℝ)*(2*|t| * (((M₁*M₂:ℕ):ℝ)/z)^(k+1)) := by
  let U := ∑ b : Fin M₂,∑ a : Fin M₁,
    Complex.exp (Complex.I*((t*Real.log (z+(a.val+1)*(b.val+1)):ℝ):ℂ))
  let V := ∑ b : Fin M₂,∑ a : Fin M₁,
    Complex.exp (Complex.I*((t*(Real.log z+
      halaszLogTaylor k z (((a.val+1)*(b.val+1):ℕ):ℝ)):ℝ):ℂ))
  have hdiff : ‖U-V‖≤((M₁*M₂:ℕ):ℝ)*(2*|t| * (((M₁*M₂:ℕ):ℝ)/z)^(k+1)) := by
    dsimp only [U,V]
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    calc
      _ ≤ ∑ _b : Fin M₂,∑ _a : Fin M₁,
          (2*|t| * (((M₁*M₂:ℕ):ℝ)/z)^(k+1)) := by
        apply sum_le_sum
        intro b _
        apply sum_le_sum
        intro a _
        have hab : ((a.val+1)*(b.val+1):ℕ)≤M₁*M₂ :=
          Nat.mul_le_mul (by omega) (by omega)
        have habR : (((a.val+1)*(b.val+1):ℕ):ℝ)≤((M₁*M₂:ℕ):ℝ) := by exact_mod_cast hab
        have hh := halasz_log_taylor_phase k t hz
          (Nat.cast_nonneg ((a.val+1)*(b.val+1))) (habR.trans hM)
        have hp := pow_le_pow_left₀ (by positivity :
            0≤(((a.val+1)*(b.val+1):ℕ):ℝ)/z)
          (div_le_div_of_nonneg_right habR hz.le) (k+1)
        have hb := mul_le_mul_of_nonneg_left hp (by positivity : 0≤2*|t|)
        simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hh.trans hb
      _ = _ := by simp; ring
  have hV : ‖V‖=‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
      (halaszScaledFrequency (halaszLogCoefficient t z)
        (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖ := by
    have he : V=Complex.exp (Complex.I*((t*Real.log z:ℝ):ℂ))*
        (∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
          (halaszScaledFrequency (halaszLogCoefficient t z)
            (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))) := by
      dsimp only [V]
      simp_rw [halasz_log_taylor_phase_factor k t hz.ne']
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [halaszVinogradovPolynomial,mul_sum]
    rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  have hn : ‖U‖≤‖V‖+‖U-V‖ := by
    calc
      _ = ‖V+(U-V)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  exact hn.trans (by rw [hV]; exact add_le_add le_rfl hdiff)

end TwoPointCorrelations

end OAI
end U34_0

section U34_1
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Finset Set
open scoped Classical

noncomputable def mrtShortKernel (T t : ℝ) : ℝ :=
  min 1 (T^2/(1+t^2))

lemma mrt_short_kernel_integrable (S : Finset ℕ) (a : ℕ → ℂ) (T : ℝ) :
    Integrable (fun t => mrtShortKernel T t * ‖mrtLogDirichlet S a t‖^2) := by
  let C := ∑ n ∈ S, ‖a n‖ * Real.exp (-Real.log (n:ℝ))
  have hm : Measurable (fun t => mrtShortKernel T t * ‖mrtLogDirichlet S a t‖^2) := by
    unfold mrtShortKernel mrtLogDirichlet
    fun_prop
  apply (integrable_inv_one_add_sq.const_mul (T^2*C^2)).mono' hm.aestronglyMeasurable
  filter_upwards with t
  have hn : 0 ≤ mrtShortKernel T t := le_min (by norm_num) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (sq_nonneg _))]
  calc
    _ ≤ (T^2/(1+t^2))*C^2 := mul_le_mul (min_le_right _ _)
      (pow_le_pow_left₀ (norm_nonneg _) (mrt_log_dirichlet_norm S a t) 2)
      (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma mrt_scaled_window_kernel {N h : ℝ} (hN : 0 < N) (hh : 0 < h) (t : ℝ) :
    (N/h)^2 * mrtWindowKernel (3*h/N) t ≤ 144 * mrtShortKernel (N/h) t := by
  have he : (N/h)^2 * (16*(3*h/N)^2) = 144 := by field_simp; ring
  have h₁ : (N/h)^2 * mrtWindowKernel (3*h/N) t ≤ 144 := by
    rw [← he]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
  have h₂ : (N/h)^2 * mrtWindowKernel (3*h/N) t ≤
      144 * ((N/h)^2/(1+t^2)) := by
    calc
      _ ≤ (N/h)^2 * (25/(1+t^2)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      _ ≤ _ := by
        have hp : 0 ≤ (N/h)^2/(1+t^2) := by positivity
        calc
          _ = 25*((N/h)^2/(1+t^2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num : (25:ℝ) ≤ 144) hp
  unfold mrtShortKernel
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 144), mul_one]
  exact le_min h₁ h₂

theorem mrt_normalized_short_energy (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {N h : ℝ} (hN : 0 < N) (hh : 0 < h) (hhN : h ≤ N) :
    (∫ x in N..2*N, ‖mrtIntervalSum S a x h‖^2) / (N*h^2) ≤
      (69984/(2*Real.pi)) *
        ∫ t : ℝ, mrtShortKernel (N/h) t * ‖mrtLogDirichlet S a t‖^2 := by
  have hbase := mrt_fixed_window_fourier_energy S hn a hN hh hhN
  have hk := integral_mono
    ((mrt_window_kernel_integrable S a (3*h/N)).const_mul ((N/h)^2))
    ((mrt_short_kernel_integrable S a (N/h)).const_mul 144) (fun t => by
      change (N/h)^2 * (mrtWindowKernel (3*h/N) t * ‖mrtLogDirichlet S a t‖^2) ≤
        144 * (mrtShortKernel (N/h) t * ‖mrtLogDirichlet S a t‖^2)
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (mrt_scaled_window_kernel hN hh t) (sq_nonneg _))
  rw [integral_const_mul, integral_const_mul] at hk
  calc
    _ ≤ ((486*N^3/(2*Real.pi)) *
        ∫ t : ℝ, mrtWindowKernel (3*h/N) t * ‖mrtLogDirichlet S a t‖^2) / (N*h^2) :=
      div_le_div_of_nonneg_right hbase (by positivity)
    _ = (486/(2*Real.pi)) * (((N/h)^2) *
        ∫ t : ℝ, mrtWindowKernel (3*h/N) t * ‖mrtLogDirichlet S a t‖^2) := by
      field_simp
    _ ≤ (486/(2*Real.pi)) * (144 *
        ∫ t : ℝ, mrtShortKernel (N/h) t * ‖mrtLogDirichlet S a t‖^2) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring

lemma mrt_log_dirichlet_polynomial (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) (t : ℝ) :
    mrtLogDirichlet S a t =
      mrtExponentialPolynomial S (fun n => a n/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t := by
  unfold mrtLogDirichlet mrtExponentialPolynomial
  apply sum_congr rfl
  intro n hnS
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn n hnS
  have he : -((1:ℂ)+(t:ℂ)*Complex.I)*(Real.log (n:ℝ):ℂ) =
      ((-Real.log (n:ℝ):ℝ):ℂ) + ((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hn0]
  push_cast
  ring

end TwoPointCorrelations

end OAI
end U34_1

section U34_2
namespace OAI

namespace J970

section

open Set
namespace ErdosAlgebraicCurve
open ErdosCriticalGeometry ErdosImplicitCurvature ErdosDivisibleInflection

theorem horizontalLine_ne_zero (z : ℂ) : affineLine 0 z ≠ 0 := by
  intro hz
  have h := congrArg (MvPolynomial.eval ![(0 : ℂ),z+1]) hz
  simp [affineLine] at h

theorem nonlinear_not_dvd_horizontal (Q : MV ℂ) (hdeg : 1 < Q.totalDegree) (z : ℂ) :
    ¬Q ∣ affineLine 0 z := by
  intro hdiv
  have hd := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdiv (horizontalLine_ne_zero z)
  exact (not_le_of_gt hdeg) (hd.trans (affineLine_degree_le 0 z))

def boundaryAbscissae (Q : MV ℝ) (y : ℝ) : Set ℝ := {x | peval Q x y = 0}

theorem boundary_abscissae_bound (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) (y : ℝ) :
    (boundaryAbscissae Q y).Finite ∧ (boundaryAbscissae Q y).ncard ≤ 2*Q.totalDegree := by
  have hd : 1 < (complexify Q).totalDegree := by rwa [complexify_totalDegree]
  obtain ⟨hfin,hcard⟩ := irreducible_abscissa_bound (complexify Q) (affineLine 0 (y : ℂ)) hQ hd
    (nonlinear_not_dvd_horizontal _ hd y)
  have hpre := finite_real_preimage (intersectionAbscissae (complexify Q) (affineLine 0 (y : ℂ))) hfin
  have hsub : boundaryAbscissae Q y ⊆
      Complex.ofReal ⁻¹' intersectionAbscissae (complexify Q) (affineLine 0 (y : ℂ)) := by
    intro x hx
    refine ⟨((x : ℂ),(y : ℂ)),⟨?_,?_⟩,rfl⟩
    · rw [complexify_eval,← peval_eq_eval_pair]
      change peval Q x y = 0 at hx
      rw [hx,Complex.ofReal_zero]
    · simp [affineLine]
  refine ⟨hpre.1.subset hsub,?_⟩
  calc
    _ ≤ (Complex.ofReal ⁻¹' intersectionAbscissae (complexify Q) (affineLine 0 (y : ℂ))).ncard :=
      ncard_le_ncard hsub hpre.1
    _ ≤ _ := hpre.2
    _ ≤ _ := hcard
    _ ≤ 2*(complexify Q).totalDegree*1 := Nat.mul_le_mul_left _ (affineLine_degree_le 0 y)
    _ = 2*Q.totalDegree := by rw [mul_one,complexify_totalDegree]

end ErdosAlgebraicCurve

end

end J970

end OAI
end U34_2

section U34_3
namespace OAI

namespace J970

section

open Set
namespace ErdosAlgebraicCurve
open ErdosCriticalGeometry ErdosImplicitCurvature ErdosDivisibleInflection

noncomputable def realExceptionalAbscissae (Q : MV ℝ) : Set ℝ :=
  Complex.ofReal ⁻¹' exceptionalAbscissae (complexify Q)

theorem mem_realExceptionalAbscissae (Q : MV ℝ) (x y : ℝ) (hzero : peval Q x y = 0)
    (hbad : peval (partialX Q) x y = 0 ∨ peval (partialY Q) x y = 0 ∨
      peval (inflectionPolynomial Q) x y = 0) : x ∈ realExceptionalAbscissae Q := by
  have hc : complexPoint (x,y) ∈ exceptionalPoints (complexify Q) := by
    rcases hbad with hx | hy | hi
    · apply Or.inl
      apply (real_critical_iff Q (x,y)).mpr
      change MvPolynomial.eval ![x,y] Q = 0 ∧
        (MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 0 Q) = 0 ∨
         MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 1 Q) = 0)
      simpa only [← peval_eq_eval_pair,partialX,partialY] using And.intro hzero (Or.inl hx)
    · apply Or.inl
      apply (real_critical_iff Q (x,y)).mpr
      change MvPolynomial.eval ![x,y] Q = 0 ∧
        (MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 0 Q) = 0 ∨
         MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 1 Q) = 0)
      simpa only [← peval_eq_eval_pair,partialX,partialY] using And.intro hzero (Or.inr hy)
    · apply Or.inr
      change MvPolynomial.eval ![(x : ℂ),(y : ℂ)] (complexify Q) = 0 ∧
        MvPolynomial.eval ![(x : ℂ),(y : ℂ)] (inflection (complexify Q)) = 0
      constructor
      · rw [complexify_eval,← peval_eq_eval_pair,hzero,Complex.ofReal_zero]
      · rw [← complexify_inflection,complexify_eval,← peval_eq_eval_pair,hi,Complex.ofReal_zero]
  exact ⟨complexPoint (x,y),hc,rfl⟩

theorem divisible_critical_marks (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) (hdiv : complexify Q ∣ inflection (complexify Q)) :
    ∃ B : Finset ℝ, B.card ≤ 4*Q.totalDegree^2 ∧ ∀ x ∉ B, ∀ y : ℝ, peval Q x y ≠ 0 := by
  classical
  obtain ⟨hf,hc⟩ := real_critical_abscissae_bound Q hQ hdeg
  refine ⟨hf.toFinset,?_,?_⟩
  · rwa [← ncard_eq_toFinset_card _ hf]
  · intro x hx y hzero
    apply hx
    apply hf.mem_toFinset.mpr
    refine ⟨(x,y),?_,rfl⟩
    have hgrad := divisible_inflection_gradient_zero Q hQ hdeg hdiv x y hzero
    change MvPolynomial.eval ![x,y] Q = 0 ∧
      (MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 0 Q) = 0 ∨
       MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 1 Q) = 0)
    simpa only [← peval_eq_eval_pair,partialX,partialY] using And.intro hzero (Or.inl hgrad.1)

theorem nondivisible_exceptional_marks (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) (hnd : ¬complexify Q ∣ inflection (complexify Q)) :
    ∃ B : Finset ℝ, B.card ≤ 10*Q.totalDegree^2 ∧
      ∀ x ∉ B, ∀ y : ℝ, peval Q x y = 0 →
        peval (partialX Q) x y ≠ 0 ∧ peval (partialY Q) x y ≠ 0 ∧
          peval (inflectionPolynomial Q) x y ≠ 0 := by
  classical
  have hd : 1 < (complexify Q).totalDegree := by rwa [complexify_totalDegree]
  obtain ⟨hc,hcard⟩ := exceptional_abscissae_bound (complexify Q) hQ hd hnd
  obtain ⟨hf,hpre⟩ := finite_real_preimage (exceptionalAbscissae (complexify Q)) hc
  change (realExceptionalAbscissae Q).Finite at hf
  refine ⟨hf.toFinset,?_,?_⟩
  · rw [← ncard_eq_toFinset_card _ hf]
    exact hpre.trans (by simpa only [complexify_totalDegree] using hcard)
  · intro x hx y hz
    have hn : x ∉ realExceptionalAbscissae Q := fun h => hx (hf.mem_toFinset.mpr h)
    refine ⟨?_,?_,?_⟩
    · exact fun h => hn (mem_realExceptionalAbscissae Q x y hz (Or.inl h))
    · exact fun h => hn (mem_realExceptionalAbscissae Q x y hz (Or.inr (Or.inl h)))
    · exact fun h => hn (mem_realExceptionalAbscissae Q x y hz (Or.inr (Or.inr h)))

theorem exists_bad_abscissae (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) :
    ∃ B : Finset ℝ, B.card ≤ 10*Q.totalDegree^2 ∧
      ∀ x ∉ B, ∀ y : ℝ, peval Q x y = 0 →
        peval (partialX Q) x y ≠ 0 ∧ peval (partialY Q) x y ≠ 0 ∧
          peval (inflectionPolynomial Q) x y ≠ 0 := by
  by_cases hdiv : complexify Q ∣ inflection (complexify Q)
  · obtain ⟨B,hB,hzero⟩ := divisible_critical_marks Q hQ hdeg hdiv
    exact ⟨B,hB.trans (Nat.mul_le_mul_right _ (by omega)),
      fun x hx y hy => (hzero x hx y hy).elim⟩
  · exact nondivisible_exceptional_marks Q hQ hdeg hdiv

end ErdosAlgebraicCurve

end

end J970

end OAI
end U34_3

section U34_4
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory
open scoped Classical

lemma integral_inverse_square (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) ((y ^ 2)⁻¹) y := by
    intro y hy
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    have hy0 : y ≠ 0 := (ha.trans_le hy'.1).ne'
    convert! (hasDerivAt_inv hy0).neg using 1
    simp
  have hc : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Icc a b) := by
    intro y hy
    have hy0 : y ≠ 0 := (ha.trans_le hy.1).ne'
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hy0)).continuousWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hc.intervalIntegrable_of_Icc hab)
  linarith

lemma cosine_log_tail (T a b : ℝ) (hT : 0 < T) (ha : 0 < a) (hab : a ≤ b)
    (hTa : 1 ≤ T * a) :
    |∫ y in a..b, Real.cos (T * y) / y| ≤ 3 := by
  have hb : 0 < b := ha.trans_le hab
  have hpos (y : ℝ) (hy : y ∈ Set.Icc a b) : 0 < y := ha.trans_le hy.1
  have hu (y : ℝ) : HasDerivAt (fun y => Real.sin (T * y) / T) (Real.cos (T * y)) y := by
    have hh := ((Real.hasDerivAt_sin (T * y)).comp y ((hasDerivAt_id y).const_mul T)).div_const T
    convert hh using 1
    · simp only [Function.comp_def, mul_comm T]
    · field_simp
  have hv (y : ℝ) (hy : y ∈ Set.uIcc a b) :
      HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := by
    apply hasDerivAt_inv
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    exact (ha.trans_le hy'.1).ne'
  have hcos : IntervalIntegrable (fun y => Real.cos (T * y) / y) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (by fun_prop (disch := exact (hpos y hy).ne') :
      ContinuousAt (fun y => Real.cos (T * y) / y) y).continuousWithinAt
  have htail : IntervalIntegrable (fun y => Real.sin (T * y) / (T * y ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    have hy0 := (hpos y hy).ne'
    exact (by fun_prop (disch := positivity) :
      ContinuousAt (fun y => Real.sin (T * y) / (T * y ^ 2)) y).continuousWithinAt
  have hvin : IntervalIntegrable (fun y : ℝ => -(y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).neg).continuousWithinAt
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun y (_ : y ∈ Set.uIcc a b) => hu y) hv
    ((by fun_prop : Continuous (fun y => Real.cos (T * y))).intervalIntegrable a b) hvin
  have heq : (∫ y in a..b, Real.cos (T * y) / y) -
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) =
      Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a) := by
    rw [← intervalIntegral.integral_sub hcos htail]
    convert hparts using 1
    · apply intervalIntegral.integral_congr
      intro y _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · field_simp
  have hendpoint (y : ℝ) (hy : a ≤ y) : |Real.sin (T * y) / (T * y)| ≤ 1 := by
    have hy0 : 0 < y := ha.trans_le hy
    rw [abs_div, abs_of_pos (mul_pos hT hy0)]
    apply (div_le_one (mul_pos hT hy0)).mpr
    exact (Real.abs_sin_le_one _).trans (hTa.trans (mul_le_mul_of_nonneg_left hy hT.le))
  have hg : IntervalIntegrable (fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).const_mul _).continuousWithinAt
  have hi : |∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)| ≤ 1 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun y : ℝ => Real.sin (T * y) / (T * y ^ 2))
      (g := fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) hab
      (Filter.Eventually.of_forall (fun y hy => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hT (sq_pos_of_pos (hpos y ⟨hy.1.le, hy.2⟩)))]
        calc
          _ ≤ 1 / (T * y ^ 2) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
            (mul_nonneg hT.le (sq_nonneg y))
          _ = _ := by simp [div_eq_mul_inv, mul_inv_rev, mul_comm])) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inverse_square a b ha hab] at hh
    have hsmall : T⁻¹ * a⁻¹ ≤ 1 := by
      rw [← mul_inv_rev]
      exact (inv_le_one₀ (mul_pos ha hT)).mpr (by nlinarith)
    have hnonneg : 0 ≤ T⁻¹ * b⁻¹ := by positivity
    nlinarith
  have htriangle := abs_sub (Real.sin (T * b) / (T * b)) (Real.sin (T * a) / (T * a))
  have htriangle' := abs_add_le
    (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a))
    (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2))
  have hformula : (∫ y in a..b, Real.cos (T * y) / y) =
      (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a)) +
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) := by linarith
  rw [hformula]
  linarith [hendpoint a le_rfl, hendpoint b hab]

lemma logarithmic_oscillation_nonneg (t a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ ∫ y in a..b, (1 - Real.cos (t * y)) / y := by
  apply intervalIntegral.integral_nonneg hab
  intro y hy
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (ha.trans_le hy.1).le

lemma logarithmic_oscillation_lower_pos (T L : ℝ) (hT : 0 < T) (hT2 : T ≤ 2)
    (hL : 1 ≤ L) :
    Real.log (1 + L * T) - 5 ≤ ∫ y in (1 : ℝ)..L, (1 - Real.cos (T * y)) / y := by
  let A := max 1 T⁻¹
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hTA : 1 ≤ T * A := by
    calc
      1 = T * T⁻¹ := (mul_inv_cancel₀ hT.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le
  have hAT : A * T ≤ 2 := by
    by_cases hh : 1 ≤ T⁻¹
    · simp only [A, max_eq_right hh]
      rw [inv_mul_cancel₀ hT.ne']
      norm_num
    · simpa only [A, max_eq_left (le_of_not_ge hh), one_mul] using hT2
  by_cases hLA : L < A
  · have hsmall : L * T < 1 := by
      rcases lt_max_iff.mp hLA with hh | hh
      · exact False.elim (not_lt_of_ge hL hh)
      · have hm := mul_lt_mul_of_pos_right hh hT
        simpa only [inv_mul_cancel₀ hT.ne'] using hm
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + L * T)
    have hnonneg := logarithmic_oscillation_nonneg T 1 L (by norm_num) hL
    linarith
  have hAL : A ≤ L := le_of_not_gt hLA
  have hcont (a b : ℝ) (ha : 0 < a) :
      ContinuousOn (fun y => (1 - Real.cos (T * y)) / y) (Set.Icc a b) := by
    intro y hy
    have hy0 := (ha.trans_le hy.1).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y => (1 - Real.cos (T * y)) / y) y).continuousWithinAt
  have hhead : IntervalIntegrable (fun y => (1 - Real.cos (T * y)) / y) volume 1 A :=
    (hcont 1 A (by norm_num)).intervalIntegrable_of_Icc hA1
  have htail : IntervalIntegrable (fun y => (1 - Real.cos (T * y)) / y) volume A L :=
    (hcont A L hA).intervalIntegrable_of_Icc hAL
  have hrestrict : (∫ y in A..L, (1 - Real.cos (T * y)) / y) ≤
      ∫ y in (1 : ℝ)..L, (1 - Real.cos (T * y)) / y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hhead htail]
    have hh := logarithmic_oscillation_nonneg T 1 A (by norm_num) hA1
    linarith
  have hi : (∫ y in A..L, (1 - Real.cos (T * y)) / y) =
      Real.log (L / A) - ∫ y in A..L, Real.cos (T * y) / y := by
    have hi₁ : IntervalIntegrable (fun y : ℝ => 1 / y) volume A L := by
      apply ContinuousOn.intervalIntegrable_of_Icc (h := hAL)
      intro y hy
      exact (continuousAt_const.div continuousAt_id (hA.trans_le hy.1).ne').continuousWithinAt
    have hi₂ : IntervalIntegrable (fun y : ℝ => Real.cos (T * y) / y) volume A L := by
      apply ContinuousOn.intervalIntegrable_of_Icc (h := hAL)
      intro y hy
      have hy0 := (hA.trans_le hy.1).ne'
      exact (by fun_prop (disch := assumption) :
        ContinuousAt (fun y => Real.cos (T * y) / y) y).continuousWithinAt
    rw [← integral_one_div_of_pos hA hLp, ← intervalIntegral.integral_sub hi₁ hi₂]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have hcos := (abs_le.mp (cosine_log_tail T A L hT hA hAL hTA)).2
  have hratio : 1 ≤ L / A := (le_div_iff₀ hA).mpr (by simpa using hAL)
  have hsize : 1 + L * T ≤ 3 * (L / A) := by
    have hh := mul_le_mul_of_nonneg_right hAT (div_nonneg hLp.le hA.le)
    have he : (A * T) * (L / A) = L * T := by field_simp
    rw [he] at hh
    linarith
  have hlog : Real.log (1 + L * T) ≤ Real.log (L / A) + 2 := by
    have hh := Real.log_le_log (by positivity : 0 < 1 + L * T) hsize
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (div_pos hLp hA).ne'] at hh
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  rw [hi] at hrestrict
  linarith

theorem logarithmic_oscillation_lower (t L : ℝ) (ht : |t| ≤ 2) (hL : 1 ≤ L) :
    Real.log (1 + L * |t|) - 5 ≤ ∫ y in (1 : ℝ)..L, (1 - Real.cos (t * y)) / y := by
  by_cases ht0 : t = 0
  · subst t
    simp
  have hh := logarithmic_oscillation_lower_pos |t| L (abs_pos.mpr ht0) ht hL
  have hcos (y : ℝ) : Real.cos (|t| * y) = Real.cos (t * y) := by
    rcases le_or_gt 0 t with ht' | ht'
    · rw [abs_of_nonneg ht']
    · rw [abs_of_neg ht', neg_mul, Real.cos_neg]
  simpa only [hcos] using hh

end TwoPointCorrelations

end OAI
end U34_4

section U34_5
namespace OAI

namespace TwoPointCorrelations

open Filter MeasureTheory Asymptotics
open scoped BigOperators Classical Topology

noncomputable def modFiveAbelInput (χ : DirichletCharacter ℂ 5) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (modFiveSummatory χ)

lemma modFiveAbelInput_measurable (χ : DirichletCharacter ℂ 5) :
    Measurable (modFiveAbelInput χ) :=
  (modFiveSummatory_measurable χ).indicator measurableSet_Ioi

lemma modFiveAbelInput_norm (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (t : ℝ) :
    ‖modFiveAbelInput χ t‖ ≤ 4 := by
  by_cases ht : 1 < t
  · simpa only [modFiveAbelInput, Set.mem_Ioi, Set.indicator_apply, ite_eq_left ht] using
      modFiveSummatory_norm χ hχ t
  · simp only [modFiveAbelInput, Set.mem_Ioi, Set.indicator_apply, ite_eq_right ht, norm_zero]
    norm_num

lemma modFiveAbelInput_locallyIntegrable (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    LocallyIntegrableOn (modFiveAbelInput χ) (Set.Ioi (0 : ℝ)) := by
  refine (locallyIntegrableOn_const (s := Set.Ioi (0 : ℝ)) (4 : ℝ)).mono
    (modFiveAbelInput_measurable χ).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using modFiveAbelInput_norm χ hχ t

lemma modFiveAbelInput_bigO_atTop (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    modFiveAbelInput χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound 4 (Eventually.of_forall fun t => ?_)
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using modFiveAbelInput_norm χ hχ t

lemma modFiveAbelInput_bigO_zero (χ : DirichletCharacter ℂ 5) (b : ℝ) :
    modFiveAbelInput χ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  have hnot : t ∉ Set.Ioi (1 : ℝ) := by change ¬1 < t; linarith
  simp only [modFiveAbelInput, Set.indicator_of_notMem hnot, norm_zero, zero_mul, le_refl]

lemma modFiveAbelIntegral_eq_mellin (χ : DirichletCharacter ℂ 5) (s : ℂ) :
    modFiveAbelIntegral χ s = s * mellin (modFiveAbelInput χ) (-s) := by
  unfold modFiveAbelIntegral mellin
  congr 1
  have heq : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • modFiveAbelInput χ t) =
      (Set.Ioi (1 : ℝ)).indicator (modFiveAbelKernel χ s) := by
    funext t
    by_cases ht : 1 < t
    · simp only [modFiveAbelInput, Set.indicator_apply, Set.mem_Ioi, ite_eq_left ht,
        smul_eq_mul, modFiveAbelKernel]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · have hn : t ∉ Set.Ioi (1 : ℝ) := ht
      simp only [modFiveAbelInput, Set.indicator_of_notMem hn, smul_zero]
  rw [heq, setIntegral_indicator measurableSet_Ioi]
  rw [Set.inter_eq_right.mpr (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) from
    fun t ht => lt_trans (show (0 : ℝ) < 1 from zero_lt_one) ht)]

theorem modFiveAbelIntegral_differentiableAt (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (modFiveAbelIntegral χ) s := by
  have hm : DifferentiableAt ℂ (mellin (modFiveAbelInput χ)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      (modFiveAbelInput_locallyIntegrable χ hχ) (modFiveAbelInput_bigO_atTop χ hχ)
      (b := -s.re - 1)
    · simpa only [Complex.neg_re] using neg_neg_of_pos hs
    · exact modFiveAbelInput_bigO_zero χ _
    · simp only [Complex.neg_re]
      linarith
  have heq : modFiveAbelIntegral χ = fun z => z * mellin (modFiveAbelInput χ) (-z) :=
    funext (modFiveAbelIntegral_eq_mellin χ)
  rw [heq]
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

theorem modFiveAbelIntegral_eq_LFunction_of_pos (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    modFiveAbelIntegral χ s = DirichletCharacter.LFunction χ s := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
  have hG : AnalyticOnNhd ℂ (modFiveAbelIntegral χ) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (modFiveAbelIntegral_differentiableAt χ hχ hz).differentiableWithinAt
  have heq : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] modFiveAbelIntegral χ := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact (modFiveAbelIntegral_eq_LFunction χ hχ hz).symm
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) heq hs).symm

theorem modFive_LFunction_norm_le (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 4 * ‖s‖ / s.re := by
  rw [← modFiveAbelIntegral_eq_LFunction_of_pos χ hχ hs]
  exact modFiveAbelIntegral_norm χ hχ hs

theorem modFive_LFunction_norm_halfPlane (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 8 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  apply (modFive_LFunction_norm_le χ hχ hs0).trans
  apply (div_le_iff₀ hs0).mpr
  nlinarith [norm_nonneg s]

end TwoPointCorrelations

end OAI
end U34_5

section U34_6
namespace OAI

namespace TwoPointCorrelations

open Complex MeasureTheory Erdos970
open scoped BigOperators

lemma modFivePerron_term_kernel (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x : ℝ} (hx : 0 < x) (s : ℂ) :
    LSeries.term a s n * modFivePerronKernel x s =
      a n * modFivePerronKernel (x / (n : ℝ)) s := by
  rw [LSeries.term_of_ne_zero hn]
  unfold modFivePerronKernel
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
  push_cast
  ring

lemma modFivePerron_term_integrable (a : ℕ → ℂ) (n : ℕ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [modFivePerron_term_kernel a hn hx]
    exact (modFivePerronKernel_integrable (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      hσ).const_mul (a n)

lemma modFivePerron_term_norm (a : ℕ → ℂ) (n : ℕ) (x σ t : ℝ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖LSeries.term a (σ : ℂ) n‖ *
        ‖modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [norm_mul]
  exact congrArg (· * _) (by simp [LSeries.norm_term_eq])

theorem modFivePerron_series_interchange (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    VerticalIntegral' (fun s => LSeries a s * modFivePerronKernel x s) σ =
      ∑' n : ℕ, VerticalIntegral'
        (fun s => LSeries.term a s n * modFivePerronKernel x s) σ := by
  have hi := modFivePerronKernel_integrable hx hσ
  have hterms := fun n => modFivePerron_term_integrable a n hx hσ
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
        modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simp_rw [modFivePerron_term_norm, integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm hterms hnorm
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul]
  rw [tsum_mul_left, tsum_mul_left, he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => tsum_mul_right.symm

lemma modFivePerron_term_value (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (hxn : x ≠ (n : ℝ)) :
    VerticalIntegral' (fun s => LSeries.term a s n * modFivePerronKernel x s) σ =
      if (n : ℝ) < x then a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) else 0 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hk : (fun s => LSeries.term a s n * modFivePerronKernel x s) =
      fun s => a n * modFivePerronKernel (x / (n : ℝ)) s := by
    funext s
    exact modFivePerron_term_kernel a hn hx s
  rw [hk]
  have hconst : VerticalIntegral' (fun s => a n * modFivePerronKernel (x / (n : ℝ)) s) σ =
      a n * VerticalIntegral' (modFivePerronKernel (x / (n : ℝ))) σ := by
    simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul, integral_const_mul]
    ring
  rw [hconst]
  by_cases hnlt : (n : ℝ) < x
  · rw [ite_eq_left hnlt]
    have hp := modFivePerron_gt_one ((one_lt_div hn').mpr hnlt) hσ
    change VerticalIntegral' (modFivePerronKernel (x / (n : ℝ))) σ = _ at hp
    rw [hp]
    congr 1
    push_cast
    field_simp
  · rw [ite_eq_right hnlt]
    have hlt : x < (n : ℝ) := lt_of_le_of_ne (le_of_not_gt hnlt) hxn
    have hp := modFivePerron_lt_one (div_pos hx hn') ((div_lt_one hn').mpr hlt) hσ
    change VerticalIntegral' (modFivePerronKernel (x / (n : ℝ))) σ = 0 at hp
    rw [hp, mul_zero]

end TwoPointCorrelations

end OAI
end U34_6

section U34_7
namespace OAI

namespace TwoPointCorrelations

open Complex Set MeasureTheory
open scoped Classical

noncomputable def mrtRieszSquare (x : ℝ) : ℂ :=
  (((max (1 - x) 0) ^ 2 : ℝ) : ℂ)

noncomputable def mrtRieszKernel (x : ℝ) (s : ℂ) : ℂ :=
  2 * (x : ℂ) ^ s / (s * (s + 1) * (s + 2))

lemma mrt_riesz_square_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin mrtRieszSquare s (2 / (s * (s + 1) * (s + 2))) := by
  have h0 := hasMellin_one_Ioc hs
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simpa using (show 0 < s.re + 1 by linarith))
  have h2 := hasMellin_cpow_Ioc (2 : ℂ) (s := s) (by simpa using (show 0 < s.re + 2 by linarith))
  have h11 := hasMellin_add h1.1 h1.1
  have hd := hasMellin_sub h0.1 h11.1
  have hf := hasMellin_add hd.1 h2.1
  have he : ∀ t ∈ Ioi (0 : ℝ), mrtRieszSquare t =
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
        ((Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t +
         (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t) +
        (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (2 : ℂ)) t := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
      simp only [mrtRieszSquare, max_eq_left (sub_nonneg.mpr ht1), indicator_of_mem hm,
        Complex.cpow_one, Complex.cpow_ofNat, Complex.ofReal_pow, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [mrtRieszSquare, indicator_of_notMem hm, max_eq_right (by linarith : 1 - t ≤ 0)]
  have hc : MellinConvergent mrtRieszSquare s :=
    hf.1.congr_fun (fun t ht => by rw [he t ht]) measurableSet_Ioi
  refine ⟨hc, ?_⟩
  calc
    mellin mrtRieszSquare s = mellin (fun t =>
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
        ((Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t +
         (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t) +
        (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (2 : ℂ)) t) s := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [he t ht]
    _ = 1 / s - (1 / (s + 1) + 1 / (s + 1)) + 1 / (s + 2) := by
      rw [hf.2, hd.2, h11.2, h0.2, h1.2, h2.2]
    _ = _ := by
      have hs0 : s ≠ 0 := by intro h; simp [h] at hs
      have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hs2 : s + 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      field_simp
      ring

lemma mrt_riesz_square_continuous : Continuous mrtRieszSquare := by
  unfold mrtRieszSquare
  fun_prop

lemma mrt_riesz_kernel_factor (x : ℝ) (s : ℂ) :
    mrtRieszKernel x s = modFivePerronKernel x s * (2 / (s + 2)) := by
  unfold mrtRieszKernel modFivePerronKernel
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma mrt_riesz_kernel_vertical {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * x ^ σ / (1 + t ^ 2) := by
  have hl : (2 : ℝ) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 2‖ := by
    have hh := Complex.re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I + 2)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, zero_mul, mul_zero, sub_self, add_zero] at hh
    norm_num at hh
    linarith
  have hf : ‖(2 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I + 2)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat]
    exact (div_le_one (by linarith)).mpr hl
  rw [mrt_riesz_kernel_factor, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hf).trans
    (modFive_perron_kernel_vertical hx hσ t)

set_option maxHeartbeats 1600000 in
lemma mrt_riesz_kernel_integrable {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have h2 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I + 2 ≠ 0 := by
    intro t he
    have hh := congrArg Complex.re he
    norm_num at hh
    linarith
  have hc : Continuous (fun t : ℝ => mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    simp only [mrt_riesz_kernel_factor]
    have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hmod : Continuous (fun t : ℝ => modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      unfold modFivePerronKernel
      refine (hline.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).div
        (hline.mul (hline.add continuous_const)) (fun t => mul_ne_zero ?_ ?_)
      · intro he
        have hh := congrArg Complex.re he
        norm_num at hh
        linarith
      · intro he
        have hh := congrArg Complex.re he
        norm_num at hh
        linarith
    exact hmod.mul ((continuous_const (y := (2 : ℂ))).div (hline.add continuous_const) h2)
  have hm : Integrable (fun t : ℝ => 4 * x ^ σ / (1 + t ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      (integrable_inv_one_add_sq.const_mul (4 * x ^ σ))
  exact hm.mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (mrt_riesz_kernel_vertical hx hσ))

lemma mrt_riesz_square_verticalIntegrable {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Complex.VerticalIntegrable (mellin mrtRieszSquare) σ := by
  apply (mrt_riesz_kernel_integrable (by norm_num : (0 : ℝ) < 1) hσ).congr
  filter_upwards [] with t
  have hs : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simpa using (show 0 < σ by linarith)
  rw [(mrt_riesz_square_hasMellin hs).2]
  simp [mrtRieszKernel]

theorem mrt_riesz_inversion {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.VerticalIntegral' (mrtRieszKernel x) σ = mrtRieszSquare (1 / x) := by
  have hsp : 0 < σ := by linarith
  have hi := mellinInv_mellin_eq σ mrtRieszSquare (one_div_pos.mpr hx)
    (mrt_riesz_square_hasMellin (by simpa using hsp)).1
    (mrt_riesz_square_verticalIntegrable hσ) (mrt_riesz_square_continuous.continuousAt)
  have hpoint : ∀ t : ℝ,
      ((1 / x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin mrtRieszSquare ((σ : ℂ) + (t : ℂ) * Complex.I) =
          mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [show (1 / x : ℝ) = x⁻¹ by ring, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hx.le, Complex.cpow_neg, inv_inv,
      (mrt_riesz_square_hasMellin (by simpa using hsp)).2]
    unfold mrtRieszKernel
    ring
  have hconst : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [← hi]
  simp only [Erdos970.VerticalIntegral', Erdos970.VerticalIntegral, mellinInv,
    smul_eq_mul, ← mul_assoc, hconst]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => (hpoint t).symm

end TwoPointCorrelations

end OAI
end U34_7

section U34_8
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

lemma halasz_torus_cauchy {d : ℕ}
    (F G : (Fin d → AddCircle (1:ℝ)) → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ x, 0≤F x) (hG0 : ∀ x, 0≤G x) :
    (∫ x, F x*G x ∂halaszVinogradovHaar d)^2 ≤
      (∫ x, (F x)^2 ∂halaszVinogradovHaar d) *
        (∫ x, (G x)^2 ∂halaszVinogradovHaar d) := by
  have h := halasz_holder_integer_power (by omega : 2≤2)
    (fun x => (F x)^2) (fun x => (G x)^2)
    (hF.pow 2) (hG.pow 2) (fun x => sq_nonneg _) (fun x => sq_nonneg _)
  have hs (x : ℝ) (hx : 0≤x) : (x^2)^(1/(2:ℝ))=x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    norm_num
  norm_num only [Nat.cast_ofNat,show (1:ℝ)-1/2=1/2 by norm_num,
    hs _ (hF0 _),hs _ (hG0 _),Nat.reduceSub,pow_one] at h
  exact h

lemma halasz_collision_interpoland {s k : ℕ} (hk : 2≤k)
    {f g : ℝ} (hf : 0≤f) (hg : 0≤g) :
    (f^(2*(s+k)))^(1-1/(k:ℝ)) *
        (f^(2*s)*g^k)^(1/(k:ℝ)) = f^(2*(s+k)-2)*g := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (by omega : k≠0)
  have he : ((2*(s+k):ℕ):ℝ)*(1-1/(k:ℝ)) + ((2*s:ℕ):ℝ)*(1/(k:ℝ)) =
      ((2*(s+k)-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2≤2*(s+k))]
    push_cast
    field_simp
    ring
  rw [Real.mul_rpow (pow_nonneg hf _) (pow_nonneg hg _)]
  simp only [← Real.rpow_natCast,← Real.rpow_mul hf,← Real.rpow_mul hg]
  rw [← mul_assoc,← Real.rpow_add' hf]
  · rw [he,mul_one_div_cancel hk0,Real.rpow_one,Real.rpow_natCast]
  · rw [he]
    exact_mod_cast (by omega : 2*(s+k)-2≠0)

noncomputable def halaszCollisionMoment (s k N : ℕ) : ℝ :=
  ∫ α, ‖halaszVinogradovPolynomial k N α‖^(2*(s+k)-2) *
    ‖halaszScaledPolynomial k N 2 α‖ ∂halaszVinogradovHaar k

theorem halasz_collision_moment_bound {s k : ℕ} (hs : 0<s) (hk : 2≤k) (N : ℕ) :
    (halaszCollisionMoment s k N)^(2*k) ≤
      (halaszVinogradovCount (s+k) k N:ℝ)^(2*k-1) *
        (halaszVinogradovCount s k N:ℝ) := by
  let F := fun α => ‖halaszVinogradovPolynomial k N α‖
  let G := fun α => ‖halaszScaledPolynomial k N 2 α‖
  have hF : Continuous F := (halasz_finite_phase_continuous _ _).norm
  have hG : Continuous G := (halasz_scaled_polynomial_continuous k N 2).norm
  have hF0 : ∀ α, 0≤F α := fun _ => norm_nonneg _
  have hG0 : ∀ α, 0≤G α := fun _ => norm_nonneg _
  let B := fun α => (F α)^(2*s)*(G α)^k
  have hB : Continuous B := (hF.pow _).mul (hG.pow _)
  have hB0 : ∀ α, 0≤B α := fun α => mul_nonneg (pow_nonneg (hF0 α) _)
    (pow_nonneg (hG0 α) _)
  have hI := halasz_holder_integer_power hk (fun α => (F α)^(2*(s+k))) B
    (hF.pow _) hB (fun α => pow_nonneg (hF0 α) _) hB0
  have heq (α : Fin k → AddCircle (1:ℝ)) :
      ((F α)^(2*(s+k)))^(1-1/(k:ℝ))*(B α)^(1/(k:ℝ)) =
        (F α)^(2*(s+k)-2)*G α :=
    halasz_collision_interpoland hk (hF0 α) (hG0 α)
  simp_rw [heq] at hI
  change (halaszCollisionMoment s k N)^k ≤ _ at hI
  rw [halasz_vinogradov_real_moment] at hI
  have hC := halasz_torus_cauchy (fun α => (F α)^s*(G α)^k)
    (fun α => (F α)^s) ((hF.pow _).mul (hG.pow _)) (hF.pow _)
    (fun α => mul_nonneg (pow_nonneg (hF0 α) _) (pow_nonneg (hG0 α) _))
    (fun α => pow_nonneg (hF0 α) _)
  have hprod (α : Fin k → AddCircle (1:ℝ)) :
      ((F α)^s*(G α)^k)*(F α)^s=B α := by dsimp [B]; ring
  simp_rw [hprod,mul_pow,← pow_mul,Nat.mul_comm s 2,Nat.mul_comm k 2] at hC
  rw [halasz_vinogradov_real_moment] at hC
  have hM := halasz_scaled_mixed_moment hs (by omega : 0<k) k N 2 (by norm_num)
  have hC' : (∫ α, B α ∂halaszVinogradovHaar k)^2 ≤
      (halaszVinogradovCount (s+k) k N:ℝ)*(halaszVinogradovCount s k N:ℝ) :=
    hC.trans (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _))
  have hpow := pow_le_pow_left₀ (pow_nonneg
    (integral_nonneg (fun α => mul_nonneg (pow_nonneg (hF0 α) _) (hG0 α))) _) hI 2
  rw [mul_pow] at hpow
  have h := hpow.trans (mul_le_mul_of_nonneg_left hC'
    (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _))
  rw [← pow_mul,← pow_mul,← mul_assoc,← pow_succ,
    show k*2=2*k by omega,show (k-1)*2+1=2*k-1 by omega] at h
  exact h

end TwoPointCorrelations

end OAI
end U34_8

section U34_9
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

def halaszResidueQuotient {M : ℕ} (p : ℕ) (x : Fin M) : Fin (M/p+1) :=
  ⟨x.val/p,lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_of_lt x.isLt)) (Nat.lt_succ_self _)⟩

def halaszResidueIndex {M p : ℕ} (hp : 0<p) (x : Fin M) : Fin p :=
  ⟨x.val % p,Nat.mod_lt _ hp⟩

lemma halasz_residue_quotient_recover {M p : ℕ} (hp : 0<p) (b : Fin p)
    (x : Fin M) (hx : halaszResidueIndex hp x=b) :
    p*((halaszResidueQuotient p x).val+1)-(p-1-b.val)=x.val+1 := by
  have hm : x.val % p=b.val := congrArg Fin.val hx
  have hd := Nat.mod_add_div x.val p
  dsimp [halaszResidueQuotient]
  rw [Nat.mul_add,Nat.mul_one]
  omega

lemma halasz_residue_quotient_injOn {M p : ℕ} (hp : 0<p) (b : Fin p) :
    Set.InjOn (halaszResidueQuotient (M := M) p)
      ((univ.filter (fun x : Fin M => halaszResidueIndex hp x=b)) : Set (Fin M)) := by
  intro x hx y hy hxy
  apply Fin.ext
  have hx' : x.val % p=b.val := congrArg Fin.val (mem_filter.mp hx).2
  have hy' : y.val % p=b.val := congrArg Fin.val (mem_filter.mp hy).2
  have hd : x.val/p=y.val/p := congrArg Fin.val hxy
  change x.val/p=y.val/p at hd
  have hdx := Nat.mod_add_div x.val p
  have hdy := Nat.mod_add_div y.val p
  rw [hd] at hdx
  omega

def halaszResidueTupleQuotient {s k N M : ℕ} (p : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin M)) :
    (Fin k → Fin N) × (Fin s → Fin (M/p+1)) :=
  (x.1,fun i => halaszResidueQuotient p (x.2 i))

lemma halasz_residue_tuple_quotient_injOn {s k N M p : ℕ} (hp : 0<p)
    (Z : Finset (Fin k → Fin N)) (b : Fin p) :
    Set.InjOn (halaszResidueTupleQuotient (s := s) (k := k) (N := N) (M := M) p)
      ((Z×ˢFintype.piFinset (fun _ : Fin s =>
        univ.filter (fun x => halaszResidueIndex hp x=b))) :
          Finset ((Fin k → Fin N) × (Fin s → Fin M))) := by
  intro x hx y hy hxy
  apply Prod.ext
  · exact congrArg (fun z : (Fin k → Fin N) × (Fin s → Fin (M/p+1)) => z.1) hxy
  · funext i
    apply halasz_residue_quotient_injOn hp b
    · exact Fintype.mem_piFinset.mp (mem_product.mp hx).2 i
    · exact Fintype.mem_piFinset.mp (mem_product.mp hy).2 i
    · exact congrFun (congrArg
        (fun z : (Fin k → Fin N) × (Fin s → Fin (M/p+1)) => z.2) hxy) i

lemma halasz_residue_tuple_trace {s k N M p : ℕ} (hp : 0<p)
    (Z : Finset (Fin k → Fin N)) (b : Fin p)
    (x : (Fin k → Fin N) × (Fin s → Fin M))
    (hx : x∈Z×ˢFintype.piFinset (fun _ : Fin s =>
      univ.filter (fun x => halaszResidueIndex hp x=b))) :
    halaszCommonResidueFrequency p (p-1-b.val) (halaszResidueTupleQuotient p x) =
      fun j => halaszNatPowerFrequency k x.1 j + halaszNatPowerFrequency k x.2 j := by
  funext j
  dsimp [halaszCommonResidueFrequency,halaszResidueTupleQuotient,halaszNatPowerFrequency]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [halasz_residue_quotient_recover hp b (x.2 i)
    (mem_filter.mp (Fintype.mem_piFinset.mp (mem_product.mp hx).2 i)).2]

end TwoPointCorrelations

end OAI
end U34_9

section U34_10
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_multiplicative_phase {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    Complex.exp (((-Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul
    (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')]
  congr 1
  push_cast
  ring

lemma mrt_mixed_tuple_term {r : ℕ} (v : Fin r → ℕ)
    (hv : ∀ i, 0 < v i) {m : ℕ} (hm : 0 < m) (a b : ℕ → ℂ) (t : ℝ) :
    (∏ i, (a (v i) / (v i : ℂ)) *
      Complex.exp (((-Real.log (v i : ℝ) * t : ℝ) : ℂ) * Complex.I)) *
      ((b m / (m : ℂ)) *
        Complex.exp (((-Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
      ((∏ i, a (v i)) * b m) / ((∏ i, v i) * m : ℕ) *
        Complex.exp (((-Real.log (((∏ i, v i) * m : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [prod_mul_distrib, prod_div_distrib, mrt_prime_tuple_phase v hv t]
  have hprod : 0 < ∏ i, v i := prod_pos (fun i _ => hv i)
  have he := mrt_multiplicative_phase hprod hm t
  rw [← he]
  push_cast
  ring

theorem mrt_mixed_polynomial_identity (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hM : ∀ m ∈ M, 0 < m)
    (a b : ℕ → ℂ) (r L U : ℕ)
    (hsupport : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => P), ∀ m ∈ M,
      L < (∏ i, v i) * m ∧ (∏ i, v i) * m ≤ U) (t : ℝ) :
    (mrtExponentialPolynomial P (fun p => a p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t) ^ r *
      mrtExponentialPolynomial M (fun m => b m / (m : ℂ))
        (fun m => -Real.log (m : ℝ)) t =
      mrtExponentialPolynomial (Ioc L U)
        (fun n => mrtMixedPrimeCoefficient P M a b r n / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  let V := Fintype.piFinset (fun _ : Fin r => P)
  let S := V ×ˢ M
  let mult : ((Fin r → ℕ) × ℕ) → ℕ := fun v => (∏ i, v.1 i) * v.2
  let coeff : ((Fin r → ℕ) × ℕ) → ℂ := fun v => (∏ i, a (v.1 i)) * b v.2
  let term : ℕ → ℂ := fun n => (n : ℂ)⁻¹ *
    Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
  have hmap : ∀ v ∈ S, mult v ∈ Ioc L U := by
    intro v hv
    exact mem_Ioc.mpr (hsupport v.1 (mem_product.mp hv).1 v.2 (mem_product.mp hv).2)
  have hgroup : (∑ n ∈ Ioc L U, ∑ v ∈ S.filter (fun v => mult v = n),
      coeff v * term (mult v)) = ∑ v ∈ S, coeff v * term (mult v) :=
    sum_fiberwise_of_maps_to hmap _
  have hright : mrtExponentialPolynomial (Ioc L U)
      (fun n => mrtMixedPrimeCoefficient P M a b r n / (n : ℂ))
      (fun n => -Real.log (n : ℝ)) t = ∑ v ∈ S, coeff v * term (mult v) := by
    rw [← hgroup]
    unfold mrtExponentialPolynomial mrtMixedPrimeCoefficient mrtMixedPrimeFiber
    apply sum_congr rfl
    intro n _
    simp only [sum_div, sum_mul]
    apply sum_congr rfl
    intro v hv
    have he : mult v = n := (mem_filter.mp hv).2
    change coeff v / (n : ℂ) * _ = coeff v * term (mult v)
    rw [he]
    dsimp [term]
    ring
  rw [hright]
  unfold mrtExponentialPolynomial
  rw [sum_pow', sum_mul]
  simp_rw [mul_sum]
  rw [sum_product]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro m hm
  simpa only [coeff, term, mult, div_eq_mul_inv, mul_assoc] using
    mrt_mixed_tuple_term v
      (fun i => (hP _ (Fintype.mem_piFinset.mp hv i)).pos) (hM m hm) a b t

theorem mrt_mixed_prime_cofactor_mean_square (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hM : ∀ m ∈ M, 0 < m)
    (a b : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ m ∈ M, ‖b m‖ ≤ 1)
    (r : ℕ) {L U : ℕ} (hL : 0 < L) (hLU : L ≤ U)
    (hsupport : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => P), ∀ m ∈ M,
      L < (∏ i, v i) * m ∧ (∏ i, v i) * m ≤ U)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖(mrtExponentialPolynomial P (fun p => a p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t) ^ r *
        mrtExponentialPolynomial M (fun m => b m / (m : ℂ))
          (fun m => -Real.log (m : ℝ)) t‖ ^ 2) ≤
      16 * Real.exp 1 * ((T + U) / (L : ℝ)) * (r.factorial : ℝ) ^ 2 *
        (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 := by
  simp_rw [mrt_mixed_polynomial_identity P M hP hM a b r L U hsupport]
  exact mrt_mixed_coefficient_mean_square P M hP a b ha hb r hL hLU hT

end TwoPointCorrelations

end OAI
end U34_10

section U34_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma major_arc_unit_indicator (q : ℕ) [NeZero q] (b : ZMod q)
    (hb : IsUnit b) (n : ZMod q) :
    (if n = b then (1 : ℂ) else 0) = (q.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, χ b⁻¹ * χ n := by
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb n]
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  by_cases h : n = b
  · simp [h, hφ]
  · simp [h, Ne.symm h]

lemma major_arc_unit_progression (S : Finset ℕ) (v : ℕ → ℂ)
    (q : ℕ) [NeZero q] (b : ZMod q) (hb : IsUnit b) :
    (∑ n ∈ S, if (n : ZMod q) = b then v n else 0) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ b⁻¹ * ∑ n ∈ S, v n * χ (n : ZMod q) := by
  have hi (n : ℕ) : (if (n : ZMod q) = b then v n else 0) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ b⁻¹ * (v n * χ (n : ZMod q)) := by
    have h := congrArg (fun z : ℂ => z * v n)
      (major_arc_unit_indicator q b hb (n : ZMod q))
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h, mul_assoc, sum_mul]
    congr 1
    apply sum_congr rfl
    intro χ _
    ring
  simp_rw [hi]
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro χ _
  rw [mul_sum]

lemma major_arc_unit_progression_norm (S : Finset ℕ) (v : ℕ → ℂ)
    (q : ℕ) [NeZero q] (b : ZMod q) (hb : IsUnit b) :
    ‖∑ n ∈ S, if (n : ZMod q) = b then v n else 0‖ ≤
      (q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        ‖∑ n ∈ S, v n * χ (n : ZMod q)‖ := by
  rw [major_arc_unit_progression S v q b hb, norm_mul, norm_inv,
    Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro χ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

lemma major_arc_typical_twist {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    mrtTypicalCoefficient J P (twistByCharacter F χ) =
      twistByCharacter (mrtTypicalCoefficient J P F) χ := by
  funext n
  simp only [mrtTypicalCoefficient, twistByCharacter]
  split_ifs <;> simp

end TwoPointCorrelations

end OAI
end U34_11

section U34_12
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtCorrectionMaskedCofactor {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (d n : ℕ) : ℂ :=
  if mrtTypical J P (d*n) then mrtCompletePart F n else 0

lemma mrt_correction_masked_dilation {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (d n : ℕ) :
    dilationSequence d (mrtCorrectionMaskedCofactor J P F d) n =
      if mrtTypical J P n then dilationSequence d (mrtCompletePart F) n else 0 := by
  unfold dilationSequence mrtCorrectionMaskedCofactor
  by_cases hd : d ∣ n
  · simp only [hd,ite_true,Nat.mul_div_cancel' hd]
  · simp only [hd,ite_false,ite_self]

lemma mrt_correction_masked_oneBounded {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F) (d : ℕ) :
    OneBounded (mrtCorrectionMaskedCofactor J P F d) := by
  intro n hn
  unfold mrtCorrectionMaskedCofactor
  split_ifs
  · exact mrtCompletePart_oneBounded F hF n hn
  · simp

lemma mrt_correction_masked_of_avoids {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) {d : ℕ} (hd : mrtPrimeAvoids (J.biUnion P) d) :
    mrtCorrectionMaskedCofactor J P F d = mrtTypicalCoefficient J P (mrtCompletePart F) := by
  funext n
  unfold mrtCorrectionMaskedCofactor mrtTypicalCoefficient
  rw [mrtTypical_mul_of_avoids J P hP hd n]

lemma mrt_correction_typical_finite {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : Multiplicative F) (hF1 : F 1=1)
    {n B : ℕ} (hn : 0 < n) (hnB : n ≤ B) :
    mrtTypicalCoefficient J P F n = ∑ d ∈ Icc 1 B, mrtCorrection F d*
      dilationSequence d (mrtCorrectionMaskedCofactor J P F d) n := by
  simp only [mrt_correction_masked_dilation]
  unfold mrtTypicalCoefficient
  by_cases ht : mrtTypical J P n
  · simpa only [ht,ite_true] using mrt_correction_finite_sum F hF hF1 hn hnB
  · simp only [ht,ite_false,mul_zero,sum_const_zero]

theorem mrt_correction_typical_short_sum {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : Multiplicative F) (hF1 : F 1=1)
    (H v B : ℕ) (hv : v+H ≤ B) (α : ℝ) :
    shortExponentialSum (mrtTypicalCoefficient J P F) H α (v:ℕ) =
      ∑ d ∈ Icc 1 B, mrtCorrection F d*
        shortExponentialSum (dilationSequence d (mrtCorrectionMaskedCofactor J P F d))
          H α (v:ℕ) := by
  simp only [shortExponentialSum_at_nat]
  calc
    _ = ∑ n ∈ Icc (v+1) (v+H),
        (∑ d ∈ Icc 1 B, mrtCorrection F d*
          dilationSequence d (mrtCorrectionMaskedCofactor J P F d) n)*additiveCharacter α n := by
      apply sum_congr rfl
      intro n hn
      rw [mrt_correction_typical_finite J P F hF hF1
        (by have hh := (mem_Icc.mp hn).1; omega) ((mem_Icc.mp hn).2.trans hv)]
    _ = _ := by
      simp only [sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]

lemma mrt_correction_typical_integral_sum {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : Multiplicative F) (hF1 : F 1=1)
    (X H : ℕ) (α : ℝ) :
    shortExponentialIntegral (mrtTypicalCoefficient J P F) X H α ≤
      ∑ d ∈ Icc 1 (X+H), ‖mrtCorrection F d‖*
        shortExponentialIntegral
          (dilationSequence d (mrtCorrectionMaskedCofactor J P F d)) X H α := by
  simp only [shortExponentialIntegral_eq_sum]
  calc
    _ ≤ ∑ v ∈ range X, ∑ d ∈ Icc 1 (X+H), ‖mrtCorrection F d‖*
        ‖shortExponentialSum (dilationSequence d (mrtCorrectionMaskedCofactor J P F d))
          H α (v:ℕ)‖ := by
      apply sum_le_sum
      intro v hv
      rw [mrt_correction_typical_short_sum J P F hF hF1 H v (X+H)
        (by have hh := mem_range.mp hv; omega) α]
      simpa only [norm_mul] using norm_sum_le (Icc 1 (X+H))
        (fun d => mrtCorrection F d*shortExponentialSum
          (dilationSequence d (mrtCorrectionMaskedCofactor J P F d)) H α (v:ℕ))
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

theorem mrt_correction_typical_tail {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F) (hF1 : F 1=1)
    (X H W : ℕ) (hW : 0 < W) (hHX : H ≤ X)
    (havoid : ∀ d : ℕ, 0 < d → d ≤ W → mrtPrimeAvoids (J.biUnion P) d)
    (α : ℝ) :
    shortExponentialIntegral (mrtTypicalCoefficient J P F) X H α ≤
      (∑ d ∈ (Icc 1 (X+H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖*
        shortExponentialIntegral
          (dilationSequence d (mrtTypicalCoefficient J P (mrtCompletePart F))) X H α) +
      2*mrtCorrectionBound*X*H*(W:ℝ)^(-(1/4:ℝ)) := by
  let U := (Icc 1 (X+H)).filter (fun d => ¬d ≤ W)
  have htail : (∑ d ∈ U, ‖mrtCorrection F d‖*
      shortExponentialIntegral (dilationSequence d (mrtCorrectionMaskedCofactor J P F d)) X H α) ≤
      2*mrtCorrectionBound*X*H*(W:ℝ)^(-(1/4:ℝ)) := by
    have hm := mrt_correction_tail_bound F hFb hF1 hW U
      (fun d hd => by have hh := (mem_filter.mp hd).2; omega)
    calc
      _ ≤ (H:ℝ)*(X+H)*(∑ d ∈ U, ‖mrtCorrection F d‖/(d:ℝ)) := by
        rw [mul_sum]
        apply sum_le_sum
        intro d hd
        have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hi := mrt_dilation_short_integral (mrtCorrectionMaskedCofactor J P F d)
          (mrt_correction_masked_oneBounded J P F hFb d) d X H hd0 α
        calc
          _ ≤ ‖mrtCorrection F d‖*((H:ℝ)*((X+H)/d:ℕ)) :=
            mul_le_mul_of_nonneg_left hi (norm_nonneg _)
          _ ≤ ‖mrtCorrection F d‖*((H:ℝ)*((X+H:ℕ):ℝ)/(d:ℝ)) := by
            have hh₀ : (((X+H)/d:ℕ):ℝ) ≤ ((X+H:ℕ):ℝ)/(d:ℝ) := Nat.cast_div_le
            have hh : (H:ℝ)*((X+H)/d:ℕ) ≤ (H:ℝ)*(((X+H:ℕ):ℝ)/(d:ℝ)) :=
              mul_le_mul_of_nonneg_left hh₀ (Nat.cast_nonneg H)
            simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hh (norm_nonneg (mrtCorrection F d))
          _ = _ := by push_cast; ring
      _ ≤ (H:ℝ)*(X+H)*(mrtCorrectionBound*(W:ℝ)^(-(1/4:ℝ))) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
        have hHXr : (H:ℝ) ≤ X := by exact_mod_cast hHX
        have hC : 0 ≤ mrtCorrectionBound*(W:ℝ)^(-(1/4:ℝ)) := by
          unfold mrtCorrectionBound
          positivity
        have hh := mul_le_mul_of_nonneg_right hHXr (mul_nonneg (Nat.cast_nonneg H) hC)
        nlinarith
  have hsmall : (∑ d ∈ (Icc 1 (X+H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖*
      shortExponentialIntegral (dilationSequence d (mrtCorrectionMaskedCofactor J P F d)) X H α) =
      ∑ d ∈ (Icc 1 (X+H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖*
        shortExponentialIntegral
          (dilationSequence d (mrtTypicalCoefficient J P (mrtCompletePart F))) X H α := by
    apply sum_congr rfl
    intro d hd
    obtain ⟨hdI,hdW⟩ := mem_filter.mp hd
    rw [mrt_correction_masked_of_avoids J P hP F (havoid d (mem_Icc.mp hdI).1 hdW)]
  calc
    _ ≤ ∑ d ∈ Icc 1 (X+H), ‖mrtCorrection F d‖*
        shortExponentialIntegral (dilationSequence d (mrtCorrectionMaskedCofactor J P F d)) X H α :=
      mrt_correction_typical_integral_sum J P F hF hF1 X H α
    _ = _ + ∑ d ∈ U, ‖mrtCorrection F d‖*
        shortExponentialIntegral (dilationSequence d (mrtCorrectionMaskedCofactor J P F d)) X H α :=
      (sum_filter_add_sum_filter_not _ (fun d => d ≤ W) _).symm
    _ ≤ _ := by rw [hsmall]; exact add_le_add le_rfl htail

theorem mrt_correction_typical_tail_below_primes {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F) (hF1 : F 1=1)
    (X H W : ℕ) (hW : 0 < W) (hHX : H ≤ X)
    (hlarge : ∀ j ∈ J, ∀ p ∈ P j, W < p) (α : ℝ) :
    shortExponentialIntegral (mrtTypicalCoefficient J P F) X H α ≤
      (∑ d ∈ (Icc 1 (X+H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖*
        shortExponentialIntegral
          (dilationSequence d (mrtTypicalCoefficient J P (mrtCompletePart F))) X H α) +
      2*mrtCorrectionBound*X*H*(W:ℝ)^(-(1/4:ℝ)) := by
  apply mrt_correction_typical_tail J P hP F hF hFb hF1 X H W hW hHX _ α
  intro d hd hdW
  apply mrtPrimeAvoids_of_lt _ hd
  intro p hp
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  exact hdW.trans_lt (hlarge j hj p hp)

end TwoPointCorrelations

end OAI
end U34_12

section U34_13
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrtTypicalCoefficient_prime_mul_coprime {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ) (hF : Multiplicative F)
    {p : ℕ} (hp : p ∈ P j) {m : ℕ} (hm : 0 < m) (hpm : ¬p ∣ m) :
    mrtTypicalCoefficient J P F (p * m) =
      F p * mrtTypicalCoefficient (J.erase j) P F m := by
  unfold mrtTypicalCoefficient
  rw [mrtTypical_prime_mul J P hP hdis hj hp]
  split_ifs
  · exact hF p m (hP j hj p hp).pos hm ((hP j hj p hp).coprime_iff_not_dvd.mpr hpm)
  · simp

noncomputable def mrtPrimeProductError (P : Finset ℕ)
    (active : ℕ → ℕ → Prop) (C A B : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n ∧ active p n then
    (C n - A p * B (n / p)) / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ)
  else 0

theorem mrt_prime_product_error_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (active : ℕ → ℕ → Prop) (C A B : ℕ → ℂ)
    (hC : OneBounded C) (hA : OneBounded A) (hB : OneBounded B)
    (hproduct : ∀ p ∈ P, ∀ m, 0 < m → ¬p ∣ m → C (p * m) = A p * B m)
    {n : ℕ} (hn : 0 < n) :
    ‖mrtPrimeProductError P active C A B n‖ ≤ 2 * mrtPrimeSquareCount P n := by
  unfold mrtPrimeProductError
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P, if p ^ 2 ∣ n then (2 : ℝ) else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hgate : p ∣ n ∧ active p n
      · rw [ite_eq_left hgate]
        have hm : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hgate.1) (hP p hp).pos
        by_cases hsquare : p ^ 2 ∣ n
        · rw [ite_eq_left hsquare, norm_div, Complex.norm_natCast]
          have hc : ‖C n - A p * B (n / p)‖ ≤ 2 := by
            apply (norm_sub_le _ _).trans
            rw [norm_mul]
            have hab := mul_le_mul (hA p (hP p hp).pos) (hB (n / p) hm)
              (norm_nonneg _) zero_le_one
            nlinarith [hC n hn]
          calc
            _ ≤ 2 / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hc (by positivity)
            _ ≤ 2 := div_le_self (by norm_num) (by norm_num)
        · have hnot : ¬p ∣ n / p := by
            intro hd
            apply hsquare
            simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hgate.1).mp hd
          have he : C n = A p * B (n / p) := by
            calc
              C n = C (p * (n / p)) := congrArg C (Nat.mul_div_cancel' hgate.1).symm
              _ = _ := hproduct p hp (n / p) hm hnot
          rw [he, sub_self, zero_div, norm_zero, ite_eq_right hsquare]
      · rw [ite_eq_right hgate, norm_zero]
        split_ifs <;> norm_num
    _ = _ := by
      unfold mrtPrimeSquareCount
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> norm_num

end TwoPointCorrelations

end OAI
end U34_13

section U34_14
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrtPrimeAvoids_prime_outside (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p.Prime) (hpout : p ∉ P) :
    mrtPrimeAvoids P p := by
  intro q hq hqp
  have he : q = p := (Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp hqp
  exact hpout (he ▸ hq)

lemma mrtPrimeAvoids_pow (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {d : ℕ} (hd : mrtPrimeAvoids P d) (k : ℕ) :
    mrtPrimeAvoids P (d ^ k) := by
  induction k with
  | zero =>
    intro p hp hdiv
    exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one (by simpa only [pow_zero] using hdiv))
  | succ k ih =>
    rw [pow_succ']
    exact (mrtPrimeAvoids_mul P hP d (d ^ k)).mpr ⟨hd, ih⟩

theorem mrtTypicalCoefficient_mul_of_avoids {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (havoid : mrtPrimeAvoids (J.biUnion P) d) :
    mrtTypicalCoefficient J P F (d * n) = F d * mrtTypicalCoefficient J P F n := by
  unfold mrtTypicalCoefficient
  rw [mrtTypical_mul_of_avoids J P hP havoid n]
  split_ifs
  · exact hF d n hd hn
  · simp only [mul_zero]

theorem mrtTypicalComplete_mul_of_avoids {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (havoid : mrtPrimeAvoids (J.biUnion P) d) :
    mrtTypicalCoefficient J P (mrtCompletePart F) (d * n) =
      mrtCompletePart F d * mrtTypicalCoefficient J P (mrtCompletePart F) n := by
  exact mrtTypicalCoefficient_mul_of_avoids J P hP (mrtCompletePart F)
    (fun _ _ ha hb => mrtCompletePart_mul F ha hb) hd hn havoid

theorem mrtTypicalComplete_prime_pow_outside {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ q ∈ P j, q.Prime)
    (F : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (hpout : p ∉ J.biUnion P)
    (k n : ℕ) (hn : 0 < n) :
    mrtTypicalCoefficient J P (mrtCompletePart F) (p ^ k * n) =
      F p ^ k * mrtTypicalCoefficient J P (mrtCompletePart F) n := by
  have hprime : ∀ q ∈ J.biUnion P, q.Prime := by
    intro q hq
    obtain ⟨j, hj, hqj⟩ := mem_biUnion.mp hq
    exact hP j hj q hqj
  have ha := mrtPrimeAvoids_prime_outside (J.biUnion P) hprime hp hpout
  rw [mrtTypicalComplete_mul_of_avoids J P hP F (pow_pos hp.pos k) hn
    (mrtPrimeAvoids_pow (J.biUnion P) hprime ha k), mrtCompletePart_prime_pow F hp k]

theorem mrtTypicalComplete_prime_pow_above {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ q ∈ P j, q.Prime)
    {U : ℝ} (hupper : ∀ j ∈ J, ∀ q ∈ P j, (q : ℝ) ≤ U)
    (F : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (hUp : U < (p : ℝ))
    (k n : ℕ) (hn : 0 < n) :
    mrtTypicalCoefficient J P (mrtCompletePart F) (p ^ k * n) =
      F p ^ k * mrtTypicalCoefficient J P (mrtCompletePart F) n := by
  apply mrtTypicalComplete_prime_pow_outside J P hP F hp _ k n hn
  intro hmem
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hmem
  exact (not_le_of_gt hUp) (hupper j hj p hpj)

end TwoPointCorrelations

end OAI
end U34_14

section U34_15
namespace OAI

namespace TwoPointCorrelations

open Finset Problem337
open scoped Classical

lemma sieve_primesLE_card (z : ℕ) : (Nat.primesLE z).card ≤ z := by
  have hs : Nat.primesLE z ⊆ Icc 1 z := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
  simpa using card_le_card hs

theorem sieve_goldbach_pairs_finite :
    ∃ C : ℝ, 0 < C ∧ ∀ N z : ℕ, 2 ∣ N → N ≠ 0 → 2 ≤ z →
      8 * (halaszMertensConstant + Real.log 2) ≤ Real.log z →
      ((PrimePairSieve.primePairs N).card : ℝ) ≤
        C * N * sieveSingularFactor N / Real.log z ^ 2 +
          (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * z := by
  obtain ⟨c, hc, hden⟩ := sieve_goldbach_denominator_log_square
  refine ⟨1 / c, by positivity, ?_⟩
  intro N z hN hN0 hz hscale
  have hlog : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hS := sieve_singular_factor_pos N
  have hd := hden N z hN hN0 hz hscale
  have hmain : ((N - 1 : ℕ) : ℝ) / GoldbachSelberg.denominator N (primorial z) z ≤
      (1 / c) * N * sieveSingularFactor N / Real.log z ^ 2 := by
    calc
      _ ≤ (N : ℝ) / GoldbachSelberg.denominator N (primorial z) z := by
        apply div_le_div_of_nonneg_right _ (GoldbachSelberg.denominator_pos N (primorial z)
          hN (squarefree_primorial z) (by omega)).le
        exact_mod_cast Nat.sub_le N 1
      _ ≤ (N : ℝ) / (c * Real.log z ^ 2 / sieveSingularFactor N) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hd
      _ = _ := by field_simp
  have hp := GoldbachSelberg.primePairs_le_primorial N hN (z := z) (by omega)
  have hcard : ((Nat.primesLE z).card : ℝ) ≤ z := by exact_mod_cast sieve_primesLE_card z
  linarith

end TwoPointCorrelations

end OAI
end U34_15

section U34_16
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_band_scale_sum (J : ℕ) :
    (∑ j ∈ range J, halaszBandScale j) = Real.log 2 * ((2 : ℝ) ^ J - 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [sum_range_succ, ih]
      simp only [halaszBandScale, pow_succ]
      ring

lemma halasz_band_scale_sum_le (J : ℕ) :
    (∑ j ∈ range J, halaszBandScale j) ≤ halaszBandScale J := by
  rw [halasz_band_scale_sum]
  dsimp [halaszBandScale]
  have htwo := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  nlinarith

lemma halasz_band_inverse_sum (J : ℕ) :
    (∑ j ∈ range J, (halaszBandScale j)⁻¹) =
      (2 / Real.log 2) * (1 - ((2 : ℝ)⁻¹) ^ J) := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [sum_range_succ, ih]
      simp only [halaszBandScale, mul_inv_rev, inv_pow, pow_succ]
      ring

lemma halasz_band_inverse_sum_le (J : ℕ) :
    (∑ j ∈ range J, (halaszBandScale j)⁻¹) ≤ 2 / Real.log 2 := by
  rw [halasz_band_inverse_sum]
  have htwo : 0 ≤ 2 / Real.log 2 := by positivity
  have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ J := by positivity
  nlinarith

lemma halasz_band_min_split {A : ℝ} (_hA : 0 ≤ A) (J k : ℕ) (hk : k ≤ J) :
    (∑ j ∈ range J, min A (halaszBandScale j)) ≤
      halaszBandScale k + (J - k : ℕ) * A := by
  rw [← sum_range_add_sum_Ico _ hk]
  have hfirst : (∑ j ∈ range k, min A (halaszBandScale j)) ≤ halaszBandScale k :=
    (sum_le_sum (fun j _ => min_le_right _ _)).trans (halasz_band_scale_sum_le k)
  have hlast : (∑ j ∈ Ico k J, min A (halaszBandScale j)) ≤ (J - k : ℕ) * A := by
    apply (sum_le_sum (fun j _ => min_le_left _ _)).trans_eq
    simp
  exact add_le_add hfirst hlast

theorem halasz_band_saving_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (J : ℕ) (V M : ℝ), 0 ≤ V → 0 ≤ M → halaszBandScale J ≤ 2 * V →
      (∑ j ∈ range J, min (V * Real.exp (-M)) (halaszBandScale j)) ≤
        C * V * (M + 1) * Real.exp (-M) := by
  let C := 1 / Real.log 2 + 3
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro J V M hV hM htop
  let r : ℕ := ⌈M / Real.log 2⌉₊
  let A := V * Real.exp (-M)
  have hA : 0 ≤ A := mul_nonneg hV (Real.exp_pos _).le
  have hrlo : M / Real.log 2 ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < M / Real.log 2 + 1 := Nat.ceil_lt_add_one (div_nonneg hM htwo.le)
  have hpow : Real.exp M ≤ (2 : ℝ) ^ r := by
    have h := Real.exp_le_exp.mpr ((div_le_iff₀ htwo).mp hrlo)
    simpa only [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h
  have hsum : (∑ j ∈ range J, min A (halaszBandScale j)) ≤ ((r : ℝ) + 2) * A := by
    by_cases hrJ : r ≤ J
    · have hscale : halaszBandScale (J - r) ≤ 2 * A := by
        have hmul : halaszBandScale (J - r) * (2 : ℝ) ^ r = halaszBandScale J := by
          dsimp [halaszBandScale]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hrJ]
        calc
          _ = halaszBandScale J / (2 : ℝ) ^ r := by rw [← hmul]; field_simp
          _ ≤ 2 * V / (2 : ℝ) ^ r := div_le_div_of_nonneg_right htop (by positivity)
          _ ≤ 2 * V / Real.exp M := div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hpow
          _ = 2 * A := by dsimp [A]; rw [Real.exp_neg]; ring
      have hs := halasz_band_min_split hA J (J - r) (Nat.sub_le _ _)
      have hcard : J - (J - r) = r := Nat.sub_sub_self hrJ
      rw [hcard] at hs
      nlinarith
    · have hcount : (J : ℝ) ≤ r := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hrJ))
      have hs : (∑ j ∈ range J, min A (halaszBandScale j)) ≤ (J : ℝ) * A := by
        apply (sum_le_sum (fun j _ => min_le_left _ _)).trans_eq
        simp
      nlinarith
  have hlinear : (r : ℝ) + 2 ≤ C * (M + 1) := by
    have hi : 0 ≤ 1 / Real.log 2 := by positivity
    dsimp [C]
    rw [div_eq_mul_inv] at hrhi
    simp only [one_div] at hi ⊢
    nlinarith
  calc
    _ ≤ ((r : ℝ) + 2) * A := hsum
    _ ≤ (C * (M + 1)) * A := mul_le_mul_of_nonneg_right hlinear hA
    _ = _ := by dsimp [A]; ring

end TwoPointCorrelations

end OAI
end U34_16

section U34_17
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma halasz_denominator_prime_error {X a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbX : b < X) :
    (∑ p ∈ mrtPrimeBand a b,
      halaszDenominatorWeight X p * (Real.log (p : ℝ) / p)) ≤
      Real.log (Real.log X - Real.log a) - Real.log (Real.log X - Real.log b) +
        2 * halaszMertensConstant * halaszDenominatorWeight X b := by
  let w := halaszDenominatorWeight X
  let E := fun x => partialCoefficientSum halaszPrimeWeight x - Real.log x
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hxpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha0.trans_le hx.1
  have hxX (x : ℝ) (hx : x ∈ Set.Icc a b) : x < X := hx.2.trans_lt hbX
  have hwpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 ≤ w x :=
    inv_nonneg.mpr (halasz_log_gap_pos (hxpos x hx) (hxX x hx)).le
  have hE (x : ℝ) (hx : x ∈ Set.Icc a b) : |E x| ≤ halaszMertensConstant := by
    dsimp [E]
    rw [halasz_prime_weight_prefix]
    exact halasz_prime_prefix_mass (ha.trans hx.1)
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt w (deriv w x) x :=
    (halasz_denominator_hasDerivAt (hxpos x hx) (hxX x hx)).differentiableAt.hasDerivAt
  have hdc : ContinuousOn (deriv w) (Set.Icc a b) :=
    halasz_denominator_deriv_continuous ha0 hbX
  have hdi : IntervalIntegrable (deriv w) volume a b := hdc.intervalIntegrable_of_Icc hab
  have hint : (∫ x in a..b, deriv w x) = w b - w a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (by simpa [Set.uIcc_of_le hab] using hx)) hdi
  have hi : |∫ x in a..b, deriv w x * E x| ≤ halaszMertensConstant * (w b - w a) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun x => deriv w x * E x) (g := fun x => halaszMertensConstant * deriv w x) hab
      (Filter.Eventually.of_forall (fun x hx => by
        have hxi : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
        have hd0 : 0 ≤ deriv w x := by
          rw [(halasz_denominator_hasDerivAt (hxpos x hxi) (hxX x hxi)).deriv]
          exact div_nonneg (inv_nonneg.mpr (hxpos x hxi).le) (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd0]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hE x hxi) hd0))
      (hdi.const_mul halaszMertensConstant)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hint] at hb
    exact hb
  have hAbel := halasz_prime_partial_summation a b ha0 hab w
    (fun x hx => (hd x hx).differentiableAt) hdc
  rw [halasz_denominator_integral ha0 hab hbX] at hAbel
  change _ = w b * E b - w a * E a - _ at hAbel
  have heb := mul_le_mul_of_nonneg_left (abs_le.mp (hE b ⟨hab, le_rfl⟩)).2
    (hwpos b ⟨hab, le_rfl⟩)
  have hea := mul_le_mul_of_nonneg_left (abs_le.mp (hE a ⟨le_rfl, hab⟩)).1
    (hwpos a ⟨le_rfl, hab⟩)
  have hilow := (abs_le.mp hi).1
  dsimp [w] at *
  linarith

theorem halasz_denominator_prime_mass {X L : ℝ} (hL : 1 ≤ L) (hLX : L ≤ X / 2) :
    (∑ p ∈ mrtPrimeBand L (X / 2),
      Real.log (p : ℝ) / ((p : ℝ) * Real.log (X / p))) ≤
      Real.log (Real.log X) - Real.log (Real.log 2) +
        2 * halaszMertensConstant / Real.log 2 := by
  have hX : 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hhX : X / 2 < X := by linarith
  have he : Real.log X - Real.log (X / 2) = Real.log 2 := by
    rw [Real.log_div hX0.ne' (by norm_num)]
    ring
  have hgap := halasz_log_gap_pos hL0 (lt_of_le_of_lt hLX hhX)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hmain := Real.log_le_log hgap (show Real.log X - Real.log L ≤ Real.log X by linarith)
  have hb := halasz_denominator_prime_error hL hLX hhX
  have hsum : (∑ p ∈ mrtPrimeBand L (X / 2),
      Real.log (p : ℝ) / ((p : ℝ) * Real.log (X / p))) =
      ∑ p ∈ mrtPrimeBand L (X / 2),
        halaszDenominatorWeight X p * (Real.log (p : ℝ) / p) := by
    apply sum_congr rfl
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mrtPrimeBand_prime hp).pos
    rw [Real.log_div hX0.ne' hp0.ne', halaszDenominatorWeight]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hsum]
  dsimp [halaszDenominatorWeight]
  simp only [halaszDenominatorWeight, he, ← div_eq_mul_inv] at hb
  linarith

end TwoPointCorrelations

end OAI
end U34_17

section U34_18
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_mixed_logarithmic_approximation_all (G B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) (_hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L)
    (hmul : ∀ p : ℕ, p.Prime → L < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    ‖(∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) -
      halaszMixedPrimeConvolution G B N L N‖ ≤
        (N:ℝ)*(halaszPrimePowerConstant+Real.log L+halaszMertensConstant) := by
  by_cases hLN : L ≤ (N:ℝ)
  · exact halasz_mixed_logarithmic_approximation G B hB N hL hLN hmul
  have hNL : (N:ℝ) < L := lt_of_not_ge hLN
  have hempty : mrtPrimeBand L N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hb := mrtPrimeBand_bounds (by linarith : 0 ≤ L) (Nat.cast_nonneg N) hp
    linarith
  simp only [halaszMixedPrimeConvolution,hempty,sum_empty,sub_zero]
  have hc := halaszPrimePowerConstant_nonneg
  have hm := halaszMertensConstant_nonneg
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  calc
    _ ≤ ∑ n ∈ Icc 1 N, Real.log L := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      have hn1 := (mem_Icc.mp hn).1
      have hln : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hln]
      apply (mul_le_of_le_one_left hln (hB n hn1)).trans
      apply Real.log_le_log (by exact_mod_cast hn1)
      exact (show (n:ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn).2).trans hNL.le
    _ = (N:ℝ)*Real.log L := by simp
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α:=ℝ) N]

lemma halasz_mixed_prefix_log (G B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L)
    (hmul : ∀ p : ℕ, p.Prime → L < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    ‖(∑ n ∈ Icc 1 N, B n)*(Real.log (N:ℝ):ℂ) -
      halaszMixedPrimeConvolution G B N L N‖ ≤
        (halaszPrimePowerConstant+Real.log L+halaszMertensConstant+1)*(N:ℝ) := by
  have he := halasz_logarithmic_sum_error B hB N hN
  have hp := halasz_mixed_logarithmic_approximation_all G B hB N hN hL hmul
  have ht := norm_add_le
    ((∑ n ∈ Icc 1 N, B n)*(Real.log (N:ℝ):ℂ) -
      ∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ))
    ((∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) -
      halaszMixedPrimeConvolution G B N L N)
  rw [sub_add_sub_cancel] at ht
  nlinarith

lemma halasz_mixed_real_log_approximation (G B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L)
    (hmul : ∀ p : ℕ, p.Prime → L < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m)
    {x : ℝ} (hNx : (N:ℝ) ≤ x) (hxN : x ≤ 2*N) :
    ‖(∑ n ∈ Icc 1 N, B n)*(Real.log x:ℂ) -
      halaszMixedPrimeConvolution G B N L N‖ ≤
        (halaszPrimePowerConstant+Real.log L+halaszMertensConstant+1+Real.log 2)*x := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 < x := hN0.trans_le hNx
  have hgap0 : 0 ≤ Real.log x-Real.log (N:ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hN0 hNx)
  have hgap2 : Real.log x-Real.log (N:ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_log hx0 hxN
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hN0.ne'] at hh
    linarith
  have he : (∑ n ∈ Icc 1 N, B n)*(Real.log x:ℂ) -
      halaszMixedPrimeConvolution G B N L N =
      (∑ n ∈ Icc 1 N, B n)*((Real.log x-Real.log (N:ℝ):ℝ):ℂ) +
      ((∑ n ∈ Icc 1 N, B n)*(Real.log (N:ℝ):ℂ) -
        halaszMixedPrimeConvolution G B N L N) := by push_cast; ring
  have hC : 0 ≤ halaszPrimePowerConstant+Real.log L+halaszMertensConstant+1+Real.log 2 := by
    have := halaszPrimePowerConstant_nonneg
    have := halaszMertensConstant_nonneg
    have := Real.log_nonneg hL
    positivity
  rw [he]
  calc
    _ ≤ ‖(∑ n ∈ Icc 1 N, B n)*((Real.log x-Real.log (N:ℝ):ℝ):ℂ)‖ +
        ‖(∑ n ∈ Icc 1 N, B n)*(Real.log (N:ℝ):ℂ) -
          halaszMixedPrimeConvolution G B N L N‖ := norm_add_le _ _
    _ ≤ (N:ℝ)*Real.log 2 +
        (halaszPrimePowerConstant+Real.log L+halaszMertensConstant+1)*(N:ℝ) := by
      apply add_le_add _ (halasz_mixed_prefix_log G B hB N hN hL hmul)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hgap0]
      exact mul_le_mul (halasz_bounded_prefix_norm B hB N) hgap2 hgap0 (Nat.cast_nonneg N)
    _ = (halaszPrimePowerConstant+Real.log L+halaszMertensConstant+1+Real.log 2)*(N:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hNx hC

lemma halasz_mixed_real_inner_approximation (G B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L)
    (hmul : ∀ p : ℕ, p.Prime → L < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m)
    {x : ℝ} (hx : 1 < x) (hNx : (N:ℝ) ≤ x) (hxN : x ≤ 2*N) :
    ‖(∑ n ∈ Icc 1 N, B n) - halaszMixedPrimeConvolution G B N L N/(Real.log x:ℂ)‖ ≤
      (halaszPrimePowerConstant+Real.log L+halaszMertensConstant+1+Real.log 2)*x/Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hlogC : (Real.log x:ℂ) ≠ 0 := by exact_mod_cast hlog.ne'
  have he : (∑ n ∈ Icc 1 N, B n) - halaszMixedPrimeConvolution G B N L N/(Real.log x:ℂ) =
      ((∑ n ∈ Icc 1 N, B n)*(Real.log x:ℂ) -
        halaszMixedPrimeConvolution G B N L N)/(Real.log x:ℂ) := by field_simp
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hlog]
  exact div_le_div_of_nonneg_right
    (halasz_mixed_real_log_approximation G B hB N hN hL hmul hNx hxN) hlog.le

end TwoPointCorrelations

end OAI
end U34_18

section U34_19
namespace OAI

namespace TwoPointCorrelations

open Filter

theorem halasz_band_power_cost :
    ∀ᶠ L : ℝ in atTop, ∀ (Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      Real.log (mrtBandUpper Q J) ≤ 2*Real.sqrt L →
      (2:ℝ)^J ≤ L^(1/1000:ℝ) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1000*Real.exp 1000))]
    with L hL hlogL
  intro Q J hQ hU
  have hL0 : 0 < L := by linarith
  have hsqrt : 2*Real.sqrt L ≤ L := by
    have hh : Real.sqrt L ≤ L/2 := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
    linarith
  have hlog2u : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hJ : (J:ℝ)*Real.log 2 ≤ Real.log L/1000 := by
    by_cases hj : (J:ℝ) ≤ Real.exp 1000
    · calc
        _ ≤ (J:ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2u
        _ ≤ Real.exp 1000 := hj
        _ ≤ _ := by linarith
    · have hjbig : Real.exp 1000 ≤ (J:ℝ) := le_of_not_ge hj
      have hj0 : (0:ℝ) < J := (Real.exp_pos _).trans_le hjbig
      have hj1 : (1:ℝ) ≤ J :=
        (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1000)).trans hjbig
      have hjlog : 1000 ≤ Real.log (J:ℝ) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1000) hjbig
      have hjpow : (J:ℝ)^J ≤ Real.log (mrtBandUpper Q J) := by
        rw [mrtBandUpper,Real.log_exp]
        calc
          _ ≤ (J:ℝ)^(4*J+2) := pow_le_pow_right₀ hj1 (by omega)
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ)
      have hJlog : (J:ℝ)*Real.log (J:ℝ) ≤ Real.log L := by
        have hh := Real.log_le_log (pow_pos hj0 J)
          (hjpow.trans (hU.trans hsqrt))
        simpa only [Real.log_pow] using hh
      have hh := mul_le_mul_of_nonneg_left hjlog (Nat.cast_nonneg J : (0:ℝ) ≤ J)
      nlinarith
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos hL0]
  apply Real.exp_le_exp.mpr
  nlinarith

end TwoPointCorrelations

end OAI
end U34_19

section U34_20
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_adjacent_band_gap (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandUpper Q j < mrtBandLower P Q (j + 1) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hpow : (j : ℝ) ^ (4 * j + 2) ≤ ((j : ℝ) + 1) ^ (4 * (j + 1)) := by
    calc
      _ ≤ ((j : ℝ) + 1) ^ (4 * j + 2) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  apply Real.exp_lt_exp.mpr
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hmul := mul_le_mul_of_nonneg_right hpow (pow_nonneg hlogQ.le j)
  have hp : 0 < (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j := by positivity
  nlinarith

lemma mrt_band_lower_monotone (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandLower P Q i ≤ mrtBandLower P Q j := by
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  refine Nat.le_induction le_rfl (fun k hk ih => ?_) j hij
  exact ih.trans (((mrt_band_endpoints P Q k (hi.trans hk) hP hPQ hlogQ).2).trans
    (mrt_adjacent_band_gap P Q k (hi.trans hk) hP hPQ hlogP).le)

lemma mrt_band_gap (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandUpper Q i < mrtBandLower P Q j :=
  (mrt_adjacent_band_gap P Q i hi hP hPQ hlogP).trans_le
    (mrt_band_lower_monotone P Q (i + 1) j (by omega) (by omega) hP hPQ hlogP)

theorem mrt_actual_bands_pairwise_disjoint (P Q : ℝ) (J : ℕ)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    Set.PairwiseDisjoint (Set.univ : Set {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)})
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := mem_Icc.mp i.property
  have hj := mem_Icc.mp j.property
  have hn : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  have hip := mrtPrimeBand_bounds
    ((mrt_band_endpoints P Q i hi.1 hP hPQ hlogQ).1.trans' (by norm_num))
    (Real.exp_pos _).le hpi
  have hjp := mrtPrimeBand_bounds
    ((mrt_band_endpoints P Q j hj.1 hP hPQ hlogQ).1.trans' (by norm_num))
    (Real.exp_pos _).le hpj
  change mrtBandLower P Q i < (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q i at hip
  change mrtBandLower P Q j < (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q j at hjp
  rcases lt_or_gt_of_ne hn with hij' | hji'
  · have hgap := mrt_band_gap P Q i j hi.1 hij' hP hPQ hlogP
    linarith
  · have hgap := mrt_band_gap P Q j i hj.1 hji' hP hPQ hlogP
    linarith

end TwoPointCorrelations

end OAI
end U34_20

section U34_21
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma mrt_band_count_le_scale (Q L : ℝ) (J : ℕ) (hL : 1 ≤ L)
    (hlogQ : 1 ≤ Real.log Q)
    (hmax : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (L ^ (99 / 100 : ℝ))) :
    (J : ℝ) ≤ L := by
  by_cases hJ : J = 0
  · simp [hJ, le_trans zero_le_one hL]
  have hJ1 : 1 ≤ J := by omega
  calc
    (J : ℝ) ≤ Real.log (mrtBandUpper Q J) :=
      mrt_band_index_le_log_upper Q J hJ1 hlogQ
    _ ≤ Real.log (Real.exp (L ^ (99 / 100 : ℝ))) :=
      Real.log_le_log (Real.exp_pos _)
        (hmax J (mem_Icc.mpr ⟨hJ1, le_rfl⟩))
    _ = L ^ (99 / 100 : ℝ) := Real.log_exp _
    _ ≤ L := Real.rpow_le_self_of_one_le hL (by norm_num)

lemma mrt_band_small_error (P Q L : ℝ) (J : ℕ) (hL : 1 ≤ L)
    (hP : 2 ≤ P) (hQ : 1 < Q) (hlogQ : Real.log Q ≤ L) (hJ : (J : ℝ) ≤ L) :
    2 * J * L ^ (-100 : ℝ) ≤ 4 * Real.log P / Real.log Q := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlP : (1 / 2 : ℝ) ≤ Real.log P := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hmono := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hP
    norm_num at hh
    linarith
  have hp : L ^ (-100 : ℝ) ≤ (L ^ 2)⁻¹ := by
    calc
      _ ≤ L ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = _ := by rw [Real.rpow_neg hLp.le, Real.rpow_two]
  calc
    _ ≤ 2 * L * (L ^ 2)⁻¹ := by gcongr
    _ = 2 / L := by field_simp
    _ ≤ _ := by
      apply (div_le_div_iff₀ hLp (Real.log_pos hQ)).mpr
      nlinarith

theorem mrt_typical_density : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (L ^ (99 / 100 : ℝ))) →
      ∀ (A N : ℕ) [NeZero N],
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      (uniformFiniteLaw (Fin N)).probability
        (fun n => ¬mrtTypical univ
          (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} =>
            mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) (A + n.val)) ≤
        C * Real.log P / Real.log Q := by
  obtain ⟨C, hC, hfamily⟩ := mrt_eventually_atypical_family
  refine ⟨2 * C + 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hfamily] with L hL hfamily
  intro P Q J hP hPQ hlogQ hmax A N _ hN
  have hQ : 1 < Q := lt_of_lt_of_le (by norm_num) (hP.trans hPQ)
  let ι := {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)}
  have hh := hfamily ι (fun j => mrtBandLower P Q j) (fun j => mrtBandUpper Q j)
    (fun j => (mrt_band_endpoints P Q j (mem_Icc.mp j.property).1 hP hPQ hlogQ).1)
    (fun j => (mrt_band_endpoints P Q j (mem_Icc.mp j.property).1 hP hPQ hlogQ).2)
    (fun j => hmax j j.property) A N hN
  have hcard : Fintype.card ι = J := by simp [ι]
  have hsum : (∑ j : ι, Real.log (mrtBandLower P Q j) /
      Real.log (mrtBandUpper Q j)) =
      ∑ j ∈ Icc 1 J, Real.log (mrtBandLower P Q j) /
        Real.log (mrtBandUpper Q j) := by
    exact (sum_subtype (p := fun j : ℕ => j ∈ Icc 1 J) (Icc 1 J)
      (fun _ => Iff.rfl) (fun j => Real.log (mrtBandLower P Q j) /
        Real.log (mrtBandUpper Q j))).symm
  rw [hcard, hsum] at hh
  have hmain := mrt_band_ratio_sum P Q J (by linarith) hQ
  have hcount := mrt_band_count_le_scale Q L J hL hlogQ hmax
  by_cases hJ : J = 0
  · have hnonneg : 0 ≤ (2 * C + 4) * Real.log P / Real.log Q := by
      exact div_nonneg (mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith))) (Real.log_pos hQ).le
    exact hh.trans (by simpa [hJ] using hnonneg)
  have hQmax : Q ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
    have hx := hmax 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rwa [mrtBandUpper_one Q (by linarith)] at hx
  have hlogmax : Real.log Q ≤ L := by
    calc
      _ ≤ Real.log (Real.exp (L ^ (99 / 100 : ℝ))) :=
        Real.log_le_log (by linarith) hQmax
      _ = L ^ (99 / 100 : ℝ) := Real.log_exp _
      _ ≤ L := Real.rpow_le_self_of_one_le hL (by norm_num)
  have herr := mrt_band_small_error P Q L J hL hP hQ hlogmax hcount
  have hscaled := mul_le_mul_of_nonneg_left hmain hC.le
  convert hh.trans (add_le_add hscaled herr) using 1
  ring

end TwoPointCorrelations

end OAI
end U34_21

section U34_22
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped ComplexConjugate Classical

lemma mrt_local_euler_log_error {z : ℂ} (hz : ‖z‖≤1/2) :
    |Real.log ‖(1-z)⁻¹‖-z.re| ≤ ‖z‖^2 := by
  have hz1 : ‖z‖<1 := by linarith
  have hi : (1-‖z‖)⁻¹≤2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0<1-‖z‖)).mpr
    linarith
  have hr : ‖Complex.log (1-z)⁻¹-z‖≤‖z‖^2 := by
    apply (Complex.norm_log_one_sub_inv_sub_self_le hz1).trans
    calc
      _ ≤ ‖z‖^2*2/2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hh := (Complex.abs_re_le_norm (Complex.log (1-z)⁻¹-z)).trans hr
  simpa only [Complex.sub_re,Complex.log_re] using hh

noncomputable def mrtCharacterPrimeEuler {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (S : Finset ℕ) : ℂ :=
  ∏ p ∈ S, (1-characterTwist χ t p/(p:ℂ))⁻¹

theorem mrt_character_euler_log_error {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N : ℕ) (S : Finset ℕ) (hS : S⊆primesUpTo N) :
    |Real.log ‖mrtCharacterPrimeEuler χ t S‖-
      (∑ p ∈ S, characterTwist χ t p/(p:ℂ)).re| ≤ 2 := by
  let z := fun p : ℕ => characterTwist χ t p/(p:ℂ)
  have hz (p : ℕ) (hp : p∈S) : ‖z p‖≤1/(p:ℝ) := by
    dsimp only [z]
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (characterTwist_norm_le_one χ t p) (Nat.cast_nonneg p)
  have hhalf (p : ℕ) (hp : p∈S) : ‖z p‖≤1/2 := by
    have hp2 : (2:ℝ)≤p := by exact_mod_cast (mem_filter.mp (hS hp)).2.two_le
    exact (hz p hp).trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have hne (p : ℕ) (hp : p∈S) : 1-z p≠0 := by
    intro he
    have he' : z p=1 := (sub_eq_zero.mp he).symm
    have hh := hhalf p hp
    rw [he',norm_one] at hh
    norm_num at hh
  have hlog : Real.log ‖mrtCharacterPrimeEuler χ t S‖ =
      ∑ p ∈ S, Real.log ‖(1-z p)⁻¹‖ := by
    unfold mrtCharacterPrimeEuler
    rw [norm_prod]
    exact Real.log_prod (fun p hp => norm_ne_zero_iff.mpr (inv_ne_zero (hne p hp)))
  have hsq : (∑ p ∈ S, ‖z p‖^2) ≤ 2 := by
    calc
      _ ≤ ∑ p ∈ S, 1/(p:ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        calc
          _ ≤ (1/(p:ℝ))^2 := pow_le_pow_left₀ (norm_nonneg _) (hz p hp) 2
          _ = _ := by rw [div_pow,one_pow]
      _ ≤ ∑ p ∈ primesUpTo N, 1/(p:ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)
      _ ≤ 2 := mrt_prime_inverse_square_sum N
  rw [hlog,Complex.re_sum]
  change |(∑ p ∈ S, Real.log ‖(1-z p)⁻¹‖)-(∑ p ∈ S, (z p).re)|≤2
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun p hp => mrt_local_euler_log_error (hhalf p hp))).trans hsq)

lemma mrt_character_prime_sum_ge_of_euler_log {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) (S : Finset ℕ)
    (hS : S⊆primesUpTo N) (K : ℝ)
    (hlower : -K≤Real.log ‖mrtCharacterPrimeEuler χ t S‖) :
    -K-2≤(∑ p ∈ S, characterTwist χ t p/(p:ℂ)).re := by
  have hh := (abs_le.mp (mrt_character_euler_log_error χ t N S hS)).2
  linarith

end TwoPointCorrelations

end OAI
end U34_22

section U34_23
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma minor_arc_nat_rational_block (S : Finset ℕ) (α : ℝ) (a : ℤ) (q : ℕ)
    (hq : 0 < q) (hcop : IsCoprime (q : ℤ) a) (V : ℝ) (hV : 0 ≤ V)
    (hwidth : ∀ m ∈ S, ∀ n ∈ S, |(m : ℝ) - n| ≤ (q : ℝ) / 2)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ S, minorArcGeometricBound V ((n : ℝ) * α)) ≤
      2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  let e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  have hb := minor_arc_rational_block (S.map e) α a (q : ℤ)
    (by exact_mod_cast hq) hcop V hV ?_ (by simpa using happrox)
  · simpa only [sum_map, e, Function.Embedding.coeFn_mk, Int.cast_natCast] using hb
  · intro m hm n hn
    obtain ⟨m', hm', rfl⟩ := mem_map.mp hm
    obtain ⟨n', hn', rfl⟩ := mem_map.mp hn
    simpa only [e, Function.Embedding.coeFn_mk, Int.cast_sub, Int.cast_natCast] using
      hwidth m' hm' n' hn'

theorem minor_arc_vinogradov (N q : ℕ) (α V : ℝ) (a : ℤ)
    (hq : 2 ≤ q) (hV : 0 ≤ V) (hcop : IsCoprime (q : ℤ) a)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ range N, minorArcGeometricBound V ((n : ℝ) * α)) ≤
      (3 * (N : ℝ) / q + 1) * (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  let L := q / 2
  let J := N / L + 1
  let S := fun j : ℕ => (range N).filter (fun n => n / L = j)
  have hL : 0 < L := Nat.div_pos hq (by norm_num)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hLq : (L : ℝ) ≤ (q : ℝ) / 2 := by
    exact Nat.cast_div_le
  have hblock (j : ℕ) : (∑ n ∈ S j, minorArcGeometricBound V ((n : ℝ) * α)) ≤
      2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    apply minor_arc_nat_rational_block (S j) α a q (by omega) hcop V hV ?_ happrox
    intro m hm n hn
    have hmj : m / L = j := (mem_filter.mp hm).2
    have hnj : n / L = j := (mem_filter.mp hn).2
    have hmlo : j * L ≤ m := by simpa only [hmj] using Nat.div_mul_le_self m L
    have hnlo : j * L ≤ n := by simpa only [hnj] using Nat.div_mul_le_self n L
    have hmhi : m < L * (j + 1) := by simpa only [hmj] using Nat.lt_mul_div_succ m hL
    have hnhi : n < L * (j + 1) := by simpa only [hnj] using Nat.lt_mul_div_succ n hL
    have hmi : (j : ℝ) * L ≤ m := by exact_mod_cast hmlo
    have hni : (j : ℝ) * L ≤ n := by exact_mod_cast hnlo
    have hma : (m : ℝ) < L * ((j : ℝ) + 1) := by exact_mod_cast hmhi
    have hna : (n : ℝ) < L * ((j : ℝ) + 1) := by exact_mod_cast hnhi
    apply (le_of_lt (abs_lt.mpr ⟨?_, ?_⟩)).trans hLq <;> nlinarith
  have hpart : (∑ n ∈ range N, minorArcGeometricBound V ((n : ℝ) * α)) =
      ∑ j ∈ range J, ∑ n ∈ S j, minorArcGeometricBound V ((n : ℝ) * α) := by
    symm
    apply sum_fiberwise_of_maps_to
    intro n hn
    apply mem_range.mpr
    have hle : n / L ≤ N / L := Nat.div_le_div_right (mem_range.mp hn).le
    omega
  have hqL : (q : ℝ) ≤ 3 * (L : ℝ) := by
    have hmod := Nat.mod_lt q (by norm_num : 0 < 2)
    have hid := Nat.mod_add_div q 2
    have hqq : q ≤ 3 * L := by dsimp [L] at *; omega
    exact_mod_cast hqq
  have hJ : (J : ℝ) ≤ 3 * (N : ℝ) / q + 1 := by
    have hquot : (N : ℝ) / L ≤ 3 * (N : ℝ) / q := by
      apply (div_le_div_iff₀ hLr hqr).mpr
      nlinarith [mul_le_mul_of_nonneg_left hqL (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    calc
      _ = ((N / L : ℕ) : ℝ) + 1 := by simp [J]
      _ ≤ (N : ℝ) / L + 1 := add_le_add Nat.cast_div_le le_rfl
      _ ≤ _ := by linarith
  have hconstant : 0 ≤ 2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    positivity
  rw [hpart]
  calc
    _ ≤ ∑ _j ∈ range J, (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
      sum_le_sum (fun j _ => hblock j)
    _ = (J : ℝ) * (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ hconstant

end TwoPointCorrelations

end OAI
end U34_23

section U34_24
namespace OAI

namespace TwoPointCorrelations

open Finset

noncomputable def minorArcBilinearWindow (P : Finset ℕ) (M H d : ℕ)
    (a c : ℕ → ℂ) (α : ℝ) (k : ℕ) : ℂ :=
  ∑ m ∈ range M, a m * ∑ p ∈ P,
    minorArcWindowTerm M (d * p) k H (c p) (α * p) m

lemma minor_arc_window_scalar (M A k H : ℕ) (z w : ℂ) (β : ℝ) (m : ℕ) :
    w * minorArcWindowTerm M A k H z β m =
      minorArcWindowTerm M A k H (z * w) β m := by
  unfold minorArcWindowTerm
  split_ifs <;> ring

lemma minor_arc_bilinear_dual (P : Finset ℕ) (X M H d : ℕ)
    (a c θ : ℕ → ℂ) (α : ℝ) :
    (∑ k ∈ range X, θ k * minorArcBilinearWindow P M H d a c α k) =
      ∑ m ∈ range M, a m * ∑ p ∈ P, ∑ k ∈ range X,
        minorArcWindowTerm M (d * p) k H (c p * θ k) (α * p) m := by
  unfold minorArcBilinearWindow
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro k _
  rw [← minor_arc_window_scalar]
  ring

theorem minor_arc_bilinear_fourth (P : Finset ℕ) (X M H d : ℕ) (hd : 0 < d)
    (hP : ∀ p ∈ P, 0 < p ∧ ∀ q ∈ P, q ≤ 2 * p)
    (a c : ℕ → ℂ) (ha : ∀ m ∈ range M, ‖a m‖ ≤ 1) (hc : ∀ p ∈ P, ‖c p‖ ≤ 1)
    (α V : ℝ) (hV : ∀ p ∈ P, (H : ℝ) / (d * p : ℕ) + 1 ≤ V) :
    (∑ k ∈ range X, ‖minorArcBilinearWindow P M H d a c α k‖) ^ 4 ≤
      (M : ℝ) ^ 3 * (X * (3 * H + 1) ^ 3 : ℕ) *
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
          minorArcGeometricBound V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄)) := by
  obtain ⟨θ, hθ, hdual⟩ := minor_arc_norm_sum_duality (range X)
    (minorArcBilinearWindow P M H d a c α)
  rw [hdual, minor_arc_bilinear_dual]
  have hholder := minor_arc_weighted_fourth (range M) a
    (fun m => ∑ p ∈ P, ∑ k ∈ range X,
      minorArcWindowTerm M (d * p) k H (c p * θ k) (α * p) m) ha
  simp only [card_range] at hholder
  apply hholder.trans
  have hfour := minor_arc_window_fourth P X M H d hd hP c θ hc
    (fun k => (hθ k).le) α V hV
  have hh := mul_le_mul_of_nonneg_left hfour (by positivity : 0 ≤ (M : ℝ) ^ 3)
  simpa only [mul_assoc] using hh

end TwoPointCorrelations

end OAI
end U34_24
