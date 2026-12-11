import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P012
import Conjectures.Erdos.EpsMrtShortExponential.P013

section U19_0
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem337

theorem goldbach_primePairs_lambdaSquared_bound (N P : ℕ)
    (hN : 2 ∣ N) (hP : Squarefree P) (w : ℕ → ℝ) (hw : w 1 = 1) :
    ((PrimePairSieve.primePairs N).card : ℝ) ≤
      ((N - 1 : ℕ) : ℝ) *
        (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared w d * goldbachSieveDensity N d) +
      (∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d| * goldbachSieveRootCount N d) +
      2 * P.primeFactors.card := by
  have hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < goldbachSieveDensity N p := by
    intro p hp _
    exact goldbachSieveDensity_prime_pos N p hp
  have hlt : ∀ p : ℕ, p.Prime → p ∣ P → goldbachSieveDensity N p < 1 := by
    intro p hp _
    exact goldbachSieveDensity_prime_lt_one N p hp (fun _ => hN)
  have hb := PrimePairSieve.primePairs_lambdaSquared_bound N P hP
    (goldbachSieveDensity N) (goldbachSieveDensity_isMultiplicative N)
    hpos hlt w hw
  have hcard : (Finset.Icc 1 (N - 1)).card = N - 1 := by simp
  rw [hcard] at hb
  refine hb.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  apply Finset.sum_le_sum
  intro d hd
  have hd0 : d ≠ 0 := by
    have hdiv := (Nat.mem_divisors.mp hd).1
    intro hzero
    subst d
    exact hP.ne_zero (by simpa using hdiv)
  let : NeZero d := ⟨hd0⟩
  exact mul_le_mul_of_nonneg_left (goldbach_polynomial_count_density_discrepancy N d)
    (abs_nonneg _)

end Problem337

end

end OAI
end U19_0

section U19_1
namespace OAI

namespace J970

section

open Filter
open scoped Topology ContDiff
namespace ErdosDivisibleInflection

open ErdosImplicitCurvature

noncomputable def planeEval (Q : Bivariate) (p : ℝ × ℝ) : ℝ := peval Q p.1 p.2

theorem contDiff_planeEval (Q : Bivariate) (n : ℕ∞ω) : ContDiff ℝ n (planeEval Q) := by
  unfold planeEval
  induction Q using MvPolynomial.induction_on with
  | C c => simpa [planeEval] using (contDiff_const (c := c) : ContDiff ℝ n (fun _ : ℝ × ℝ => c))
  | add P Q hP hQ =>
      simpa only [planeEval, peval_add] using hP.add hQ
  | mul_X P i hP =>
      fin_cases i
      · simpa [peval] using hP.mul contDiff_fst
      · simpa [peval] using hP.mul contDiff_snd

theorem fderiv_planeEval_inr (Q : Bivariate) (x y : ℝ) :
    fderiv ℝ (planeEval Q) (x,y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      (1 : ℝ →L[ℝ] ℝ).smulRight (peval (partialY Q) x y) := by
  have hF := ((contDiff_planeEval Q 1).differentiable (by norm_num) (x,y)).hasFDerivAt
  have hp : HasFDerivAt (fun t : ℝ => (x,t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) y := by
    have hlin : HasFDerivAt (ContinuousLinearMap.inr ℝ ℝ ℝ) (ContinuousLinearMap.inr ℝ ℝ ℝ) y :=
      (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
    simpa using hlin.const_add (x,0)
  have hc := hF.comp y hp
  have hy : HasDerivAt (fun t => peval Q x t) (peval (partialY Q) x y) y := by
    simpa using hasDerivAt_peval Q (fun _ => x) id 0 1 y (hasDerivAt_const y x) (hasDerivAt_id y)
  exact hc.unique hy.hasFDerivAt

theorem scalar_map_invertible (b : ℝ) (hb : b ≠ 0) :
    ((1 : ℝ →L[ℝ] ℝ).smulRight b).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := (1 : ℝ →L[ℝ] ℝ).smulRight b⁻¹)
  · ext
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hb]
  · ext
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hb]

end ErdosDivisibleInflection

end

section

open Set Filter
open scoped Topology
namespace ErdosLocalFiberGraphs
open ErdosImplicitCurvature ErdosDivisibleInflection ErdosCriticalGeometry

def boundedFiber (Q : Bivariate) (x L U : ℝ) : Set ℝ :=
  {y | y ∈ Icc L U ∧ peval Q x y = 0}

noncomputable def verticalPolynomial (Q : Bivariate) (x : ℝ) : Polynomial ℝ :=
  (nestedY ℝ Q).map (Polynomial.evalRingHom x)

theorem verticalPolynomial_eval (Q : Bivariate) (x y : ℝ) :
    (verticalPolynomial Q x).eval y = peval Q x y := by
  have hv : (fun i : Fin 2 => if i = 0 then x else y) = ![x,y] := by
    funext i
    fin_cases i <;> simp
  have h := eval_nestedY ℝ Q x y
  change (verticalPolynomial Q x).eval y = MvPolynomial.eval ![x,y] Q at h
  simpa only [peval,hv] using h

theorem boundedFiber_finite (Q : Bivariate) (x L U z : ℝ)
    (hz : peval Q x z ≠ 0) : (boundedFiber Q x L U).Finite := by
  have hp : verticalPolynomial Q x ≠ 0 := by
    intro he
    apply hz
    rw [← verticalPolynomial_eval, he, Polynomial.eval_zero]
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro y hy
  change (verticalPolynomial Q x).eval y = 0
  exact (verticalPolynomial_eval Q x y).trans hy.2

theorem boundedFiber_interior (Q : Bivariate) (x L U : ℝ)
    (hL : peval Q x L ≠ 0) (hU : peval Q x U ≠ 0) :
    boundedFiber Q x L U ⊆ Ioo L U := by
  intro y hy
  constructor
  · exact lt_of_le_of_ne hy.1.1 (fun he => hL (he ▸ hy.2))
  · exact lt_of_le_of_ne hy.1.2 (fun he => hU (he ▸ hy.2))

theorem compact_nonzero_eventually (Q : Bivariate) (x : ℝ) (K : Set ℝ)
    (hK : IsCompact K) (hne : ∀ y ∈ K, peval Q x y ≠ 0) :
    ∀ᶠ t in 𝓝 x, ∀ y ∈ K, peval Q t y ≠ 0 := by
  have ho : IsOpen {p : ℝ × ℝ | planeEval Q p ≠ 0} :=
    isOpen_ne.preimage (contDiff_planeEval Q 0).continuous
  obtain ⟨A,B,hA,_,hxA,hKB,hAB⟩ :=
    generalized_tube_lemma isCompact_singleton hK ho (by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      have ht' : t = x := ht
      subst t
      exact hne y hy)
  filter_upwards [hA.mem_nhds (hxA (mem_singleton x))] with t ht
  intro y hy
  exact hAB (a := (t,y)) ⟨ht,hKB hy⟩

end ErdosLocalFiberGraphs

end

section

open Filter
open scoped Topology ContDiff
namespace ErdosDivisibleInflection
open ErdosImplicitCurvature

theorem exists_local_real_graph (Q : Bivariate) (x y : ℝ)
    (hQ : peval Q x y = 0) (hQy : peval (partialY Q) x y ≠ 0) :
    ∃ (a b : ℝ) (f : ℝ → ℝ), a < x ∧ x < b ∧ f x = y ∧
      ContDiffOn ℝ 2 f (Set.Ioo a b) ∧
      (∀ t ∈ Set.Ioo a b, peval Q t (f t) = 0) ∧
      (∀ t ∈ Set.Ioo a b, peval (partialY Q) t (f t) ≠ 0) := by
  have hc : ContDiffAt ℝ 2 (planeEval Q) (x,y) := (contDiff_planeEval Q 2).contDiffAt
  have hi : (fderiv ℝ (planeEval Q) (x,y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [fderiv_planeEval_inr]
    exact scalar_map_invertible _ hQy
  let f := hc.implicitFunction (by norm_num) hi
  have hfx : f x = y := hc.implicitFunction_apply_self (by norm_num) hi
  have hcf : ContDiffAt ℝ 2 f x := hc.contDiffAt_implicitFunction (by norm_num) hi
  have hcurve : ∀ᶠ t in 𝓝 x, peval Q t (f t) = 0 := by
    have h := hc.eventually_apply_implicitFunction (by norm_num) hi
    exact h.mono fun t ht => ht.trans hQ
  have hpair : ContinuousAt (fun t : ℝ => (t,f t)) x :=
    continuousAt_id.prodMk hcf.continuousAt
  have hplane : ContinuousAt (planeEval (partialY Q)) (x,f x) :=
    (contDiff_planeEval (partialY Q) 0).continuous.continuousAt
  have hcy : ContinuousAt (fun t => peval (partialY Q) t (f t)) x := by
    change ContinuousAt (planeEval (partialY Q) ∘ (fun t : ℝ => (t,f t))) x
    exact ContinuousAt.comp (f := fun t : ℝ => (t,f t)) hplane hpair
  have hny : ∀ᶠ t in 𝓝 x, peval (partialY Q) t (f t) ≠ 0 := by
    apply hcy.eventually_ne
    rwa [hfx]
  obtain ⟨U,hU,hfU⟩ := hcf.contDiffOn (m := 2) le_rfl (by norm_num)
  have hN : U ∩ {t | peval Q t (f t) = 0} ∩ {t | peval (partialY Q) t (f t) ≠ 0} ∈ 𝓝 x :=
    inter_mem (inter_mem hU hcurve) hny
  obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp hN
  have hsub : Set.Ioo (x-eps) (x+eps) ⊆
      U ∩ {t | peval Q t (f t) = 0} ∩ {t | peval (partialY Q) t (f t) ≠ 0} := by
    simpa only [Real.ball_eq_Ioo] using hball
  refine ⟨x-eps,x+eps,f,by linarith,by linarith,hfx,hfU.mono ?_,?_,?_⟩
  · exact fun t ht => (hsub ht).1.1
  · exact fun t ht => (hsub ht).1.2
  · exact fun t ht => (hsub ht).2

end ErdosDivisibleInflection

end

end J970

end OAI
end U19_1

section U19_2
namespace OAI

namespace J970

section

namespace ErdosDivisibleInflection

theorem affine_of_second_derivative_zero (f : ℝ → ℝ) (a b x : ℝ)
    (hx : x ∈ Set.Ioo a b) (hf : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (h2 : ∀ t ∈ Set.Ioo a b, deriv (deriv f) t = 0) :
    ∃ A B : ℝ, ∀ t ∈ Set.Ioo a b, f t = A*t+B := by
  have hdf : ContDiffOn ℝ 1 (deriv f) (Set.Ioo a b) := hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdconst : Set.EqOn (deriv f) (fun _ => deriv f x) (Set.Ioo a b) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (g := fun _ : ℝ => deriv f x) isPreconnected_Ioo
      (hdf.differentiableOn (by norm_num)) (differentiableOn_const (deriv f x)) _ hx rfl
    intro t ht
    simpa only [deriv_const] using h2 t ht
  let A := deriv f x
  let B := f x-A*x
  have hAffine (t : ℝ) : HasDerivAt (fun t => A*t+B) A t := by
    simpa using ((hasDerivAt_id t).const_mul A).add_const B
  have he : Set.EqOn f (fun t => A*t+B) (Set.Ioo a b) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (g := fun t => A*t+B) isPreconnected_Ioo
      (hf.differentiableOn (by norm_num)) (fun t _ => (hAffine t).differentiableAt.differentiableWithinAt)
      _ hx _
    · intro t ht
      rw [(hAffine t).deriv]
      exact hdconst ht
    · dsimp [A,B]
      ring
  exact ⟨A,B,fun t ht => he ht⟩

end ErdosDivisibleInflection

end

end J970

end OAI
end U19_2

section U19_3
namespace OAI

namespace J970

section

namespace ErdosVarianceMoments
open scoped Classical

noncomputable def positionResidues (S : Finset ℕ) (p : ℕ) : Finset (ZMod p) := S.image (fun j : ℕ => (j : ZMod p))

noncomputable def forbiddenClasses (S : Finset ℕ) (p : ℕ) (u : (ZMod p)ˣ) (c : ZMod p) : Finset (ZMod p) :=
  S.image (fun j : ℕ => c-(u : ZMod p)*(j : ZMod p))

theorem affine_forbidden_injective (p : ℕ) (u : (ZMod p)ˣ) (c : ZMod p) :
    Function.Injective (fun x : ZMod p => c-(u : ZMod p)*x) := by
  intro x y h
  have hm : (u : ZMod p)*x = (u : ZMod p)*y := by linear_combination -h
  have hh := congrArg (fun z : ZMod p => (↑(u⁻¹) : ZMod p)*z) hm
  simpa only [← mul_assoc,u.inv_mul,one_mul] using hh

theorem forbiddenClasses_card (S : Finset ℕ) (p : ℕ) (u : (ZMod p)ˣ) (c : ZMod p) :
    (forbiddenClasses S p u c).card = (positionResidues S p).card := by
  have he : forbiddenClasses S p u c = (positionResidues S p).image (fun x => c-(u : ZMod p)*x) := by
    simp only [forbiddenClasses,positionResidues,Finset.image_image,Function.comp_def]
  rw [he,Finset.card_image_of_injective _ (affine_forbidden_injective p u c)]

theorem mem_forbiddenClasses (S : Finset ℕ) (p : ℕ) (u : (ZMod p)ˣ) (c x : ZMod p) :
    x ∈ forbiddenClasses S p u c ↔ ∃ j ∈ S,x+(u : ZMod p)*(j : ZMod p) = c := by
  simp only [forbiddenClasses,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨j,hj,by linear_combination -he⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨j,hj,by linear_combination -he⟩

theorem positionResidues_le_positions (S : Finset ℕ) (p : ℕ) : (positionResidues S p).card ≤ S.card :=
  Finset.card_image_le

theorem positionResidues_le_modulus (S : Finset ℕ) (p : ℕ) [NeZero p] : (positionResidues S p).card ≤ p := by
  have hh := Finset.card_le_univ (positionResidues S p)
  simpa only [ZMod.card] using hh

theorem forbiddenClasses_full_of_card (S : Finset ℕ) (p : ℕ) [NeZero p]
    (u : (ZMod p)ˣ) (c : ZMod p) (hfull : (positionResidues S p).card = p) :
    forbiddenClasses S p u c = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp only [Finset.card_univ,ZMod.card,forbiddenClasses_card,hfull]
  exact le_rfl

end ErdosVarianceMoments

end

section

namespace ErdosVarianceMoments
open scoped Classical
open scoped Classical

noncomputable def positionDensity (S : Finset ℕ) (p : ℕ) : ℝ :=
  ((positionResidues S p).card : ℝ)/(p : ℝ)

noncomputable def jointDensity (P S : Finset ℕ) : ℝ := ∏ p ∈ P,(1-positionDensity S p)

theorem positionDensity_bounds (S : Finset ℕ) (p : ℕ) [NeZero p] :
    0 ≤ positionDensity S p ∧ positionDensity S p ≤ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  refine ⟨by dsimp [positionDensity];positivity,?_⟩
  apply (div_le_one hp).mpr
  exact_mod_cast positionResidues_le_modulus S p

theorem positionDensity_le_two (S : Finset ℕ) (hS : S.card ≤ 2) (p : ℕ) [NeZero p] :
    positionDensity S p ≤ 2/(p : ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (positionResidues_le_positions S p).trans hS

theorem positionResidues_singleton (j p : ℕ) : (positionResidues {j} p).card = 1 := by
  simp only [positionResidues,Finset.image_singleton,Finset.card_singleton]

theorem positionResidues_pair (i j p : ℕ) :
    (positionResidues {i,j} p).card = if Nat.ModEq p i j then 1 else 2 := by
  by_cases h : Nat.ModEq p i j
  · have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    simp only [positionResidues,Finset.image_insert,Finset.image_singleton,he,Finset.insert_eq_of_mem
      (Finset.mem_singleton_self _),Finset.card_singleton,ite_eq_left h]
  · have he : (i : ZMod p) ≠ (j : ZMod p) := by
      intro he
      exact h ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
    have hnot : (i : ZMod p) ∉ ({(j : ZMod p)} : Finset (ZMod p)) := by
      simpa only [Finset.mem_singleton] using he
    simp only [positionResidues,Finset.image_insert,Finset.image_singleton,
      Finset.card_insert_of_notMem hnot,Finset.card_singleton,ite_eq_right h]

theorem jointDensity_singleton (P : Finset ℕ) (j : ℕ) :
    jointDensity P {j} = ErdosRandomVariance.sieveProduct P := by
  simp only [jointDensity,positionDensity,positionResidues_singleton,Nat.cast_one,ErdosRandomVariance.sieveProduct]

theorem jointDensity_pair (P : Finset ℕ) (i j : ℕ) :
    jointDensity P {i,j} = ErdosRandomVariance.pairKernel P i j := by
  apply Finset.prod_congr rfl
  intro p _hp
  by_cases h : Nat.ModEq p i j
  · simp only [positionDensity,positionResidues_pair,ite_eq_left h,Nat.cast_one,
      ErdosRandomVariance.congruenceIndicator]
    ring
  · simp only [positionDensity,positionResidues_pair,ite_eq_right h,Nat.cast_ofNat,
      ErdosRandomVariance.congruenceIndicator]
    ring

end ErdosVarianceMoments

end

end J970

end OAI
end U19_3

section U19_4
namespace OAI

namespace J970

section

namespace ErdosCriticalGeometry

open ErdosBivariateResultant

@[simp] theorem beval_nested (Q : MV ℂ) (x y : ℂ) :
    beval (nestedY ℂ Q) x y = MvPolynomial.eval ![x,y] Q := eval_nestedY ℂ Q x y

def intersectionPoints (Q G : MV ℂ) : Set (ℂ × ℂ) :=
  {p | MvPolynomial.eval ![p.1,p.2] Q = 0 ∧ MvPolynomial.eval ![p.1,p.2] G = 0}

def intersectionAbscissae (Q G : MV ℂ) : Set ℂ := Prod.fst '' intersectionPoints Q G

theorem intersectionPoints_eq_nested (Q G : MV ℂ) :
    intersectionPoints Q G = commonZeroSet (nestedY ℂ Q) (nestedY ℂ G) := by
  ext p
  simp only [intersectionPoints, commonZeroSet, Set.mem_ofPred_eq, beval_nested]

theorem nonlinear_fibers_nonzero (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree) :
    ∀ x : ℂ, specialize (nestedY ℂ Q) x ≠ 0 := by
  have hi : Irreducible (nestedY ℂ Q) := (MulEquiv.irreducible_iff (nestedY ℂ).toMulEquiv).mpr hQ
  exact primitive_specialize_ne_zero _ (hi.isPrimitive (nonlinear_nestedY_degree_pos Q hQ hdeg).ne')

theorem nonlinear_resultant_nonzero (Q G : MV ℂ) (hQ : Irreducible Q)
    (hdeg : 1 < Q.totalDegree) (hnd : ¬Q ∣ G) : xResultant (nestedY ℂ Q) (nestedY ℂ G) ≠ 0 := by
  have hi : Irreducible (nestedY ℂ Q) := (MulEquiv.irreducible_iff (nestedY ℂ).toMulEquiv).mpr hQ
  apply irreducible_resultant_ne_zero _ _ hi (nonlinear_nestedY_degree_pos Q hQ hdeg).ne'
  rintro ⟨H,hH⟩
  apply hnd
  refine ⟨(nestedY ℂ).symm H, ?_⟩
  apply (nestedY ℂ).injective
  simpa only [map_mul, AlgEquiv.apply_symm_apply] using hH

theorem mv_resultant_degree_le (Q G : MV ℂ) :
    (xResultant (nestedY ℂ Q) (nestedY ℂ G)).natDegree ≤ 2*Q.totalDegree*G.totalDegree := by
  have h := resultant_degree_from_coefficients (nestedY ℂ Q) (nestedY ℂ G)
    (nestedY ℂ Q).natDegree (nestedY ℂ G).natDegree Q.totalDegree G.totalDegree
    (nestedY_coefficient_degree_le ℂ Q) (nestedY_coefficient_degree_le ℂ G)
  change (xResultant (nestedY ℂ Q) (nestedY ℂ G)).natDegree ≤ _ at h
  calc
    _ ≤ _ := h
    _ ≤ Q.totalDegree*G.totalDegree+G.totalDegree*Q.totalDegree := Nat.add_le_add
      (Nat.mul_le_mul_right _ (nestedY_degree_le ℂ Q))
      (Nat.mul_le_mul_right _ (nestedY_degree_le ℂ G))
    _ = _ := by ring

theorem irreducible_intersection_bound (Q G : MV ℂ) (hQ : Irreducible Q)
    (hdeg : 1 < Q.totalDegree) (hnd : ¬Q ∣ G) :
    (intersectionPoints Q G).Finite ∧
      (intersectionPoints Q G).ncard ≤ 2*Q.totalDegree^2*G.totalDegree := by
  rw [intersectionPoints_eq_nested]
  obtain ⟨hfin,hcard⟩ := common_zero_finite_count (nestedY ℂ Q) (nestedY ℂ G)
    (nonlinear_resultant_nonzero Q G hQ hdeg hnd) (nonlinear_fibers_nonzero Q hQ hdeg)
  refine ⟨hfin, hcard.trans ?_⟩
  calc
    _ ≤ (2*Q.totalDegree*G.totalDegree)*Q.totalDegree :=
      Nat.mul_le_mul (mv_resultant_degree_le Q G) (nestedY_degree_le ℂ Q)
    _ = _ := by ring

theorem irreducible_abscissa_bound (Q G : MV ℂ) (hQ : Irreducible Q)
    (hdeg : 1 < Q.totalDegree) (hnd : ¬Q ∣ G) :
    (intersectionAbscissae Q G).Finite ∧
      (intersectionAbscissae Q G).ncard ≤ 2*Q.totalDegree*G.totalDegree := by
  have hR := nonlinear_resultant_nonzero Q G hQ hdeg hnd
  have hF := nonlinear_fibers_nonzero Q hQ hdeg
  have hsub : intersectionAbscissae Q G ⊆
      (resultantRoots (nestedY ℂ Q) (nestedY ℂ G) : Set ℂ) := by
    rintro x ⟨p,hp,rfl⟩
    apply (mem_resultantRoots _ _ hR p.1).mpr
    apply common_zero_resultant_zero_of_fiber _ _ p.1 p.2 (hF p.1)
    · simpa only [beval_nested] using hp.1
    · simpa only [beval_nested] using hp.2
  have hfinite := (Finset.finite_toSet (resultantRoots (nestedY ℂ Q) (nestedY ℂ G))).subset hsub
  refine ⟨hfinite, ?_⟩
  calc
    _ ≤ (resultantRoots (nestedY ℂ Q) (nestedY ℂ G) : Set ℂ).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (resultantRoots (nestedY ℂ Q) (nestedY ℂ G)).card := Set.ncard_coe_finset _
    _ ≤ _ := (resultantRoots_card_le _ _).trans (mv_resultant_degree_le Q G)

end ErdosCriticalGeometry

end

section

namespace ErdosDivisibleInflection

open ErdosCriticalGeometry

noncomputable def affineLine (A B : ℂ) : MV ℂ :=
  MvPolynomial.X 1-(MvPolynomial.C A*MvPolynomial.X 0+MvPolynomial.C B)

noncomputable def affineInner (A B : ℂ) : Polynomial ℂ :=
  Polynomial.C A*Polynomial.X+Polynomial.C B

theorem nested_affineLine (A B : ℂ) :
    nestedY ℂ (affineLine A B) = Polynomial.X-Polynomial.C (affineInner A B) := by
  simp [affineLine,affineInner,map_sub,map_add,map_mul]

theorem eval_affine_substitution (P : Nested ℂ) (A B x : ℂ) :
    (P.eval (affineInner A B)).eval x =
      ErdosBivariateResultant.beval P x (A*x+B) := by
  have h := Polynomial.eval₂_at_apply (p := P) (Polynomial.evalRingHom x) (affineInner A B)
  rw [← Polynomial.eval_map] at h
  simpa [affineInner,ErdosBivariateResultant.beval_eq_specialize,
    ErdosBivariateResultant.specialize] using h.symm

theorem affine_interval_factor (Q : MV ℂ) (A B : ℂ) (a b : ℝ) (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b,
      MvPolynomial.eval ![(t : ℂ),A*(t : ℂ)+B] Q = 0) : affineLine A B ∣ Q := by
  let P := nestedY ℂ Q
  let R := P.eval (affineInner A B)
  have hz (t : ℝ) (ht : t ∈ Set.Ioo a b) : R.eval (t : ℂ) = 0 := by
    rw [show R = P.eval (affineInner A B) from rfl, eval_affine_substitution]
    exact (beval_nested Q (t : ℂ) (A*(t : ℂ)+B)).trans (hzero t ht)
  have hR : R = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.Ioo_infinite hab).image Complex.ofReal_injective.injOn).mono
    rintro z ⟨t,ht,rfl⟩
    exact hz t ht
  have hdiv : Polynomial.X-Polynomial.C (affineInner A B) ∣ P := Polynomial.dvd_iff_isRoot.mpr hR
  obtain ⟨H,hH⟩ := hdiv
  refine ⟨(nestedY ℂ).symm H, ?_⟩
  apply (nestedY ℂ).injective
  simpa only [map_mul,AlgEquiv.apply_symm_apply,nested_affineLine] using hH

theorem affineLine_not_unit (A B : ℂ) : ¬IsUnit (affineLine A B) := by
  intro h
  have hmap := h.map (nestedY ℂ).toRingHom
  change IsUnit (nestedY ℂ (affineLine A B)) at hmap
  rw [nested_affineLine] at hmap
  exact Polynomial.not_isUnit_X_sub_C _ hmap

theorem affineLine_degree_le (A B : ℂ) : (affineLine A B).totalDegree ≤ 1 := by
  have he : affineLine A B = MvPolynomial.X 1 +
      MvPolynomial.C (-A)*MvPolynomial.X 0+MvPolynomial.C (-B) := by
    simp only [affineLine,map_neg]
    ring
  rw [he]
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simp
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · simp

theorem no_affine_interval (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree)
    (A B : ℂ) (a b : ℝ) (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b,
      MvPolynomial.eval ![(t : ℂ),A*(t : ℂ)+B] Q = 0) : False := by
  obtain ⟨H,hH⟩ := affine_interval_factor Q A B a b hab hzero
  have hunit : IsUnit H := (hQ.2 hH).resolve_left (affineLine_not_unit A B)
  have hD : H.totalDegree = 0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hunit).2
  have hle : Q.totalDegree ≤ 1 := by
    rw [hH]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hD,add_zero]; exact affineLine_degree_le A B)
  omega

end ErdosDivisibleInflection

end

section

namespace ErdosCriticalGeometry

noncomputable def criticalPoints (Q : MV ℂ) : Set (ℂ × ℂ) :=
  intersectionPoints Q (MvPolynomial.pderiv 0 Q) ∪ intersectionPoints Q (MvPolynomial.pderiv 1 Q)

noncomputable def criticalAbscissae (Q : MV ℂ) : Set ℂ := Prod.fst '' criticalPoints Q

theorem mem_criticalPoints (Q : MV ℂ) (p : ℂ × ℂ) : p ∈ criticalPoints Q ↔
    MvPolynomial.eval ![p.1,p.2] Q = 0 ∧
      (MvPolynomial.eval ![p.1,p.2] (MvPolynomial.pderiv 0 Q) = 0 ∨
       MvPolynomial.eval ![p.1,p.2] (MvPolynomial.pderiv 1 Q) = 0) := by
  constructor
  · rintro (h | h)
    · exact ⟨h.1, Or.inl h.2⟩
    · exact ⟨h.1, Or.inr h.2⟩
  · rintro ⟨h, h' | h'⟩
    · exact Or.inl ⟨h,h'⟩
    · exact Or.inr ⟨h,h'⟩

theorem partial_intersection_bound (Q : MV ℂ) (hQ : Irreducible Q)
    (hdeg : 1 < Q.totalDegree) (i : Fin 2) :
    (intersectionPoints Q (MvPolynomial.pderiv i Q)).Finite ∧
      (intersectionPoints Q (MvPolynomial.pderiv i Q)).ncard ≤ 2*Q.totalDegree^3 := by
  obtain ⟨hfin,hcard⟩ := irreducible_intersection_bound Q (MvPolynomial.pderiv i Q)
    hQ hdeg (nonlinear_partial_not_dvd Q hQ hdeg i)
  refine ⟨hfin,hcard.trans ?_⟩
  calc
    _ ≤ (2*Q.totalDegree^2)*Q.totalDegree := Nat.mul_le_mul_left _
      ((partial_totalDegree_le ℂ Q i).trans (Nat.sub_le _ _))
    _ = _ := by ring

theorem partial_abscissa_bound (Q : MV ℂ) (hQ : Irreducible Q)
    (hdeg : 1 < Q.totalDegree) (i : Fin 2) :
    (intersectionAbscissae Q (MvPolynomial.pderiv i Q)).Finite ∧
      (intersectionAbscissae Q (MvPolynomial.pderiv i Q)).ncard ≤ 2*Q.totalDegree^2 := by
  obtain ⟨hfin,hcard⟩ := irreducible_abscissa_bound Q (MvPolynomial.pderiv i Q)
    hQ hdeg (nonlinear_partial_not_dvd Q hQ hdeg i)
  refine ⟨hfin,hcard.trans ?_⟩
  calc
    _ ≤ (2*Q.totalDegree)*Q.totalDegree := Nat.mul_le_mul_left _
      ((partial_totalDegree_le ℂ Q i).trans (Nat.sub_le _ _))
    _ = _ := by ring

theorem critical_points_bound (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree) :
    (criticalPoints Q).Finite ∧ (criticalPoints Q).ncard ≤ 4*Q.totalDegree^3 := by
  obtain ⟨h0,c0⟩ := partial_intersection_bound Q hQ hdeg 0
  obtain ⟨h1,c1⟩ := partial_intersection_bound Q hQ hdeg 1
  refine ⟨h0.union h1, ?_⟩
  have h := Set.ncard_union_le (intersectionPoints Q (MvPolynomial.pderiv 0 Q))
    (intersectionPoints Q (MvPolynomial.pderiv 1 Q))
  change (criticalPoints Q).ncard ≤ _ at h
  omega

theorem critical_abscissae_bound (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree) :
    (criticalAbscissae Q).Finite ∧ (criticalAbscissae Q).ncard ≤ 4*Q.totalDegree^2 := by
  obtain ⟨h0,c0⟩ := partial_abscissa_bound Q hQ hdeg 0
  obtain ⟨h1,c1⟩ := partial_abscissa_bound Q hQ hdeg 1
  have he : criticalAbscissae Q = intersectionAbscissae Q (MvPolynomial.pderiv 0 Q) ∪
      intersectionAbscissae Q (MvPolynomial.pderiv 1 Q) := Set.image_union _ _ _
  rw [he]
  refine ⟨h0.union h1, ?_⟩
  have h := Set.ncard_union_le (intersectionAbscissae Q (MvPolynomial.pderiv 0 Q))
    (intersectionAbscissae Q (MvPolynomial.pderiv 1 Q))
  omega

end ErdosCriticalGeometry

end

section

namespace ErdosCriticalGeometry

noncomputable def inflection (Q : MV ℂ) : MV ℂ :=
  MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 Q)*(MvPolynomial.pderiv 1 Q)^2 +
    MvPolynomial.C (-2 : ℂ)*MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 Q)*
      MvPolynomial.pderiv 0 Q*MvPolynomial.pderiv 1 Q +
    MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 Q)*(MvPolynomial.pderiv 0 Q)^2

theorem inflection_degree_le (Q : MV ℂ) : (inflection Q).totalDegree ≤ 3*Q.totalDegree := by
  have h1 (i : Fin 2) : (MvPolynomial.pderiv i Q).totalDegree ≤ Q.totalDegree :=
    (partial_totalDegree_le ℂ Q i).trans (Nat.sub_le _ _)
  have h2 (i j : Fin 2) : (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q)).totalDegree ≤ Q.totalDegree :=
    ((partial_totalDegree_le ℂ _ i).trans (Nat.sub_le _ _)).trans (h1 j)
  have hp (i : Fin 2) : ((MvPolynomial.pderiv i Q)^2).totalDegree ≤ 2*Q.totalDegree :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h1 i))
  have ha : (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 Q)*(MvPolynomial.pderiv 1 Q)^2).totalDegree ≤
      3*Q.totalDegree := (MvPolynomial.totalDegree_mul _ _).trans (by linarith [h2 0 0,hp 1])
  have hb : (MvPolynomial.C (-2 : ℂ)*MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 Q)*
      MvPolynomial.pderiv 0 Q*MvPolynomial.pderiv 1 Q).totalDegree ≤ 3*Q.totalDegree := by
    have hA := MvPolynomial.totalDegree_mul (MvPolynomial.C (-2 : ℂ)) (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 Q))
    have hB := MvPolynomial.totalDegree_mul (MvPolynomial.C (-2 : ℂ)*MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 Q)) (MvPolynomial.pderiv 0 Q)
    have hC := MvPolynomial.totalDegree_mul (MvPolynomial.C (-2 : ℂ)*MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 Q)*MvPolynomial.pderiv 0 Q) (MvPolynomial.pderiv 1 Q)
    simp only [MvPolynomial.totalDegree_C, zero_add] at hA
    linarith [h2 0 1,h1 0,h1 1]
  have hc : (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 Q)*(MvPolynomial.pderiv 0 Q)^2).totalDegree ≤
      3*Q.totalDegree := (MvPolynomial.totalDegree_mul _ _).trans (by linarith [h2 1 1,hp 0])
  unfold inflection
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ha hb)) hc)

theorem inflection_intersection_bounds (Q : MV ℂ) (hQ : Irreducible Q)
    (hdeg : 1 < Q.totalDegree) (hnd : ¬Q ∣ inflection Q) :
    (intersectionPoints Q (inflection Q)).Finite ∧
      (intersectionPoints Q (inflection Q)).ncard ≤ 6*Q.totalDegree^3 ∧
      (intersectionAbscissae Q (inflection Q)).Finite ∧
      (intersectionAbscissae Q (inflection Q)).ncard ≤ 6*Q.totalDegree^2 := by
  obtain ⟨hp,cp⟩ := irreducible_intersection_bound Q (inflection Q) hQ hdeg hnd
  obtain ⟨ha,ca⟩ := irreducible_abscissa_bound Q (inflection Q) hQ hdeg hnd
  refine ⟨hp,cp.trans ?_,ha,ca.trans ?_⟩
  · calc
      _ ≤ (2*Q.totalDegree^2)*(3*Q.totalDegree) := Nat.mul_le_mul_left _ (inflection_degree_le Q)
      _ = _ := by ring
  · calc
      _ ≤ (2*Q.totalDegree)*(3*Q.totalDegree) := Nat.mul_le_mul_left _ (inflection_degree_le Q)
      _ = _ := by ring

theorem inflection_zero_divisible (Q : MV ℂ) (h : inflection Q = 0) : Q ∣ inflection Q := by
  rw [h]
  exact dvd_zero Q

theorem inflection_dichotomy (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree) :
    Q ∣ inflection Q ∨
      ((intersectionPoints Q (inflection Q)).Finite ∧
      (intersectionPoints Q (inflection Q)).ncard ≤ 6*Q.totalDegree^3 ∧
      (intersectionAbscissae Q (inflection Q)).Finite ∧
      (intersectionAbscissae Q (inflection Q)).ncard ≤ 6*Q.totalDegree^2) := by
  by_cases h : Q ∣ inflection Q
  · exact Or.inl h
  · exact Or.inr (inflection_intersection_bounds Q hQ hdeg h)

noncomputable def exceptionalPoints (Q : MV ℂ) : Set (ℂ × ℂ) := criticalPoints Q ∪ intersectionPoints Q (inflection Q)

noncomputable def exceptionalAbscissae (Q : MV ℂ) : Set ℂ := Prod.fst '' exceptionalPoints Q

theorem exceptional_points_bound (Q : MV ℂ) (hQ : Irreducible Q)
    (hdeg : 1 < Q.totalDegree) (hnd : ¬Q ∣ inflection Q) :
    (exceptionalPoints Q).Finite ∧ (exceptionalPoints Q).ncard ≤ 10*Q.totalDegree^3 := by
  obtain ⟨hc,cc⟩ := critical_points_bound Q hQ hdeg
  obtain ⟨hi,ci,_,_⟩ := inflection_intersection_bounds Q hQ hdeg hnd
  refine ⟨hc.union hi, ?_⟩
  have h := Set.ncard_union_le (criticalPoints Q) (intersectionPoints Q (inflection Q))
  change (exceptionalPoints Q).ncard ≤ _ at h
  omega

theorem exceptional_abscissae_bound (Q : MV ℂ) (hQ : Irreducible Q)
    (hdeg : 1 < Q.totalDegree) (hnd : ¬Q ∣ inflection Q) :
    (exceptionalAbscissae Q).Finite ∧ (exceptionalAbscissae Q).ncard ≤ 10*Q.totalDegree^2 := by
  obtain ⟨hc,cc⟩ := critical_abscissae_bound Q hQ hdeg
  obtain ⟨_,_,hi,ci⟩ := inflection_intersection_bounds Q hQ hdeg hnd
  have he : exceptionalAbscissae Q = criticalAbscissae Q ∪ intersectionAbscissae Q (inflection Q) :=
    Set.image_union _ _ _
  rw [he]
  refine ⟨hc.union hi, ?_⟩
  have h := Set.ncard_union_le (criticalAbscissae Q) (intersectionAbscissae Q (inflection Q))
  omega

end ErdosCriticalGeometry

end

section

namespace ErdosCriticalGeometry

noncomputable def complexify (Q : MV ℝ) : MV ℂ := MvPolynomial.map (algebraMap ℝ ℂ) Q

theorem complexify_totalDegree (Q : MV ℝ) : (complexify Q).totalDegree = Q.totalDegree := by
  unfold complexify MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective Q (show Function.Injective (algebraMap ℝ ℂ) from
    Complex.ofReal_injective)]

theorem complexify_partial (Q : MV ℝ) (i : Fin 2) :
    complexify (MvPolynomial.pderiv i Q) = MvPolynomial.pderiv i (complexify Q) :=
  MvPolynomial.pderiv_map.symm

theorem complexify_eval (Q : MV ℝ) (x y : ℝ) :
    MvPolynomial.eval ![(x : ℂ),(y : ℂ)] (complexify Q) = (MvPolynomial.eval ![x,y] Q : ℂ) := by
  have he : (algebraMap ℝ ℂ) ∘ (![x,y] : Fin 2 → ℝ) = ![(x : ℂ),(y : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  have h := MvPolynomial.map_eval (algebraMap ℝ ℂ) ![x,y] Q
  rw [he] at h
  exact h.symm

def realCriticalPoints (Q : MV ℝ) : Set (ℝ × ℝ) :=
  {p | MvPolynomial.eval ![p.1,p.2] Q = 0 ∧
    (MvPolynomial.eval ![p.1,p.2] (MvPolynomial.pderiv 0 Q) = 0 ∨
     MvPolynomial.eval ![p.1,p.2] (MvPolynomial.pderiv 1 Q) = 0)}

def realCriticalAbscissae (Q : MV ℝ) : Set ℝ := Prod.fst '' realCriticalPoints Q

def complexPoint (p : ℝ × ℝ) : ℂ × ℂ := ((p.1 : ℂ),(p.2 : ℂ))

theorem complexPoint_injective : Function.Injective complexPoint := by
  intro p q h
  apply Prod.ext
  · exact Complex.ofReal_injective (congrArg Prod.fst h)
  · exact Complex.ofReal_injective (congrArg Prod.snd h)

theorem real_critical_iff (Q : MV ℝ) (p : ℝ × ℝ) :
    complexPoint p ∈ criticalPoints (complexify Q) ↔ p ∈ realCriticalPoints Q := by
  rw [mem_criticalPoints]
  simp only [complexPoint, realCriticalPoints, Set.mem_ofPred_eq, ← complexify_partial,
    complexify_eval, Complex.ofReal_eq_zero]

theorem real_critical_points_bound (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) :
    (realCriticalPoints Q).Finite ∧ (realCriticalPoints Q).ncard ≤ 4*Q.totalDegree^3 := by
  have hd : 1 < (complexify Q).totalDegree := by rwa [complexify_totalDegree]
  obtain ⟨hfin,hcard⟩ := critical_points_bound (complexify Q) hQ hd
  have he : realCriticalPoints Q = complexPoint ⁻¹' criticalPoints (complexify Q) := by
    ext p
    exact (real_critical_iff Q p).symm
  have hrfin : (realCriticalPoints Q).Finite := by
    rw [he]
    exact hfin.preimage (fun _ _ _ _ h => complexPoint_injective h)
  refine ⟨hrfin, ?_⟩
  have hle := Set.ncard_le_ncard_of_injOn complexPoint
    (fun p hp => (real_critical_iff Q p).mpr hp) complexPoint_injective.injOn hfin
  apply hle.trans
  simpa only [complexify_totalDegree] using hcard

theorem real_critical_abscissae_bound (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) :
    (realCriticalAbscissae Q).Finite ∧ (realCriticalAbscissae Q).ncard ≤ 4*Q.totalDegree^2 := by
  have hd : 1 < (complexify Q).totalDegree := by rwa [complexify_totalDegree]
  obtain ⟨hfin,hcard⟩ := critical_abscissae_bound (complexify Q) hQ hd
  have hrfin := (real_critical_points_bound Q hQ hdeg).1.image Prod.fst
  refine ⟨hrfin, ?_⟩
  have hmap : ∀ x ∈ realCriticalAbscissae Q, (x : ℂ) ∈ criticalAbscissae (complexify Q) := by
    rintro x ⟨p,hp,he⟩
    exact ⟨complexPoint p,(real_critical_iff Q p).mpr hp,congrArg Complex.ofReal he⟩
  have hle := Set.ncard_le_ncard_of_injOn Complex.ofReal hmap Complex.ofReal_injective.injOn hfin
  apply hle.trans
  simpa only [complexify_totalDegree] using hcard

end ErdosCriticalGeometry

end

end J970

end OAI
end U19_4

section U19_5
namespace OAI

open scoped BigOperators

namespace TwoPointCorrelations

noncomputable def dilate (a : ℕ) (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  if a ∣ m then f (m / a) else 0

noncomputable def dilationLocal (a : ℕ) (f : ℕ → ℂ) (p k : ℕ) : ℂ :=
  if k < a.factorization p then 0 else f (p ^ (k - a.factorization p))

noncomputable def dilationB (a : ℕ) (f : ℕ → ℂ) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else dilationLocal a f p k

noncomputable def dilationC (_a : ℕ) (_f : ℕ → ℂ) (_p k : ℕ) : ℂ :=
  if k = 0 then 1 else 0

noncomputable def dilationComponent (a : ℕ) (f : ℕ → ℂ) (E : Finset ℕ) : ℕ → ℂ :=
  localComponent f (dilationB a f) (dilationC a f) a.primeFactors E

theorem dilationLocal_eq_sub (a : ℕ) (f : ℕ → ℂ) {p : ℕ}
    (hp : p ∈ a.primeFactors) (k : ℕ) :
    dilationLocal a f p k = dilationB a f p k - dilationC a f p k := by
  have hpos : 0 < a.factorization p := by
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  by_cases hk : k = 0
  · subst k
    simp [dilationLocal, dilationB, dilationC, hpos]
  · simp [dilationB, dilationC, hk]

theorem dilate_eq_local_product (a : ℕ) (f : ℕ → ℂ)
    (ha : 0 < a) (hf : Multiplicative f) (h1 : f 1 = 1)
    {n : ℕ} (hn : 0 < n) :
    dilate a f n =
      (∏ p ∈ a.primeFactors, dilationLocal a f p (n.factorization p)) *
        ∏ p ∈ n.primeFactors \ a.primeFactors, f (p ^ n.factorization p) := by
  classical
  by_cases hd : a ∣ n
  · have hle : a.factorization ≤ n.factorization :=
      (Nat.factorization_le_iff_dvd ha.ne' hn.ne').mpr hd
    have hsupport : (n / a).factorization.support ⊆ a.primeFactors ∪ n.primeFactors := by
      intro p hp
      apply Finset.mem_union.mpr
      right
      change p ∈ n.factorization.support
      apply Finsupp.mem_support_iff.mpr
      have hp' := Finsupp.mem_support_iff.mp hp
      simp only [Nat.factorization_div hd, Finsupp.tsub_apply] at hp'
      omega
    have hprod := fromPrimePowers_reconstruct f hf h1
      (Nat.div_pos (Nat.le_of_dvd hn hd) ha)
    rw [dilate, ite_eq_left_iff.mpr (fun h => (h hd).elim), ← hprod]
    unfold fromPrimePowers
    rw [Finsupp.prod_of_support_subset _ hsupport _ (by intro p _; simp [h1])]
    rw [← Finset.union_sdiff_self_eq_union (s := a.primeFactors) (t := n.primeFactors),
      Finset.prod_union disjoint_sdiff_self_left.symm]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      simp [dilationLocal, Nat.not_lt.mpr (hle p), Nat.factorization_div hd,
        Finsupp.tsub_apply]
    · apply Finset.prod_congr rfl
      intro p hp
      have hp0 : a.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2
      simp [Nat.factorization_div hd, Finsupp.tsub_apply, hp0]
  · have hex : ∃ p, n.factorization p < a.factorization p := by
      by_contra! h
      apply hd
      exact (Nat.factorization_le_iff_dvd ha.ne' hn.ne').mp (Finsupp.le_def.mpr h)
    obtain ⟨p, hp⟩ := hex
    have hpP : p ∈ a.primeFactors := by
      change p ∈ a.factorization.support
      apply Finsupp.mem_support_iff.mpr
      omega
    simp only [dilate, hd, ite_false]
    rw [Finset.prod_eq_zero hpP (by simp [dilationLocal, hp])]
    simp

theorem dilate_eq_sum_components (a : ℕ) (f : ℕ → ℂ)
    (ha : 0 < a) (hf : Multiplicative f) (h1 : f 1 = 1)
    {n : ℕ} (hn : 0 < n) :
    dilate a f n = ∑ E ∈ a.primeFactors.powerset,
      (-1 : ℂ) ^ E.card * dilationComponent a f E n := by
  rw [dilate_eq_local_product a f ha hf h1 hn]
  rw [show (∏ p ∈ a.primeFactors, dilationLocal a f p (n.factorization p)) =
    ∏ p ∈ a.primeFactors, (dilationB a f p (n.factorization p) -
      dilationC a f p (n.factorization p)) from
    Finset.prod_congr rfl (fun p hp => dilationLocal_eq_sub a f hp _)]
  exact local_difference_expansion f (dilationB a f) (dilationC a f) a.primeFactors h1
    (by intro p; simp [dilationB]) (by intro p; simp [dilationC]) n

theorem dilationComponent_multiplicative (a : ℕ) (f : ℕ → ℂ) (E : Finset ℕ) :
    Multiplicative (dilationComponent a f E) :=
  localComponent_multiplicative _ _ _ _ _

@[simp] theorem dilationComponent_one (a : ℕ) (f : ℕ → ℂ) (E : Finset ℕ) :
    dilationComponent a f E 1 = 1 := by
  simp [dilationComponent, localComponent]

theorem dilationB_bound (a : ℕ) (f : ℕ → ℂ) (hf : OneBounded f)
    {p k : ℕ} (hp : p ∈ a.primeFactors) : ‖dilationB a f p k‖ ≤ 1 := by
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  unfold dilationB dilationLocal
  split_ifs
  · simp
  · simp
  · exact hf _ (pow_pos hpos _)

theorem dilationComponent_oneBounded (a : ℕ) (f : ℕ → ℂ) (E : Finset ℕ)
    (hf : OneBounded f) : OneBounded (dilationComponent a f E) := by
  apply localComponent_oneBounded _ _ _ _ _ hf
  · intro p k hp _
    exact dilationB_bound a f hf hp
  · intro p k _ hk
    simp [dilationC, Nat.ne_of_gt hk]

theorem dilationComponent_nonpretentious (a : ℕ) (f : ℕ → ℂ) (E : Finset ℕ)
    (hf : OneBounded f) (hfnp : UniformlyNonpretentious f) :
    UniformlyNonpretentious (dilationComponent a f E) := by
  apply localComponent_nonpretentious _ _ _ _ _ hfnp hf
  · intro p k hp _
    exact dilationB_bound a f hf hp
  · intro p k _ hk
    simp [dilationC, Nat.ne_of_gt hk]

theorem dilationComponent_prime_pow (a : ℕ) (f : ℕ → ℂ) (E : Finset ℕ)
    (h1 : f 1 = 1) {p : ℕ} (hp : p.Prime) (hpA : p ∉ a.primeFactors) (k : ℕ) :
    dilationComponent a f E (p ^ k) = f (p ^ k) := by
  unfold dilationComponent localComponent fromPrimePowers
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  · simp [hpA]
  · simp [hpA, h1]

end TwoPointCorrelations

end OAI
end U19_5

section U19_6
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical BigOperators

theorem mrt_summable_of_local_euler_bound (a : ℕ → ℝ)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (ha : ∀ n, 0 ≤ a n)
    (hmul : ∀ {m n}, m.Coprime n → a (m * n) = a m * a n)
    (hloc : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ => a (p ^ k)))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime →
      (∑' k : ℕ, a (p ^ k)) ≤ Real.exp (C * (p : ℝ) ^ (-(3 / 2 : ℝ)))) :
    Summable a ∧
      (∑' n : ℕ, a n) ≤ Real.exp (C * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hpseries : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    exact Real.summable_nat_rpow.mpr (by norm_num)
  have hprefix (N : ℕ) :
      (∑ n ∈ range N, a n) ≤ Real.exp (C * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have hlocnorm : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖a (p ^ k)‖) := by
      intro p hp
      simpa only [Real.norm_eq_abs, abs_of_nonneg (ha _)] using hloc p hp
    obtain ⟨_, hprod⟩ :=
      EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum ha1 hmul hlocnorm N
    have hi := hasSum_subtype_iff_indicator.mp hprod
    have hsum : (∑ n ∈ range N, a n) =
        ∑ n ∈ range N, (Nat.smoothNumbers N).indicator a n := by
      apply sum_congr rfl
      intro n hn
      by_cases hn0 : n = 0
      · simp [hn0, ha0, Set.indicator_apply]
      · exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt
          (Nat.pos_of_ne_zero hn0) (mem_range.mp hn)) a).symm
    rw [hsum]
    calc
      _ ≤ ∏ p ∈ N.primesBelow, ∑' k : ℕ, a (p ^ k) := by
        rw [← hi.tsum_eq]
        apply hi.summable.sum_le_tsum
        intro n _
        exact Set.indicator_nonneg (fun n _ => ha n) n
      _ ≤ ∏ p ∈ N.primesBelow, Real.exp (C * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        apply prod_le_prod₀
        · intro p _
          exact tsum_nonneg (fun _ => ha _)
        · intro p hp
          exact hbound p (Nat.prime_of_mem_primesBelow hp)
      _ = Real.exp (C * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [mul_sum, Real.exp_sum]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hC
        exact hpseries.sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨summable_of_sum_range_le ha hprefix, Real.tsum_le_of_sum_range_le ha hprefix⟩

end TwoPointCorrelations

end OAI
end U19_6

section U19_7
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem halasz_hyperbola_rows (F : ℕ → ℕ → ℂ) (N : ℕ) :
    (∑ p ∈ halaszHyperbola N, F p.1 p.2) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), F d m := by
  classical
  simp only [halaszHyperbola, sum_filter, Finset.product_eq_sprod]
  rw [sum_product (Icc 1 N) (Icc 1 N)
    (fun p : ℕ × ℕ => if p.1 * p.2 ≤ N then F p.1 p.2 else 0)]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter]
  apply sum_congr ?_ (fun _ _ => rfl)
  ext m
  have hdpos := (mem_Icc.mp hd).1
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hm, _⟩, hprod⟩
    refine ⟨hm, (Nat.le_div_iff_mul_le hdpos).mpr ?_⟩
    simpa only [Nat.mul_comm] using hprod
  · rintro ⟨hm, hquot⟩
    refine ⟨⟨hm, hquot.trans (Nat.div_le_self N d)⟩, ?_⟩
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hdpos).mp hquot

end TwoPointCorrelations

end OAI
end U19_7

section U19_8
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_sum_log_factorial (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

lemma halasz_sum_log_gap (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (Real.log (N : ℝ) - Real.log (n : ℝ))) ≤ N := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, halasz_sum_log_factorial]
  have hst := Stirling.le_log_factorial_stirling (Nat.ne_zero_of_lt hN)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  simp only [Nat.add_sub_cancel] at *
  linarith

lemma halasz_logarithmic_sum_error (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (hN : 1 ≤ N) :
    ‖(∑ n ∈ Icc 1 N, f n) * (Real.log (N : ℝ) : ℂ) -
      ∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)‖ ≤ (N : ℝ) := by
  let S := ∑ n ∈ Icc 1 N, f n
  let W := ∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)
  have he : S * (Real.log (N : ℝ) : ℂ) - W =
      ∑ n ∈ Icc 1 N, f n * ((Real.log (N : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) := by
    dsimp [S, W]
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum ?_).trans (halasz_sum_log_gap N hN)
  intro n hn
  have hn' := mem_Icc.mp hn
  have hlog : 0 ≤ Real.log (N : ℝ) - Real.log (n : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  exact mul_le_of_le_one_left hlog (hf n hn'.1)

theorem halasz_logarithmic_mean_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)‖ + N := by
  let S := ∑ n ∈ Icc 1 N, f n
  let W := ∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)
  have hgap := halasz_logarithmic_sum_error f hf N hN
  have hh := norm_add_le W (S * (Real.log (N : ℝ) : ℂ) - W)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hnorm : ‖S * (Real.log (N : ℝ) : ℂ)‖ = Real.log (N : ℝ) * ‖S‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogN, mul_comm]
  rw [add_sub_cancel, hnorm] at hh
  exact hh.trans (add_le_add le_rfl hgap)

end TwoPointCorrelations

end OAI
end U19_8

section U19_9
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma elementarySymmetric_crude {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (j : ℕ) :
    elementarySymmetric P a j ≤ ((P.card : ℝ) * Y) ^ j := by
  calc
    _ ≤ ∑ _S ∈ P.powersetCard j, Y ^ j := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
      have hh : (∏ i ∈ S, a i) ≤ ∏ _i ∈ S, Y := by
        exact prod_le_prod₀ (fun i hi => (ha i (hSP hi)).1)
          (fun i hi => (ha i (hSP hi)).2)
      simpa only [prod_const, hcard] using hh
    _ = (P.card.choose j : ℝ) * Y ^ j := by
      simp only [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (P.card : ℝ) ^ j * Y ^ j := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hY j)
      exact_mod_cast Nat.choose_le_pow P.card j
    _ = _ := (mul_pow _ _ _).symm

lemma truncatedElementary_crude {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (R : ℕ) :
    (∑ j ∈ range (R + 1), elementarySymmetric P a j) ≤
      (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  have hb : 1 ≤ (P.card : ℝ) * Y + 1 := by
    linarith [show 0 ≤ (P.card : ℝ) * Y by positivity]
  calc
    _ ≤ ∑ _j ∈ range (R + 1), ((P.card : ℝ) * Y + 1) ^ R := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ((P.card : ℝ) * Y) ^ j := elementarySymmetric_crude P a Y hY ha j
        _ ≤ ((P.card : ℝ) * Y + 1) ^ j := by gcongr; linarith
        _ ≤ ((P.card : ℝ) * Y + 1) ^ R :=
          pow_le_pow_right₀ hb (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]

lemma sieveIntersectionError_factor {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (C : ℝ) (N R : ℕ) :
    sieveIntersectionError P (fun S => C / N * ∏ i ∈ S, a i) R =
      C / N * ∑ j ∈ range (R + 1), elementarySymmetric P a j := by
  simp only [sieveIntersectionError, elementarySymmetric, mul_sum]

theorem sieveIntersectionError_crude {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y C : ℝ) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (N R : ℕ) :
    sieveIntersectionError P (fun S => C / N * ∏ i ∈ S, a i) R ≤
      C / N * (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  rw [sieveIntersectionError_factor]
  exact (mul_le_mul_of_nonneg_left (truncatedElementary_crude P a Y hY ha R)
    (div_nonneg hC (Nat.cast_nonneg N))).trans_eq (by ring)

end TwoPointCorrelations

end OAI
end U19_9

section U19_10
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def zeroResidueIndicator {D : ℕ} [NeZero D] (x : ZMod D) : ℝ :=
  if x = 0 then 1 else 0

def fourFormBad {D : ℕ} [NeZero D] (x : ZMod D × ZMod D × ZMod D) : Prop :=
  x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0 ∨ x.1 + x.2.1 - x.2.2 = 0

lemma fourFormBad_indicator {D : ℕ} [NeZero D] (x y z : ZMod D) :
    (if fourFormBad (x, y, z) then (1 : ℝ) else 0) =
      zeroResidueIndicator x + zeroResidueIndicator y + zeroResidueIndicator z +
      zeroResidueIndicator (x + y - z) -
      (zeroResidueIndicator x * zeroResidueIndicator y +
        zeroResidueIndicator x * zeroResidueIndicator z +
        zeroResidueIndicator x * zeroResidueIndicator (x + y - z) +
        zeroResidueIndicator y * zeroResidueIndicator z +
        zeroResidueIndicator y * zeroResidueIndicator (x + y - z) +
        zeroResidueIndicator z * zeroResidueIndicator (x + y - z)) +
      (zeroResidueIndicator x * zeroResidueIndicator y * zeroResidueIndicator z +
        zeroResidueIndicator x * zeroResidueIndicator y *
          zeroResidueIndicator (x + y - z) +
        zeroResidueIndicator x * zeroResidueIndicator z *
          zeroResidueIndicator (x + y - z) +
        zeroResidueIndicator y * zeroResidueIndicator z *
          zeroResidueIndicator (x + y - z)) -
      zeroResidueIndicator x * zeroResidueIndicator y * zeroResidueIndicator z *
        zeroResidueIndicator (x + y - z) := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
    by_cases hw : x + y - z = 0 <;>
    simp only [fourFormBad, zeroResidueIndicator, hx, hy, hz, hw,
      ite_true, ite_false, true_or, false_or, or_true, or_false] <;> norm_num <;> ring

private lemma add_zero_iff_right {D : ℕ} [NeZero D] (x y : ZMod D) :
    x + y = 0 ↔ y = -x := by
  constructor
  · intro h
    calc
      y = (x + y) - x := by ring
      _ = -x := by rw [h]; ring
  · intro h
    rw [h]
    ring

lemma fourFormBad_count (D : ℕ) [NeZero D] :
    (∑ x : ZMod D, ∑ y : ZMod D, ∑ z : ZMod D,
      if fourFormBad (x, y, z) then (1 : ℝ) else 0) =
        4 * (D : ℝ) ^ 2 - 6 * D + 3 := by
  simp only [fourFormBad_indicator, sum_add_distrib, sum_sub_distrib]
  simp [zeroResidueIndicator, mul_ite, sub_eq_zero, add_zero_iff_right, nsmul_eq_mul, ZMod.card]
  ring

lemma uniformResidueCube_probability {D : ℕ} [NeZero D]
    (E : (ZMod D × ZMod D × ZMod D) → Prop) :
    (uniformResidueCubeLaw D).probability E =
      (∑ x : ZMod D, ∑ y : ZMod D, ∑ z : ZMod D,
        if E (x, y, z) then (1 : ℝ) else 0) / (D : ℝ) ^ 3 := by
  unfold FiniteLaw.probability FiniteLaw.average uniformResidueCubeLaw
    FiniteLaw.product uniformZModLaw
  simp only [Fintype.sum_prod_type]
  simp_rw [← mul_assoc, ← mul_sum]
  ring

noncomputable def fourFormBadDensity (D : ℕ) [NeZero D] : ℝ :=
  (uniformResidueCubeLaw D).probability fourFormBad

theorem fourFormBadDensity_exact (D : ℕ) [NeZero D] :
    fourFormBadDensity D = (4 * (D : ℝ) ^ 2 - 6 * D + 3) / (D : ℝ) ^ 3 := by
  rw [fourFormBadDensity, uniformResidueCube_probability, fourFormBad_count]

lemma fourFormBadDensity_nonneg (D : ℕ) [NeZero D] : 0 ≤ fourFormBadDensity D :=
  (uniformResidueCubeLaw D).probability_nonneg fourFormBad

theorem fourFormBadDensity_bounds (D : ℕ) [NeZero D] :
    4 / (D : ℝ) - 6 / (D : ℝ) ^ 2 ≤ fourFormBadDensity D ∧
      fourFormBadDensity D ≤ 4 / (D : ℝ) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast NeZero.pos D
  rw [fourFormBadDensity_exact]
  constructor
  · apply (le_div_iff₀ (pow_pos hD 3)).mpr
    field_simp
    nlinarith
  · apply (div_le_iff₀ (pow_pos hD 3)).mpr
    field_simp
    nlinarith

theorem fourFormBadDensity_lt_one (D : ℕ) [NeZero D] (hD : 2 ≤ D) :
    fourFormBadDensity D < 1 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  rw [fourFormBadDensity_exact, div_lt_one (pow_pos hDr 3)]
  have hprod : 0 < ((D : ℝ) - 1) * (((D : ℝ) - 1) * ((D : ℝ) - 2) + 1) := by
    apply mul_pos (by linarith)
    have : 0 ≤ ((D : ℝ) - 1) * ((D : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  nlinarith

lemma oneFormBadDensity (D : ℕ) [NeZero D] :
    (uniformZModLaw D).probability (fun x => x = 0) = 1 / (D : ℝ) := by
  simp [FiniteLaw.probability, FiniteLaw.average, uniformZModLaw]

end TwoPointCorrelations

end OAI
end U19_10

section U19_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.probability_equiv {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (e : α ≃ β)
    (hweight : ∀ x, μ.weight x = ν.weight (e x)) (E : β → Prop) :
    μ.probability (fun x => E (e x)) = ν.probability E := by
  unfold FiniteLaw.probability FiniteLaw.average
  simp_rw [hweight]
  exact e.sum_comp (fun y => ν.weight y * if E y then 1 else 0)

noncomputable def sieveCubeCRT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) :
    (ZMod (∏ i, s i) × ZMod (∏ i, s i) × ZMod (∏ i, s i)) ≃
      (∀ i, ZMod (s i) × ZMod (s i) × ZMod (s i)) where
  toFun x i := (ZMod.prodEquivPi s hcop x.1 i,
    ZMod.prodEquivPi s hcop x.2.1 i, ZMod.prodEquivPi s hcop x.2.2 i)
  invFun y := ((ZMod.prodEquivPi s hcop).symm (fun i => (y i).1),
    (ZMod.prodEquivPi s hcop).symm (fun i => (y i).2.1),
    (ZMod.prodEquivPi s hcop).symm (fun i => (y i).2.2))
  left_inv x := by
    apply Prod.ext
    · exact (ZMod.prodEquivPi s hcop).symm_apply_apply x.1
    · apply Prod.ext
      · exact (ZMod.prodEquivPi s hcop).symm_apply_apply x.2.1
      · exact (ZMod.prodEquivPi s hcop).symm_apply_apply x.2.2
  right_inv y := by
    funext i
    apply Prod.ext
    · exact congrFun ((ZMod.prodEquivPi s hcop).apply_symm_apply (fun i => (y i).1)) i
    · apply Prod.ext
      · exact congrFun ((ZMod.prodEquivPi s hcop).apply_symm_apply (fun i => (y i).2.1)) i
      · exact congrFun ((ZMod.prodEquivPi s hcop).apply_symm_apply (fun i => (y i).2.2)) i

lemma uniformZModLaw_crt_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (x : ZMod (∏ i, s i)) :
    (uniformZModLaw (∏ i, s i)).weight x =
      (FiniteLaw.dependentIndependent (fun i => uniformZModLaw (s i))).weight
        (ZMod.prodEquivPi s hcop x) := by
  simp [uniformZModLaw, FiniteLaw.dependentIndependent, one_div,
    prod_inv_distrib, Nat.cast_prod]

lemma uniformCube_crt_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (x : ZMod (∏ i, s i) × ZMod (∏ i, s i) × ZMod (∏ i, s i)) :
    (uniformResidueCubeLaw (∏ i, s i)).weight x =
      (FiniteLaw.dependentIndependent (fun i => uniformResidueCubeLaw (s i))).weight
        (sieveCubeCRT s hcop x) := by
  simp only [uniformResidueCubeLaw, FiniteLaw.product, uniformZModLaw,
    FiniteLaw.dependentIndependent, prod_mul_distrib, one_div, prod_inv_distrib, Nat.cast_prod]

theorem sieveCRT_one_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i, ZMod (s i) → Prop) :
    (uniformZModLaw (∏ i, s i)).probability
      (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)) =
      ∏ i, (uniformZModLaw (s i)).probability (E i) := by
  calc
    _ = (FiniteLaw.dependentIndependent (fun i => uniformZModLaw (s i))).probability
        (fun x => ∀ i, E i (x i)) :=
      FiniteLaw.probability_equiv _ _ (ZMod.prodEquivPi s hcop).toEquiv
        (uniformZModLaw_crt_weight s hcop) (fun x => ∀ i, E i (x i))
    _ = _ := FiniteLaw.dependentIndependent_probability_all
      (fun i => uniformZModLaw (s i)) E

theorem sieveCRT_cube_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) :
    (uniformResidueCubeLaw (∏ i, s i)).probability
      (fun x => ∀ i, E i (sieveCubeCRT s hcop x i)) =
      ∏ i, (uniformResidueCubeLaw (s i)).probability (E i) := by
  calc
    _ = (FiniteLaw.dependentIndependent (fun i => uniformResidueCubeLaw (s i))).probability
        (fun x => ∀ i, E i (x i)) :=
      FiniteLaw.probability_equiv _ _ (sieveCubeCRT s hcop)
        (uniformCube_crt_weight s hcop) (fun x => ∀ i, E i (x i))
    _ = _ := FiniteLaw.dependentIndependent_probability_all
      (fun i => uniformResidueCubeLaw (s i)) E

end TwoPointCorrelations

end OAI
end U19_11

section U19_12
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def primeSmoothPart (P : Finset ℕ) (n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p => p ∈ P)).prod

noncomputable def primeRoughPart (P : Finset ℕ) (n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p => p ∉ P)).prod

lemma primeSmoothPart_mul_primeRoughPart (P : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    primeSmoothPart P n * primeRoughPart P n = n := by
  have he := List.prod_map_filter_mul_prod_map_filter_not
    (fun p : ℕ => p ∈ P) (fun p : ℕ => p) n.primeFactorsList
  simpa [primeSmoothPart, primeRoughPart, Nat.prod_primeFactorsList hn.ne'] using he

lemma primeSmoothPart_pos (P : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    0 < primeSmoothPart P n := by
  have he := primeSmoothPart_mul_primeRoughPart P n hn
  exact Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at he; omega)

lemma primeRoughPart_pos (P : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    0 < primeRoughPart P n := by
  have he := primeSmoothPart_mul_primeRoughPart P n hn
  exact Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at he; omega)

lemma primeSmoothPart_support (P : Finset ℕ) (n : ℕ) :
    (primeSmoothPart P n).primeFactors ⊆ P := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨r, hr, hpr⟩ := hprime.prime.dvd_prod_iff.mp hd
  obtain ⟨hrn, hrP⟩ := List.mem_filter.mp hr
  have hrprime := Nat.prime_of_mem_primeFactorsList hrn
  have he : p = r := ((Nat.dvd_prime hrprime).mp hpr).resolve_left hprime.ne_one
  exact he.symm ▸ (of_decide_eq_true hrP)

lemma primeRoughPart_coprime (q n : ℕ) (hq : 0 < q) :
    q.Coprime (primeRoughPart q.primeFactors n) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro p hp
  obtain ⟨hpn, hpq⟩ := List.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactorsList hpn
  apply Nat.Coprime.symm
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  exact (of_decide_eq_true hpq) (Nat.mem_primeFactors.mpr ⟨hprime, hd, hq.ne'⟩)

lemma coprime_of_primeFactors_subset {a q n : ℕ}
    (ha : 0 < a) (hs : a.primeFactors ⊆ q.primeFactors)
    (hqn : q.Coprime n) : a.Coprime n := by
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpn
  have hpq := Nat.dvd_of_mem_primeFactors (hs (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.ne'⟩))
  have hcp : p.Coprime n := hqn.of_dvd_left hpq
  exact False.elim ((hp.coprime_iff_not_dvd.mp hcp) hpn)

lemma primeSmoothPart_unique (q n a : ℕ) (hq : 0 < q) (hn : 0 < n)
    (ha : a ∣ n) (hs : a.primeFactors ⊆ q.primeFactors) (hc : q.Coprime (n / a)) :
    a = primeSmoothPart q.primeFactors n := by
  have hap : 0 < a := Nat.pos_of_dvd_of_pos ha hn
  have hsp := primeSmoothPart_pos q.primeFactors n hn
  have he := primeSmoothPart_mul_primeRoughPart q.primeFactors n hn
  have har := coprime_of_primeFactors_subset hap hs (primeRoughPart_coprime q n hq)
  have has : a ∣ primeSmoothPart q.primeFactors n := by
    exact har.dvd_of_dvd_mul_right (he.symm ▸ ha)
  have hsc := coprime_of_primeFactors_subset hsp
    (primeSmoothPart_support q.primeFactors n) hc
  have hsa : primeSmoothPart q.primeFactors n ∣ a := by
    apply hsc.dvd_of_dvd_mul_right
    rw [Nat.mul_div_cancel' ha]
    exact ⟨primeRoughPart q.primeFactors n, he.symm⟩
  exact Nat.dvd_antisymm has hsa

noncomputable def coprimeRestriction (q : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if q.Coprime n then f n else 0

lemma coprimeRestriction_oneBounded (q : ℕ) {f : ℕ → ℂ} (hf : OneBounded f) :
    OneBounded (coprimeRestriction q f) := by
  intro n hn
  unfold coprimeRestriction
  split_ifs
  · exact hf n hn
  · simp

lemma coprimeRestriction_multiplicative (q : ℕ) {f : ℕ → ℂ}
    (hf : Multiplicative f) : Multiplicative (coprimeRestriction q f) := by
  intro a b ha hb hab
  unfold coprimeRestriction
  by_cases hqa : q.Coprime a
  · by_cases hqb : q.Coprime b
    · rw [ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨hqa, hqb⟩),
        ite_eq_left hqa, ite_eq_left hqb]
      exact hf a b ha hb hab
    · have hn : ¬q.Coprime (a * b) := fun hc => hqb (Nat.coprime_mul_iff_right.mp hc).2
      rw [ite_eq_right hn, ite_eq_left hqa, ite_eq_right hqb, mul_zero]
  · have hn : ¬q.Coprime (a * b) := fun hc => hqa (Nat.coprime_mul_iff_right.mp hc).1
    rw [ite_eq_right hn, ite_eq_right hqa, zero_mul]

lemma coprimeRestriction_prime (q : ℕ) (hq : 0 < q) (f : ℕ → ℂ)
    {p : ℕ} (hp : p.Prime) (hpq : p ∉ q.primeFactors) :
    coprimeRestriction q f p = f p := by
  apply ite_eq_left
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  exact hpq (Nat.mem_primeFactors.mpr ⟨hp, hd, hq.ne'⟩)

theorem multiplicative_dilation_smooth_sum {f : ℕ → ℂ} (hf : Multiplicative f)
    (q n : ℕ) (hq : 0 < q) (hn : 0 < n) :
    f (q * n) = ∑ a ∈ n.divisors.filter (fun a => a.primeFactors ⊆ q.primeFactors),
      f (q * a) * coprimeRestriction q f (n / a) := by
  let s := primeSmoothPart q.primeFactors n
  let r := primeRoughPart q.primeFactors n
  have hs : 0 < s := primeSmoothPart_pos _ _ hn
  have hr : 0 < r := primeRoughPart_pos _ _ hn
  have he : s * r = n := primeSmoothPart_mul_primeRoughPart _ _ hn
  have hqr : q.Coprime r := primeRoughPart_coprime q n hq
  have hsr := coprime_of_primeFactors_subset hs (primeSmoothPart_support _ _) hqr
  have hdiv : s ∣ n := ⟨r, he.symm⟩
  have hmem : s ∈ n.divisors.filter (fun a => a.primeFactors ⊆ q.primeFactors) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hn.ne'⟩, primeSmoothPart_support _ _⟩
  rw [sum_eq_single s]
  · rw [show n / s = r by rw [← he, Nat.mul_div_cancel_left _ hs]]
    rw [coprimeRestriction, ite_eq_left hqr, ← hf (q * s) r (Nat.mul_pos hq hs) hr
      (hqr.mul_left hsr)]
    congr 1
    rw [mul_assoc, he]
  · intro a ha hne
    unfold coprimeRestriction
    by_cases hc : q.Coprime (n / a)
    · have ha' := mem_filter.mp ha
      exact False.elim (hne (primeSmoothPart_unique q n a hq hn
        (Nat.mem_divisors.mp ha'.1).1 ha'.2 hc))
    · rw [ite_eq_right hc, mul_zero]
  · exact fun h => False.elim (h hmem)

end TwoPointCorrelations

end OAI
end U19_12

section U19_13
namespace OAI

namespace TwoPointCorrelations

noncomputable def halaszDyadicCutoffDegree (L : ℝ) : ℕ := ⌈2*L/Real.log 2⌉₊+1

lemma halasz_dyadic_cutoff_bounds {L : ℝ} (hL : 100≤ L) :
    let K := halaszDyadicCutoffDegree L
    1≤2^K-1 ∧ (K:ℝ)*Real.log 2≤(100/49:ℝ)*L ∧
      (K:ℝ)≤4*L+2 ∧
      (Real.exp L)^2≤((2^K-1:ℕ):ℝ) ∧
      ((2^K-1:ℕ):ℝ)≤4*(Real.exp L)^2 := by
  have hL0 : 0<L := by linarith
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hloglo : (1/2:ℝ)≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hloghi : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  let K := halaszDyadicCutoffDegree L
  have hceil : 2*L/Real.log 2≤(⌈2*L/Real.log 2⌉₊:ℝ) := Nat.le_ceil _
  have hceilhi := Nat.ceil_lt_add_one (show 0≤2*L/Real.log 2 by positivity)
  have hK : (K:ℝ)<2*L/Real.log 2+2 := by dsimp only [K,halaszDyadicCutoffDegree]; push_cast; linarith
  have hKlo : 2*L+Real.log 2≤(K:ℝ)*Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_right hceil hlog.le
    have he : 2*L/Real.log 2*Real.log 2=2*L := by field_simp
    rw [he] at hh
    dsimp only [K,halaszDyadicCutoffDegree]
    push_cast
    linarith
  have hKhi : (K:ℝ)*Real.log 2≤2*L+2*Real.log 2 := by
    have hh := mul_lt_mul_of_pos_right hK hlog
    have he : (2*L/Real.log 2+2)*Real.log 2=2*L+2*Real.log 2 := by field_simp
    rw [he] at hh
    exact hh.le
  have hKlinear : (K:ℝ)≤4*L+2 := by
    have hq : 2*L/Real.log 2≤4*L := (div_le_iff₀ hlog).mpr (by nlinarith)
    linarith
  have hpow : ((2^K:ℕ):ℝ)=Real.exp ((K:ℝ)*Real.log 2) := by
    push_cast
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have hexp (y : ℝ) : Real.exp (2*y)=(Real.exp y)^2 := by
    rw [two_mul,Real.exp_add,pow_two]
  have hpowlo : 2*(Real.exp L)^2≤((2^K:ℕ):ℝ) := by
    rw [hpow]
    have hh := Real.exp_le_exp.mpr hKlo
    have he : Real.exp (2*L+Real.log 2)=2*(Real.exp L)^2 := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),hexp]
      ring
    rwa [he] at hh
  have hpowhi : ((2^K:ℕ):ℝ)≤4*(Real.exp L)^2 := by
    rw [hpow]
    have hh := Real.exp_le_exp.mpr hKhi
    have he : Real.exp (2*L+2*Real.log 2)=4*(Real.exp L)^2 := by
      rw [Real.exp_add,hexp,hexp,Real.exp_log (by norm_num : (0:ℝ)<2)]
      ring
    rwa [he] at hh
  have hE : 1≤ Real.exp L := Real.one_le_exp_iff.mpr (by linarith)
  have hNcast : ((2^K-1:ℕ):ℝ)=((2^K:ℕ):ℝ)-1 := by
    rw [Nat.cast_sub (Nat.one_le_pow K 2 (by norm_num)),Nat.cast_one]
  have hN : 1≤2^K-1 := by
    have hh : (1:ℝ)≤((2^K-1:ℕ):ℝ) := by rw [hNcast]; nlinarith
    exact_mod_cast hh
  refine ⟨hN,by nlinarith,hKlinear,?_,?_⟩
  · rw [hNcast]
    nlinarith
  · rw [hNcast]
    linarith

end TwoPointCorrelations

end OAI
end U19_13

section U19_14
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_vinogradov_frequency_nonneg {s k M : ℕ} (x : Fin s → Fin M) (j : Fin k) :
    0≤halaszVinogradovFrequency k x j := by
  unfold halaszVinogradovFrequency
  exact sum_nonneg (fun _ _ => Int.natCast_nonneg _)

lemma halasz_vinogradov_frequency_le {s k M : ℕ} (x : Fin s → Fin M) (j : Fin k) :
    halaszVinogradovFrequency k x j≤(s*M^(j.val+1):ℕ) := by
  unfold halaszVinogradovFrequency
  have hh : (∑ i, ((x i).val+1)^(j.val+1))≤s*M^(j.val+1) := by
    calc
      _ ≤ ∑ _i : Fin s,M^(j.val+1) := sum_le_sum (fun i _ =>
        Nat.pow_le_pow_left (by omega : (x i).val+1≤M) _)
      _ = _ := by simp
  exact_mod_cast hh

lemma halasz_vinogradov_difference_abs {s k M : ℕ}
    (x y : Fin s → Fin M) (j : Fin k) :
    |halaszVinogradovFrequency k x j-halaszVinogradovFrequency k y j|≤
      (s*M^(j.val+1):ℕ) := by
  apply abs_le.mpr
  constructor <;> linarith [halasz_vinogradov_frequency_nonneg x j,
    halasz_vinogradov_frequency_nonneg y j,halasz_vinogradov_frequency_le x j,
    halasz_vinogradov_frequency_le y j]

end TwoPointCorrelations

end OAI
end U19_14

section U19_15
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped ComplexConjugate

lemma halasz_vinogradov_character_norm {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) : ‖halaszVinogradovCharacter m α‖=1 := by
  simp [halaszVinogradovCharacter,norm_prod,fourier_apply]

lemma halasz_vinogradov_polynomial_norm (k N : ℕ)
    (α : Fin k → AddCircle (1:ℝ)) : ‖halaszVinogradovPolynomial k N α‖ ≤ N := by
  unfold halaszVinogradovPolynomial
  calc
    _ ≤ ∑ n : Fin N, ‖halaszVinogradovCharacter
        (fun j => (((n.val+1)^(j.val+1):ℕ):ℤ)) α‖ := norm_sum_le _ _
    _ = _ := by simp only [halasz_vinogradov_character_norm,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem halasz_vinogradov_real_moment (s k N : ℕ) :
    (∫ α, ‖halaszVinogradovPolynomial k N α‖^(2*s) ∂halaszVinogradovHaar k) =
      (halaszVinogradovCount s k N:ℝ) := by
  have hp (α : Fin k → AddCircle (1:ℝ)) :
      ((‖halaszVinogradovPolynomial k N α‖^(2*s):ℝ):ℂ) =
      (halaszVinogradovPolynomial k N α)^s *
        conj ((halaszVinogradovPolynomial k N α)^s) := by
    simpa only [norm_pow,← Complex.ofReal_pow,← pow_mul,Nat.mul_comm] using
      (Complex.mul_conj' ((halaszVinogradovPolynomial k N α)^s)).symm
  have hc : Complex.ofReal (∫ α, ‖halaszVinogradovPolynomial k N α‖^(2*s)
      ∂halaszVinogradovHaar k) = (halaszVinogradovCount s k N:ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hp]
    exact halasz_vinogradov_moment s k N
  exact_mod_cast hc

theorem halasz_vinogradov_diagonal_moment {s k : ℕ} (hsk : s≤k) (N : ℕ) :
    (∫ α, ‖halaszVinogradovPolynomial k N α‖^(2*s) ∂halaszVinogradovHaar k) ≤
      (N:ℝ)^s*s.factorial := by
  rw [halasz_vinogradov_real_moment]
  exact_mod_cast halasz_vinogradov_diagonal_bound (N := N) hsk

theorem halasz_vinogradov_initial_moment (k r N : ℕ) :
    (∫ α, ‖halaszVinogradovPolynomial k N α‖^(2*(k+r)) ∂halaszVinogradovHaar k) ≤
      (N:ℝ)^(k+2*r)*k.factorial := by
  rw [halasz_vinogradov_real_moment]
  exact_mod_cast halasz_vinogradov_initial_bound k r N

end TwoPointCorrelations

end OAI
end U19_15

section U19_16
namespace OAI

namespace TwoPointCorrelations

open Finset Polynomial

theorem halasz_power_sums_of_polynomial_sums {R : Type*} [CommRing R] {k : ℕ}
    (P : Fin k → R[X]) (x y : Fin k → R)
    (hdeg : ∀ i, (P i).natDegree ≤ i.val+1)
    (hunit : ∀ i, IsUnit ((P i).coeff (i.val+1)))
    (hsum : ∀ i, ∑ j, (P i).eval (x j)=∑ j, (P i).eval (y j)) :
    ∀ j : ℕ, 1≤j → j≤k → ∑ i, x i^j=∑ i, y i^j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hjk
    let l : Fin k := ⟨j-1,by omega⟩
    let Q := P l
    have hd : Q.natDegree < j+1 := by
      exact Nat.lt_succ_of_le (by
        simpa only [Q,l,Nat.sub_add_cancel hj] using hdeg l)
    have heval (z : Fin k → R) :
        (∑ i, Q.eval (z i)) = ∑ m ∈ range (j+1), Q.coeff m*(∑ i, z i^m) := by
      simp_rw [Polynomial.eval_eq_sum_range' hd]
      rw [sum_comm]
      simp_rw [← mul_sum]
    have hs := hsum l
    change (∑ i, Q.eval (x i)) = ∑ i, Q.eval (y i) at hs
    rw [heval,heval,sum_range_succ,sum_range_succ] at hs
    have hsmall : (∑ m ∈ range j, Q.coeff m*(∑ i, x i^m)) =
        ∑ m ∈ range j, Q.coeff m*(∑ i, y i^m) := by
      apply sum_congr rfl
      intro m hm
      have hmj := mem_range.mp hm
      by_cases hm0 : m=0
      · simp [hm0]
      · rw [ih m hmj (by omega) (by omega)]
    rw [hsmall] at hs
    have hu : IsUnit (Q.coeff j) := by
      simpa only [Q,l,Nat.sub_add_cancel hj] using hunit l
    exact hu.mul_right_inj.mp (add_left_cancel hs)

theorem halasz_prime_power_polynomial_count {p r k : ℕ} [Fact p.Prime]
    (hkp : k<p) (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ i, (P i).natDegree ≤ i.val+1)
    (hunit : ∀ i, IsUnit ((P i).coeff (i.val+1)))
    (x : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => halaszPrimePowerReduction p r (x i)))
    (F : Finset (Fin k → ZMod (p^(r+1))))
    (hF : ∀ y∈F, ∀ i, ∑ j, (P i).eval (x j)=∑ j, (P i).eval (y j)) :
    F.card ≤ k^k := by
  apply halasz_prime_power_solution_count hkp x hx F
  intro y hy
  exact halasz_power_sums_of_polynomial_sums P x y hdeg hunit (hF y hy)

end TwoPointCorrelations

end OAI
end U19_16

section U19_17
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma shortExponentialSum_on_unit_cell (b : ℕ → ℂ) (D : ℕ) (α : ℝ)
    (v : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (v : ℝ) (v + 1)) :
    shortExponentialSum b D α y = shortExponentialSum b D α v := by
  have hy0 : 0 ≤ y := (Nat.cast_nonneg v).trans hy.1
  have hf := Nat.floor_eq_on_Ico v y hy
  unfold shortExponentialSum
  rw [Nat.floor_add_natCast hy0, hf, Nat.floor_natCast,
    Nat.floor_add_natCast (Nat.cast_nonneg v) D, Nat.floor_natCast]

lemma shortExponentialSum_unit_integrable (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) :
    IntervalIntegrable (fun y => ‖shortExponentialSum b D α y‖)
      volume (v : ℝ) (v + 1) := by
  apply (intervalIntegrable_const : IntervalIntegrable
    (fun _ : ℝ => ‖shortExponentialSum b D α v‖) volume (v : ℝ) (v + 1)).congr_uIoo
  intro y hy
  rw [Set.uIoo_of_le (by linarith : (v : ℝ) ≤ v + 1)] at hy
  exact congrArg norm (shortExponentialSum_on_unit_cell b D α v ⟨hy.1.le, hy.2⟩).symm

lemma integral_shortExponentialSum_unit (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) :
    (∫ y in (v : ℝ)..(v + 1), ‖shortExponentialSum b D α y‖) =
      ‖shortExponentialSum b D α v‖ := by
  calc
    _ = ∫ _y in (v : ℝ)..(v + 1), ‖shortExponentialSum b D α v‖ := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro y hy
      exact congrArg norm (shortExponentialSum_on_unit_cell b D α v ⟨hy.1.le, hy.2⟩)
    _ = _ := by simp

theorem shortExponentialIntegral_eq_sum (b : ℕ → ℂ) (X D : ℕ) (α : ℝ) :
    shortExponentialIntegral b X D α =
      ∑ v ∈ range X, ‖shortExponentialSum b D α v‖ := by
  unfold shortExponentialIntegral
  symm
  calc
    _ = ∑ v ∈ range X, ∫ y in (v : ℝ)..((v + 1 : ℕ) : ℝ),
        ‖shortExponentialSum b D α y‖ := by
      apply sum_congr rfl
      intro v _
      simpa only [Nat.cast_add, Nat.cast_one] using
        (integral_shortExponentialSum_unit b D α v).symm
    _ = _ := by
      simpa only [Nat.cast_zero] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun n : ℕ => (n : ℝ)) (n := X)
          (fun v _ => by simpa only [Nat.cast_add, Nat.cast_one] using
            shortExponentialSum_unit_integrable b D α v))

theorem sum_positive_shortExponentialSum_le (b : ℕ → ℂ) (Y D : ℕ) (α : ℝ) :
    (∑ v ∈ range Y, ‖shortExponentialSum b D α (v + 1 : ℕ)‖) ≤
      shortExponentialIntegral b (Y + 1) D α := by
  rw [shortExponentialIntegral_eq_sum, sum_range_succ']
  exact le_add_of_nonneg_right (norm_nonneg _)

lemma sum_Icc_shift (f : ℕ → ℂ) (v D : ℕ) :
    (∑ n ∈ Icc (v + 1) (v + D), f n) = ∑ m ∈ range D, f (v + m + 1) := by
  symm
  apply sum_bij (fun m _ => v + m + 1)
  · intro m hm
    simp only [mem_range] at hm
    simp only [mem_Icc]
    omega
  · intro m hm n hn he
    omega
  · intro n hn
    simp only [mem_Icc] at hn
    refine ⟨n - (v + 1), ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro m _
    rfl

lemma shortExponentialSum_at_nat (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    shortExponentialSum b D α v =
      ∑ n ∈ Icc (v + 1) (v + D), b n * additiveCharacter α n := by
  simp only [shortExponentialSum, Nat.floor_natCast,
    Nat.floor_add_natCast (Nat.cast_nonneg v) D]

lemma additiveCharacter_nat_add (α : ℝ) (m n : ℕ) :
    additiveCharacter α (m + n) = additiveCharacter α m * additiveCharacter α n := by
  unfold additiveCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_additiveCharacter (α : ℝ) (n : ℕ) : ‖additiveCharacter α n‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

noncomputable def shortWindowSum (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) : ℂ :=
  ∑ m ∈ range D, b (v + m + 1) * additiveCharacter α (m + 1)

lemma shortExponentialSum_eq_window (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    shortExponentialSum b D α v = additiveCharacter α v * shortWindowSum b D α v := by
  rw [shortExponentialSum_at_nat, sum_Icc_shift]
  unfold shortWindowSum
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [show v + m + 1 = v + (m + 1) by omega, additiveCharacter_nat_add]
  ring

lemma norm_shortExponentialSum_eq_window (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    ‖shortExponentialSum b D α v‖ = ‖shortWindowSum b D α v‖ := by
  rw [shortExponentialSum_eq_window, norm_mul, norm_additiveCharacter, one_mul]

set_option maxHeartbeats 800000 in
theorem progression_short_sum_from_integral (b : ℕ → ℂ) (D Y l : ℕ)
    [NeZero l] (a : ZMod l) (α K : ℝ)
    (hK : ∀ β : ℝ, shortExponentialIntegral b (Y + 1) D β ≤ K) :
    (∑ v ∈ range Y, ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
      if (n : ZMod l) = a then b n * additiveCharacter α n else 0‖) ≤ K := by
  calc
    _ ≤ ∑ v ∈ range Y, (l : ℝ)⁻¹ * ∑ j : ZMod l,
        ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
          b n * additiveCharacter (α + (j.val : ℝ) / l) n‖ :=
      sum_le_sum (fun v _ => norm_progression_fourier_le _ b l a α)
    _ = (l : ℝ)⁻¹ * ∑ j : ZMod l, ∑ v ∈ range Y,
        ‖shortExponentialSum b D (α + (j.val : ℝ) / l) (v + 1 : ℕ)‖ := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro v _
      rw [shortExponentialSum_at_nat]
    _ ≤ (l : ℝ)⁻¹ * ∑ _j : ZMod l, K := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun j _ =>
        (sum_positive_shortExponentialSum_le b Y D _).trans (hK _))
    _ = K := by
      simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      have hl : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
      field_simp

theorem MRTLiouvilleShortInput.progression_integer_windows
    (hMRT : MRTLiouvilleShortInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y D l : ℕ), 10 ≤ D → D ≤ Y + 1 →
      ∀ [NeZero l] (a : ZMod l) (α : ℝ),
        (∑ v ∈ range Y, ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
          if (n : ZMod l) = a then liouville n * additiveCharacter α n else 0‖) ≤
          C * (D : ℝ) * (Y + 1 : ℕ) * mrtShortError (Y + 1) D := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨C, hC, ?_⟩
  intro Y D l hD hDY _ a α
  exact progression_short_sum_from_integral liouville D Y l a α _
    (fun β => hbound (Y + 1) D hD hDY β)

end TwoPointCorrelations

end OAI
end U19_17

section U19_18
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

private lemma circle_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : AddCircle (1 : ℝ) → E) (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma circle_integral_mul_norm_le (F G : AddCircle (1 : ℝ) → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    (∫ θ, ‖F θ‖ * ‖G θ‖ ∂AddCircle.haarAddCircle) ≤
      Real.sqrt (∫ θ, ‖F θ‖ ^ 2 ∂AddCircle.haarAddCircle) *
        Real.sqrt (∫ θ, ‖G θ‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  have hf : MemLp F (ENNReal.ofReal (2 : ℝ)) AddCircle.haarAddCircle :=
    hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : MemLp G (ENNReal.ofReal (2 : ℝ)) AddCircle.haarAddCircle :=
    hG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_mul_norm_le_Lp_mul_Lq
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff]) hf hg
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow, one_div] using hh

private lemma fourier_pointwise_split {ι : Type*} (S : Finset ι)
    (B : AddCircle (1 : ℝ) → ℂ) (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (ε Bmax Gmax K : ℝ) (hε : 0 < ε)
    (hBmax : 0 ≤ Bmax) (hGmax : 0 ≤ Gmax) (hK : 0 ≤ K)
    (hBbound : ∀ θ, ‖B θ‖ ≤ Bmax)
    (hGbound : ∀ v ∈ S, ∀ θ, ‖G v θ‖ ≤ Gmax)
    (hFsum : ∀ θ, (∑ v ∈ S, ‖F v θ‖) ≤ K) (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ S, ‖B θ‖ * ‖F v θ‖ * ‖G v θ‖) ≤
      ε * (∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖) +
        (Bmax * Gmax * K / ε ^ 4) * ‖B θ‖ ^ 4 := by
  let A (θ : AddCircle (1 : ℝ)) := ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖
  let C : ℝ := Bmax * Gmax * K / ε ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  by_cases ht : ‖B θ‖ ≤ ε
  · calc
      _ ≤ ∑ v ∈ S, ε * (‖F v θ‖ * ‖G v θ‖) := by
        apply sum_le_sum
        intro v _
        calc
          _ = ‖B θ‖ * (‖F v θ‖ * ‖G v θ‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ht
            (mul_nonneg (norm_nonneg (F v θ)) (norm_nonneg (G v θ)))
      _ = ε * A θ := by simp only [A, mul_sum]
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hC (by positivity))
  · have hs : (∑ v ∈ S, ‖B θ‖ * ‖F v θ‖ * ‖G v θ‖) ≤ Bmax * Gmax * K := by
      calc
        _ ≤ ∑ v ∈ S, Bmax * Gmax * ‖F v θ‖ := by
          apply sum_le_sum
          intro v hv
          have hh := mul_le_mul (hBbound θ) (hGbound v hv θ)
            (norm_nonneg _) hBmax
          calc
            _ = (‖B θ‖ * ‖G v θ‖) * ‖F v θ‖ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hh (norm_nonneg (F v θ))
        _ = Bmax * Gmax * ∑ v ∈ S, ‖F v θ‖ := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hFsum θ) (mul_nonneg hBmax hGmax)
    have hp : ε ^ 4 ≤ ‖B θ‖ ^ 4 :=
      pow_le_pow_left₀ hε.le (le_of_lt (lt_of_not_ge ht)) 4
    have hc : Bmax * Gmax * K ≤ C * ‖B θ‖ ^ 4 := by
      dsimp [C]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos hε 4)).mpr
      exact mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg hBmax hGmax) hK)
    exact hs.trans (hc.trans (le_add_of_nonneg_left (mul_nonneg hε.le
      (sum_nonneg (fun v _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))))

private lemma norm_sum_circle_integral_le {ι : Type*} (S : Finset ι)
    (U : ι → AddCircle (1 : ℝ) → ℂ) (hU : ∀ v ∈ S, Continuous (U v)) :
    ‖∑ v ∈ S, ∫ θ, U v θ ∂AddCircle.haarAddCircle‖ ≤
      ∫ θ, ∑ v ∈ S, ‖U v θ‖ ∂AddCircle.haarAddCircle := by
  calc
    _ ≤ ∑ v ∈ S, ‖∫ θ, U v θ ∂AddCircle.haarAddCircle‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ S, ∫ θ, ‖U v θ‖ ∂AddCircle.haarAddCircle := by
      exact sum_le_sum (fun v _ => norm_integral_le_integral_norm (U v))
    _ = _ := by
      rw [integral_finsetSum S (f := fun v θ => ‖U v θ‖)
        (fun v hv => (circle_integrable (U v) (hU v hv)).norm)]

private lemma circle_integral_sum_mul_norm_le {ι : Type*} (S : Finset ι)
    (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (hF : ∀ v ∈ S, Continuous (F v)) (hG : ∀ v ∈ S, Continuous (G v)) :
    (∫ θ, ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖ ∂AddCircle.haarAddCircle) ≤
      ∑ v ∈ S, Real.sqrt (∫ θ, ‖F v θ‖ ^ 2 ∂AddCircle.haarAddCircle) *
        Real.sqrt (∫ θ, ‖G v θ‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  rw [integral_finsetSum S (f := fun v θ => ‖F v θ‖ * ‖G v θ‖)
    (fun v hv => circle_integrable _ ((hF v hv).norm.mul (hG v hv).norm))]
  exact sum_le_sum (fun v hv => circle_integral_mul_norm_le _ _ (hF v hv) (hG v hv))

private lemma circle_integral_linear_bound
    (P A B : AddCircle (1 : ℝ) → ℝ) (hP : Continuous P) (hA : Continuous A)
    (hB : Continuous B) (ε C : ℝ) (hpoint : ∀ θ, P θ ≤ ε * A θ + C * B θ) :
    (∫ θ, P θ ∂AddCircle.haarAddCircle) ≤
      ε * (∫ θ, A θ ∂AddCircle.haarAddCircle) +
        C * ∫ θ, B θ ∂AddCircle.haarAddCircle := by
  have hl : Integrable (fun θ => ε * A θ) AddCircle.haarAddCircle :=
    (circle_integrable _ hA).const_mul _
  have hr : Integrable (fun θ => C * B θ) AddCircle.haarAddCircle :=
    (circle_integrable _ hB).const_mul _
  calc
    _ ≤ ∫ θ, ε * A θ + C * B θ ∂AddCircle.haarAddCircle :=
      integral_mono (circle_integrable _ hP) (hl.add hr) hpoint
    _ = _ := by rw [integral_add hl hr, integral_const_mul, integral_const_mul]

private lemma circle_integrate_pointwise_split {ι : Type*} (S : Finset ι)
    (B : AddCircle (1 : ℝ) → ℂ) (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (hB : Continuous B) (hF : ∀ v ∈ S, Continuous (F v))
    (hG : ∀ v ∈ S, Continuous (G v)) (ε C : ℝ)
    (hpoint : ∀ θ, (∑ v ∈ S, ‖B θ‖ * ‖F v θ‖ * ‖G v θ‖) ≤
      ε * (∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖) + C * ‖B θ‖ ^ 4) :
    ‖∑ v ∈ S, ∫ θ, B θ * F v θ * G v θ ∂AddCircle.haarAddCircle‖ ≤
      ε * (∫ θ, ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖ ∂AddCircle.haarAddCircle) +
        C * ∫ θ, ‖B θ‖ ^ 4 ∂AddCircle.haarAddCircle := by
  have hnorm := norm_sum_circle_integral_le S
    (fun v θ => B θ * F v θ * G v θ)
    (fun v hv => (hB.mul (hF v hv)).mul (hG v hv))
  apply hnorm.trans
  apply circle_integral_linear_bound
    (fun θ => ∑ v ∈ S, ‖B θ * F v θ * G v θ‖)
    (fun θ => ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖)
    (fun θ => ‖B θ‖ ^ 4)
    (continuous_finsetSum S (fun v hv => ((hB.mul (hF v hv)).mul (hG v hv)).norm))
    (continuous_finsetSum S (fun v hv => (hF v hv).norm.mul (hG v hv).norm))
    (hB.norm.pow 4) ε C
  intro θ
  simpa only [norm_mul] using hpoint θ

theorem fourier_region_bound {ι : Type*} (S : Finset ι)
    (B : AddCircle (1 : ℝ) → ℂ) (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (hB : Continuous B) (hF : ∀ v ∈ S, Continuous (F v))
    (hG : ∀ v ∈ S, Continuous (G v))
    (ε Bmax Gmax K : ℝ) (hε : 0 < ε)
    (hBmax : 0 ≤ Bmax) (hGmax : 0 ≤ Gmax) (hK : 0 ≤ K)
    (hBbound : ∀ θ, ‖B θ‖ ≤ Bmax)
    (hGbound : ∀ v ∈ S, ∀ θ, ‖G v θ‖ ≤ Gmax)
    (hFsum : ∀ θ, (∑ v ∈ S, ‖F v θ‖) ≤ K) :
    ‖∑ v ∈ S, ∫ θ, B θ * F v θ * G v θ ∂AddCircle.haarAddCircle‖ ≤
      ε * ∑ v ∈ S,
        Real.sqrt (∫ θ, ‖F v θ‖ ^ 2 ∂AddCircle.haarAddCircle) *
          Real.sqrt (∫ θ, ‖G v θ‖ ^ 2 ∂AddCircle.haarAddCircle) +
      (Bmax * Gmax * K / ε ^ 4) *
        ∫ θ, ‖B θ‖ ^ 4 ∂AddCircle.haarAddCircle := by
  apply (circle_integrate_pointwise_split S B F G hB hF hG ε
    (Bmax * Gmax * K / ε ^ 4)
    (fourier_pointwise_split S B F G ε Bmax Gmax K hε hBmax hGmax hK
      hBbound hGbound hFsum)).trans
  exact add_le_add (mul_le_mul_of_nonneg_left
    (circle_integral_sum_mul_norm_le S F G hF hG) hε.le) le_rfl

end TwoPointCorrelations

end OAI
end U19_18

section U19_19
namespace OAI

namespace TwoPointCorrelations

open Complex Finset
open scoped ComplexConjugate

lemma mrt_local_euler_log_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 - z)⁻¹‖ ≤ ‖z‖ + ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - ‖z‖)).mpr
    linarith
  have hr : ‖Complex.log (1 - z)⁻¹ - z‖ ≤ ‖z‖ ^ 2 := by
    apply (Complex.norm_log_one_sub_inv_sub_self_le hz1).trans
    calc
      _ ≤ ‖z‖ ^ 2 * 2 / 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  calc
    _ = ‖(Complex.log (1 - z)⁻¹ - z) + z‖ := by congr 1; ring
    _ ≤ ‖Complex.log (1 - z)⁻¹ - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ _ := by linarith

lemma mrt_exp_sub_one_bound (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤
      Real.sqrt ‖Complex.exp z‖ * Real.exp (‖z‖ / 2) := by
  have hf : Complex.exp z - 1 = Complex.exp (z / 2) *
      (Complex.exp (z / 2) - Complex.exp (-z / 2)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show z / 2 + z / 2 = z by ring,
      show z / 2 + -z / 2 = 0 by ring, Complex.exp_zero]
  rw [hf, norm_mul]
  have he : ‖Complex.exp (z / 2)‖ = Real.sqrt ‖Complex.exp z‖ := by
    rw [Complex.norm_exp, Complex.norm_exp, Complex.div_ofNat_re, Real.exp_half]
  rw [he]
  exact mul_le_mul_of_nonneg_left (mrt_exp_difference_bound z) (Real.sqrt_nonneg _)

lemma mrt_euler_block_exp {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1 / 2) :
    Complex.exp (∑ i ∈ S, Complex.log (1 - z i)⁻¹) =
      ∏ i ∈ S, (1 - z i)⁻¹ := by
  rw [Complex.exp_sum]
  apply prod_congr rfl
  intro i hi
  apply Complex.exp_log
  apply inv_ne_zero
  intro he
  have hez : z i = 1 := (sub_eq_zero.mp he).symm
  have := hz i hi
  simp only [hez, norm_one] at this
  norm_num at this

theorem mrt_euler_block_difference_bound {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1 / 2) :
    ‖(∏ i ∈ S, (1 - z i)⁻¹) - 1‖ ≤
      Real.sqrt ‖∏ i ∈ S, (1 - z i)⁻¹‖ *
        Real.exp ((∑ i ∈ S, (‖z i‖ + ‖z i‖ ^ 2)) / 2) := by
  have he := mrt_euler_block_exp S z hz
  have hb := mrt_exp_sub_one_bound (∑ i ∈ S, Complex.log (1 - z i)⁻¹)
  rw [he] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => mrt_local_euler_log_bound (hz i hi))

end TwoPointCorrelations

end OAI
end U19_19

section U19_20
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped BigOperators Classical

noncomputable def halaszFrequencyShell {ι : Type*} (S : Finset ι)
    (freq : ι → ℝ) (T u : ℝ) (k : ℕ) : Finset ι :=
  S.filter (fun i => Nat.floor (T * |freq i - u|) = k)

lemma halasz_quadratic_kernel_sum (M : ℕ) :
    (∑ k ∈ range (M + 1), (1 + (k : ℝ) ^ 2)⁻¹) ≤ 4 := by
  have he : range (M + 1) = insert 0 (Ioc 0 M) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [he, sum_insert (by simp)]
  have hh := mrt_quadratic_gap_sum (R := 1) (by norm_num) M
  norm_num only [div_one] at hh
  norm_num only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero, inv_one]
  linarith

theorem halasz_frequency_row_of_shells {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hshell : ∀ k : ℕ, ∑ i ∈ halaszFrequencyShell S freq T u k, w i ≤ B / T) :
    (∑ i ∈ S, w i * (2 * T / (1 + T ^ 2 * (freq i - u) ^ 2))) ≤ 8 * B := by
  classical
  let bin : ι → ℕ := fun i => Nat.floor (T * |freq i - u|)
  let M := S.sup bin
  have hmaps : ∀ i ∈ S, bin i ∈ range (M + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := bin) hi))
  have hpoint (i : ι) :
      2 * T / (1 + T ^ 2 * (freq i - u) ^ 2) ≤
        2 * T * (1 + (bin i : ℝ) ^ 2)⁻¹ := by
    have hfloor : (bin i : ℝ) ≤ T * |freq i - u| :=
      Nat.floor_le (mul_nonneg hT.le (abs_nonneg _))
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (bin i)) hfloor 2
    rw [mul_pow, sq_abs] at hsq
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inv_anti₀ (by positivity) (add_le_add le_rfl hsq)
  have hgroup : (∑ i ∈ S, w i * (2 * T * (1 + (bin i : ℝ) ^ 2)⁻¹)) =
      ∑ k ∈ range (M + 1), (2 * T * (1 + (k : ℝ) ^ 2)⁻¹) *
        ∑ i ∈ halaszFrequencyShell S freq T u k, w i := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have he := (mem_filter.mp hi).2
    change bin i = k at he
    rw [he]
    ring
  calc
    _ ≤ ∑ i ∈ S, w i * (2 * T * (1 + (bin i : ℝ) ^ 2)⁻¹) := by
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpoint i) (hw i hi))
    _ = _ := hgroup
    _ ≤ ∑ k ∈ range (M + 1), (2 * T * (1 + (k : ℝ) ^ 2)⁻¹) * (B / T) := by
      exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hshell k) (by positivity))
    _ = 2 * B * ∑ k ∈ range (M + 1), (1 + (k : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      field_simp
    _ ≤ 2 * B * 4 :=
      mul_le_mul_of_nonneg_left (halasz_quadratic_kernel_sum M) (by positivity)
    _ = _ := by ring

theorem halasz_mean_square_of_frequency_shells {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (w freq : ι → ℝ) {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hshell : ∀ i ∈ S, ∀ k : ℕ,
      ∑ j ∈ halaszFrequencyShell S freq T (freq i) k, w j ≤ B / T) :
    (∫ t in -T..T,
      ‖mrtExponentialPolynomial S (fun i => a i * (w i : ℂ)) freq t‖ ^ 2) ≤
      8 * Real.exp 1 * B * ∑ i ∈ S, ‖a i‖ ^ 2 * w i := by
  have hrow : ∀ i ∈ S,
      ∑ j ∈ S, w j * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ 8 * B := by
    intro i hi
    convert halasz_frequency_row_of_shells S freq w (freq i) hT hB hw (hshell i hi) using 1
    apply sum_congr rfl
    intro j _
    rw [show (freq i - freq j) ^ 2 = (freq j - freq i) ^ 2 by ring]
  apply (halasz_mean_square_of_weighted_rows S a w freq hT hw hrow).trans_eq
  ring

lemma halasz_shell_mass_of_windows {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T A : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hwindow : ∀ v : ℝ,
      (∑ i ∈ S.filter (fun i => v ≤ freq i ∧ freq i ≤ v + 1 / T), w i) ≤ A / T)
    (k : ℕ) :
    (∑ i ∈ halaszFrequencyShell S freq T u k, w i) ≤ 2 * A / T := by
  classical
  let Q := halaszFrequencyShell S freq T u k
  let R := Q.filter (fun i => u ≤ freq i)
  let L := Q.filter (fun i => ¬u ≤ freq i)
  have he : Q = R ∪ L := by
    ext i
    simp only [R, L, mem_union, mem_filter]
    tauto
  have hd : Disjoint R L := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have hgap (i : ι) (hi : i ∈ Q) :
      (k : ℝ) / T ≤ |freq i - u| ∧ |freq i - u| ≤ ((k : ℝ) + 1) / T := by
    have heq := (mem_filter.mp hi).2
    change Nat.floor (T * |freq i - u|) = k at heq
    have hlo := Nat.floor_le (mul_nonneg hT.le (abs_nonneg (freq i - u)))
    have hhi := Nat.lt_floor_add_one (T * |freq i - u|)
    rw [heq] at hlo hhi
    constructor
    · exact (div_le_iff₀ hT).mpr (by linarith)
    · exact (le_div_iff₀ hT).mpr (by linarith)
  have hR : R ⊆ S.filter (fun i =>
      u + (k : ℝ) / T ≤ freq i ∧ freq i ≤ u + (k : ℝ) / T + 1 / T) := by
    intro i hi
    obtain ⟨hiQ, hiu⟩ := mem_filter.mp hi
    have hg := hgap i hiQ
    rw [abs_of_nonneg (sub_nonneg.mpr hiu)] at hg
    refine mem_filter.mpr ⟨(mem_filter.mp hiQ).1, ?_⟩
    simp only [add_div] at hg ⊢
    constructor <;> linarith
  have hL : L ⊆ S.filter (fun i =>
      u - ((k : ℝ) + 1) / T ≤ freq i ∧
        freq i ≤ u - ((k : ℝ) + 1) / T + 1 / T) := by
    intro i hi
    obtain ⟨hiQ, hiu⟩ := mem_filter.mp hi
    have hg := hgap i hiQ
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hiu))] at hg
    refine mem_filter.mpr ⟨(mem_filter.mp hiQ).1, ?_⟩
    simp only [add_div] at hg ⊢
    constructor <;> linarith
  have hbR : (∑ i ∈ R, w i) ≤ A / T := by
    apply (sum_le_sum_of_subset_of_nonneg hR ?_).trans (hwindow _)
    intro i hi _
    exact hw i (mem_filter.mp hi).1
  have hbL : (∑ i ∈ L, w i) ≤ A / T := by
    apply (sum_le_sum_of_subset_of_nonneg hL ?_).trans (hwindow _)
    intro i hi _
    exact hw i (mem_filter.mp hi).1
  change (∑ i ∈ Q, w i) ≤ _
  rw [he, sum_union hd]
  calc
    _ ≤ A / T + A / T := add_le_add hbR hbL
    _ = _ := by ring

theorem halasz_frequency_row_of_windows {ι : Type*} (S : Finset ι)
    (freq w : ι → ℝ) (u : ℝ) {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hwindow : ∀ v : ℝ,
      (∑ i ∈ S.filter (fun i => v ≤ freq i ∧ freq i ≤ v + 1 / T), w i) ≤ A / T) :
    (∑ i ∈ S, w i * (2 * T / (1 + T ^ 2 * (freq i - u) ^ 2))) ≤ 16 * A := by
  have hh := halasz_frequency_row_of_shells S freq w u hT (mul_nonneg (by norm_num) hA)
    hw (halasz_shell_mass_of_windows S freq w u hT hw hwindow)
  convert hh using 1; ring

end TwoPointCorrelations

end OAI
end U19_20

section U19_21
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical ComplexConjugate

lemma mrt_gram_synthesis {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (a : ι → ℂ)
    {B : ℝ} (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B) :
    ‖∑ i ∈ S, a i • v i‖^2 ≤ B * ∑ i ∈ S, ‖a i‖^2 := by
  calc
    _ = (inner ℂ (∑ i ∈ S, a i • v i) (∑ i ∈ S, a i • v i)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ ≤ ‖inner ℂ (∑ i ∈ S, a i • v i) (∑ i ∈ S, a i • v i)‖ := re_le_norm _
    _ = ‖∑ i ∈ S, ∑ j ∈ S, conj (a i) * a j * inner ℂ (v i) (v j)‖ := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_sum]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖conj (a i) * a j * inner ℂ (v i) (v j)‖ := by
      exact (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ = ∑ i ∈ S, ∑ j ∈ S,
        (‖a i‖ * 1) * (‖a j‖ * 1) * ‖inner ℂ (v i) (v j)‖ := by
      simp only [norm_mul, norm_conj, mul_one]
    _ ≤ B * ∑ i ∈ S, ‖a i‖^2 := by
      simpa only [mul_one] using halasz_weighted_symmetric_row_bound S
        (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ => 1) (fun i => ‖a i‖) B
        (fun _ _ => by norm_num) (fun _ _ _ _ => norm_nonneg _)
        (fun i _ j _ => norm_inner_symm _ _) (by simpa only [one_mul] using hrow)

theorem mrt_gram_analysis {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (u : E)
    {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B) :
    (∑ i ∈ S, ‖inner ℂ (v i) u‖^2) ≤ B * ‖u‖^2 := by
  let b := fun i => inner ℂ (v i) u
  let z := ∑ i ∈ S, b i • v i
  let A := ∑ i ∈ S, ‖b i‖^2
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : inner ℂ z u = (A : ℂ) := by
    dsimp only [z, A]
    rw [sum_inner]
    push_cast
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left]
    exact conj_mul' (b i)
  have hc : A ≤ ‖z‖ * ‖u‖ := by
    calc
      A = ‖inner ℂ z u‖ := by rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
      _ ≤ _ := norm_inner_le_norm _ _
  have hz2 : ‖z‖^2 ≤ B*A := mrt_gram_synthesis S v b hrow
  have hc2 : A^2 ≤ ‖z‖^2 * ‖u‖^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hA hc 2
  have hprod := mul_le_mul_of_nonneg_right hz2 (sq_nonneg ‖u‖)
  by_cases hAz : A = 0
  · change A ≤ B * ‖u‖^2
    rw [hAz]
    exact mul_nonneg hB (sq_nonneg _)
  · change A ≤ B * ‖u‖^2
    have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    apply (mul_le_mul_iff_right₀ hApos).mp
    calc
      A * A = A^2 := by ring
      _ ≤ B * A * ‖u‖^2 := hc2.trans hprod
      _ = A * (B * ‖u‖^2) := by ring

theorem mrt_finite_matrix_gram {ι κ : Type*} (S : Finset ι) (K : Finset κ)
    (A : ι → κ → ℂ) (a : κ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖∑ n ∈ K, A i n * conj (A j n)‖ ≤ B) :
    (∑ i ∈ S, ‖∑ n ∈ K, A i n * a n‖^2) ≤ B * ∑ n ∈ K, ‖a n‖^2 := by
  let v : ι → EuclideanSpace ℂ K := fun i => WithLp.toLp 2 (fun n => conj (A i n))
  let u : EuclideanSpace ℂ K := WithLp.toLp 2 (fun n => a n)
  have hinner (i j : ι) : inner ℂ (v i) (v j) = ∑ n ∈ K, A i n * conj (A j n) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply']
    change (∑ n : K, conj (conj (A i n)) * conj (A j n)) = _
    simp only [conj_conj]
    exact sum_coe_sort K (fun n => A i n * conj (A j n))
  have heval (i : ι) : inner ℂ (v i) u = ∑ n ∈ K, A i n * a n := by
    simp only [PiLp.inner_apply, RCLike.inner_apply']
    change (∑ n : K, conj (conj (A i n)) * a n) = _
    simp only [conj_conj]
    exact sum_coe_sort K (fun n => A i n * a n)
  have hnorm : ‖u‖^2 = ∑ n ∈ K, ‖a n‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ n : K, ‖a n‖^2) = _
    exact sum_coe_sort K (fun n => ‖a n‖^2)
  have hr : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B := by
    simpa only [hinner] using hrow
  simpa only [heval, hnorm] using mrt_gram_analysis S v u hB hr

end TwoPointCorrelations

end OAI
end U19_21

section U19_22
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory

noncomputable def mrtBoundarySet (N : ℕ) (δ : ℝ) : Finset ℕ :=
  Ioc N ⌊δ * (N : ℝ)⌋₊ ∪ Ioc (2 * N) ⌊δ * (2 * N : ℕ)⌋₊

lemma mrt_mem_boundary_iff (N n : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    n ∈ mrtBoundarySet N δ ↔
      (N < n ∧ (n : ℝ) ≤ δ * N) ∨
        (2 * N < n ∧ (n : ℝ) ≤ δ * (2 * N : ℕ)) := by
  have hδ0 : 0 ≤ δ := by linarith
  simp only [mrtBoundarySet, mem_union, mem_Ioc,
    Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg N)),
    Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg (2 * N)))]

lemma mrt_boundary_strip_card (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    ((Ioc N ⌊δ * (N : ℝ)⌋₊).card : ℝ) ≤ (δ - 1) * N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hl : (N : ℝ) ≤ δ * N := by nlinarith
  have hf : N ≤ ⌊δ * (N : ℝ)⌋₊ := Nat.le_floor hl
  rw [Nat.card_Ioc, Nat.cast_sub hf]
  have hu := Nat.floor_le (show 0 ≤ δ * (N : ℝ) by positivity)
  nlinarith

theorem mrt_boundary_card (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    ((mrtBoundarySet N δ).card : ℝ) ≤ 3 * (δ - 1) * N := by
  have hc := card_union_le (Ioc N ⌊δ * (N : ℝ)⌋₊)
    (Ioc (2 * N) ⌊δ * (2 * N : ℕ)⌋₊)
  have hc' : ((mrtBoundarySet N δ).card : ℝ) ≤
      ((Ioc N ⌊δ * (N : ℝ)⌋₊).card : ℝ) +
        ((Ioc (2 * N) ⌊δ * (2 * N : ℕ)⌋₊).card : ℝ) := by
    exact_mod_cast hc
  have h1 := mrt_boundary_strip_card N hδ
  have h2 := mrt_boundary_strip_card (2 * N) hδ
  conv at h2 => rhs; rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith

lemma mrt_boundary_range {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : δ ≤ 2)
    {n : ℕ} (hn : n ∈ mrtBoundarySet N δ) : N < n ∧ n ≤ 4 * N := by
  have hn' := mem_union.mp hn
  have hh : ∀ M : ℕ, ⌊δ * (M : ℝ)⌋₊ ≤ 2 * M := by
    intro M
    apply Nat.floor_le_of_le
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right hδ (show (0 : ℝ) ≤ M from Nat.cast_nonneg M)
  rcases hn' with hn' | hn'
  · have hd := mem_Ioc.mp hn'
    exact ⟨hd.1, (hd.2.trans (hh N)).trans (by omega)⟩
  · have hd := mem_Ioc.mp hn'
    have hu := hd.2.trans (hh (2 * N))
    exact ⟨by omega, by omega⟩

theorem mrt_boundary_mean_square (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hb : ∀ n ∈ mrtBoundarySet N δ, ‖b n‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtExponentialPolynomial (mrtBoundarySet N δ)
      (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      96 * Real.exp 1 * (T / (N : ℝ) + 1) * (δ - 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrange : mrtBoundarySet N δ ⊆ Ioc 0 (4 * N) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mrt_boundary_range hN hδ2 hn
    exact mem_Ioc.mpr ⟨by omega, hn2⟩
  have hcoeff : (∑ n ∈ mrtBoundarySet N δ, ‖b n / (n : ℂ)‖ ^ 2) ≤
      3 * (δ - 1) / (N : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ mrtBoundarySet N δ, (1 / (N : ℝ)) ^ 2 := by
        apply sum_le_sum
        intro n hn
        rw [norm_div, Complex.norm_natCast]
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_div₀ (by norm_num) (hb n hn) hNr
          (by exact_mod_cast (mrt_boundary_range hN hδ2 hn).1.le)
      _ = ((mrtBoundarySet N δ).card : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp
      _ ≤ (3 * (δ - 1) * N) * (1 / (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mrt_boundary_card N hδ) (by positivity)
      _ = _ := by field_simp
  apply (mrt_dirichlet_mean_square_subset (mrtBoundarySet N δ) hrange
    (fun n => b n / (n : ℂ)) hT).trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + (4 * N : ℕ)) * (3 * (δ - 1) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = 24 * Real.exp 1 * (T / (N : ℝ) + 4) * (δ - 1) := by
      push_cast
      field_simp; ring
    _ ≤ _ := by
      have hd : 0 ≤ Real.exp 1 * (δ - 1) := mul_nonneg (Real.exp_pos _).le (by linarith)
      have ht := mul_nonneg (div_nonneg hT.le hNr.le) hd
      nlinarith

end TwoPointCorrelations

end OAI
end U19_22
