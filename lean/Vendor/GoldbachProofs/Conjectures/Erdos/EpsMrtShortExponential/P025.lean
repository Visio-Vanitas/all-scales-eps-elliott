import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P019
import Conjectures.Erdos.EpsMrtShortExponential.P020
import Conjectures.Erdos.EpsMrtShortExponential.P021

section U25_0
namespace OAI

namespace TwoPointCorrelations

open Finset Problem337
open scoped Classical

lemma sieve_prime_subset_squarefree (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
  · exact fun p hp => (hP p hp).squarefree

lemma sieve_prime_subset_injective (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (↑P.powerset : Set (Finset ℕ)) := by
  intro S hS T hT hprod
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => hP p (mem_powerset.mp hS hp)
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.mp hT hp)
  calc
    S = (∏ p ∈ S, p).primeFactors := (Nat.primeFactors_prod hSp).symm
    _ = (∏ p ∈ T, p).primeFactors := congrArg Nat.primeFactors hprod
    _ = T := Nat.primeFactors_prod hTp

lemma sieve_prime_subset_weight (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    goldbachSieveDensity N (∏ p ∈ P, p) *
      (∏ p ∈ (∏ p ∈ P, p).primeFactors, (1 - goldbachSieveDensity N p)⁻¹) =
      ∏ p ∈ P, sieveGoldbachWeight N p := by
  rw [(goldbachSieveDensity_isMultiplicative N).map_prod_of_prime P hP,
    Nat.primeFactors_prod hP, ← prod_mul_distrib]
  rfl

lemma sieve_prime_subset_log (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Real.log (∏ p ∈ P, (p : ℝ)) = ∑ p ∈ P, Real.log p := by
  apply Real.log_prod
  intro p hp
  exact_mod_cast (hP p hp).ne_zero

theorem sieve_prime_subset_denominator (N z : ℕ) (hN : 2 ∣ N)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ T ∈ P.powerset with (∏ p ∈ T, p) ≤ z, ∏ p ∈ T, sieveGoldbachWeight N p) ≤
      GoldbachSelberg.denominator N (primorial z) z := by
  let A := P.powerset.filter (fun T => (∏ p ∈ T, p) ≤ z)
  let w := fun d : ℕ => goldbachSieveDensity N d *
    ∏ p ∈ d.primeFactors, (1 - goldbachSieveDensity N p)⁻¹
  have hinj := (sieve_prime_subset_injective P hP).mono (show (↑A : Set (Finset ℕ)) ⊆ ↑P.powerset by
    intro T hT
    exact (mem_filter.mp hT).1)
  have himg : A.image (fun T => ∏ p ∈ T, p) ⊆ (Icc 1 z).filter Squarefree := by
    intro d hd
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hd
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_filter.mp hT).1 hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt
      (prod_pos (fun p hp => (hTp p hp).pos)), (mem_filter.mp hT).2⟩,
      sieve_prime_subset_squarefree T hTp⟩
  have hnonneg (d : ℕ) (_hd : d ∈ (Icc 1 z).filter Squarefree) : 0 ≤ w d := by
    have hroot : 0 ≤ goldbachSieveDensity N d := by
      rw [goldbachSieveDensity_apply]
      positivity
    apply mul_nonneg hroot
    apply prod_nonneg
    intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (sieve_goldbach_density_lt_one hN
      (Nat.mem_primeFactors.mp hp).1).le)
  calc
    _ = ∑ T ∈ A, w (∏ p ∈ T, p) := by
      apply sum_congr rfl
      intro T hT
      exact (sieve_prime_subset_weight N T
        (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hT).1 hp))).symm
    _ = ∑ d ∈ A.image (fun T => ∏ p ∈ T, p), w d := (sum_image hinj).symm
    _ ≤ ∑ d ∈ (Icc 1 z).filter Squarefree, w d :=
      sum_le_sum_of_subset_of_nonneg himg (fun d hd _ => hnonneg d hd)
    _ = _ := by rw [GoldbachSelberg.denominator_primorial, sum_filter]

end TwoPointCorrelations

end OAI
end U25_0

section U25_1
namespace OAI

namespace J970

section

namespace ErdosGlobalFiberBranches

noncomputable def orderIsoOfNatCardEq (α β : Type*) [LinearOrder α] [LinearOrder β]
    [Finite α] [Finite β] (h : Nat.card α = Nat.card β) : α ≃o β := by
  letI := Fintype.ofFinite α
  letI := Fintype.ofFinite β
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq β (by simpa only [Nat.card_eq_fintype_card] using h.symm))

theorem finite_orderIso_unique {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Finite α] (f g : α ≃o β) : f = g := Subsingleton.elim f g

noncomputable def orderIsoOfStrictMonoSurjective {α β : Type*}
    [LinearOrder α] [LinearOrder β] (f : α → β) (hf : StrictMono f)
    (hs : Function.Surjective f) : α ≃o β :=
  { Equiv.ofBijective f ⟨hf.injective,hs⟩ with map_rel_iff' := hf.le_iff_le }

theorem orderIsoOfStrictMonoSurjective_apply {α β : Type*}
    [LinearOrder α] [LinearOrder β] (f : α → β) (hf : StrictMono f)
    (hs : Function.Surjective f) (a : α) :
    orderIsoOfStrictMonoSurjective f hf hs a = f a := rfl

end ErdosGlobalFiberBranches

end

section

open Filter Set
open scoped Topology ContDiff
namespace ErdosLocalFiberGraphs
open ErdosImplicitCurvature

structure FiberCharts (Q : Bivariate) (x L U : ℝ) where
  a : ℝ
  b : ℝ
  left : a < x
  right : x < b
  finite_base : (boundedFiber Q x L U).Finite
  graph : boundedFiber Q x L U → ℝ → ℝ
  tube : boundedFiber Q x L U → Set ℝ
  tube_open : ∀ r, IsOpen (tube r)
  tube_base : ∀ r, (r : ℝ) ∈ tube r
  tube_interior : ∀ r, tube r ⊆ Ioo L U
  tube_disjoint : Pairwise fun r s => Disjoint (tube r) (tube s)
  graph_base : ∀ r, graph r x = r
  graph_smooth : ∀ r, ContDiffOn ℝ 2 (graph r) (Ioo a b)
  graph_inside : ∀ r, ∀ t ∈ Ioo a b, graph r t ∈ tube r
  graph_regular : ∀ r, ∀ t ∈ Ioo a b, peval (partialY Q) t (graph r t) ≠ 0
  zero_iff : ∀ r, ∀ t ∈ Ioo a b, ∀ y ∈ tube r, peval Q t y = 0 ↔ y = graph r t
  coverage : ∀ t ∈ Ioo a b, boundedFiber Q t L U = range (fun r => graph r t)
  ordered : ∀ t ∈ Ioo a b, StrictMono (fun r => graph r t)

theorem exists_bounded_fiber_charts (Q : Bivariate) (x L U : ℝ)
    (hL : peval Q x L ≠ 0) (hU : peval Q x U ≠ 0)
    (hregular : ∀ y ∈ boundedFiber Q x L U, peval (partialY Q) x y ≠ 0) :
    Nonempty (FiberCharts Q x L U) := by
  classical
  let R := boundedFiber Q x L U
  have hR : R.Finite := boundedFiber_finite Q x L U L hL
  let : Fintype R := hR.fintype
  obtain ⟨V,hV,hsep⟩ := hR.t2_separation
  have hcharts (r : R) := exists_local_graph_iff Q x r r.property.2
    (hregular r r.property) (V r ∩ Ioo L U) ((hV r).2.inter isOpen_Ioo)
    ⟨(hV r).1,boundedFiber_interior Q x L U hL hU r.property⟩
  choose a b W f ha hb hWo hrW hWV hbase hC hmem hder hiff using hcharts
  have hWint (r : R) : W r ⊆ Ioo L U := fun y hy => (hWV r hy).2
  have hWd : Pairwise fun r s : R => Disjoint (W r) (W s) := by
    intro r s hrs
    apply (hsep r.property s.property (fun he => hrs (Subtype.ext he))).mono
    · exact fun y hy => (hWV r hy).1
    · exact fun y hy => (hWV s hy).1
  let K := Icc L U \ ⋃ r : R, W r
  have hK : IsCompact K := isCompact_Icc.diff (isOpen_iUnion hWo)
  have hKzero : ∀ y ∈ K, peval Q x y ≠ 0 := by
    intro y hy hzero
    have hyR : y ∈ R := ⟨hy.1,hzero⟩
    exact hy.2 (mem_iUnion.mpr ⟨⟨y,hyR⟩,hrW ⟨y,hyR⟩⟩)
  have hnoextra := compact_nonzero_eventually Q x K hK hKzero
  have hdomains : ∀ᶠ t in 𝓝 x, ∀ r : R, t ∈ Ioo (a r) (b r) :=
    eventually_all.mpr fun r => isOpen_Ioo.mem_nhds ⟨ha r,hb r⟩
  have hcont (r : R) : ContinuousAt (f r) x :=
    (hC r).continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨ha r,hb r⟩)
  have horder : ∀ᶠ t in 𝓝 x, ∀ r s : R, r < s → f r t < f s t := by
    apply eventually_all.mpr
    intro r
    apply eventually_all.mpr
    intro s
    by_cases hrs : r < s
    · have hlt : f r x < f s x := by simpa only [hbase] using (show (r : ℝ) < (s : ℝ) from hrs)
      exact ((hcont r).eventually_lt (hcont s) hlt).mono fun t ht _ => ht
    · exact Eventually.of_forall fun t ht => (hrs ht).elim
  have hN : {t | (∀ r : R, t ∈ Ioo (a r) (b r)) ∧
      (∀ y ∈ K, peval Q t y ≠ 0) ∧ (∀ r s : R, r < s → f r t < f s t)} ∈ 𝓝 x :=
    hdomains.and (hnoextra.and horder)
  obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp hN
  have hs : Ioo (x-eps) (x+eps) ⊆ {t | (∀ r : R, t ∈ Ioo (a r) (b r)) ∧
      (∀ y ∈ K, peval Q t y ≠ 0) ∧ (∀ r s : R, r < s → f r t < f s t)} := by
    simpa only [Real.ball_eq_Ioo] using hball
  refine ⟨{
    a := x-eps
    b := x+eps
    left := by linarith
    right := by linarith
    finite_base := hR, graph := f, tube := W, tube_open := hWo, tube_base := hrW,
    tube_interior := hWint, tube_disjoint := hWd, graph_base := hbase,
    graph_smooth := fun r => (hC r).mono (fun t ht => (hs ht).1 r),
    graph_inside := fun r t ht => hmem r t ((hs ht).1 r),
    graph_regular := fun r t ht => hder r t ((hs ht).1 r),
    zero_iff := fun r t ht => hiff r t ((hs ht).1 r),
    coverage := ?_, ordered := fun t ht => (hs ht).2.2 }⟩
  intro t ht
  ext y
  constructor
  · intro hy
    have hyW : y ∈ ⋃ r : R, W r := by
      by_contra hn
      exact (hs ht).2.1 y ⟨hy.1,hn⟩ hy.2
    obtain ⟨r,hyr⟩ := mem_iUnion.mp hyW
    exact ⟨r,((hiff r t ((hs ht).1 r) y hyr).mp hy.2).symm⟩
  · rintro ⟨r,rfl⟩
    have hfW := hmem r t ((hs ht).1 r)
    exact ⟨Ioo_subset_Icc_self (hWint r hfW),
      (hiff r t ((hs ht).1 r) (f r t) hfW).mpr rfl⟩

end ErdosLocalFiberGraphs

end

section

open Set
namespace ErdosGlobalFiberBranches
open ErdosImplicitCurvature ErdosLocalFiberGraphs

noncomputable def chartOrderIso {Q : Bivariate} {x L U : ℝ}
    (c : FiberCharts Q x L U) (t : ℝ) (ht : t ∈ Ioo c.a c.b) :
    boundedFiber Q x L U ≃o boundedFiber Q t L U := by
  let f : boundedFiber Q x L U → boundedFiber Q t L U := fun r =>
    ⟨c.graph r t,by rw [c.coverage t ht]; exact mem_range_self r⟩
  apply orderIsoOfStrictMonoSurjective f
  · exact fun r s hrs => (c.ordered t ht) hrs
  · intro y
    have hy := (c.coverage t ht).subset y.property
    obtain ⟨r,hr⟩ := hy
    exact ⟨r,Subtype.ext hr⟩

theorem chartOrderIso_val {Q : Bivariate} {x L U : ℝ}
    (c : FiberCharts Q x L U) (t : ℝ) (ht : t ∈ Ioo c.a c.b)
    (r : boundedFiber Q x L U) : (chartOrderIso c t ht r : ℝ) = c.graph r t := rfl

end ErdosGlobalFiberBranches

end

section

open Set Filter
open scoped Topology
namespace ErdosLocalFiberGraphs
open ErdosImplicitCurvature ErdosCriticalGeometry

theorem boundedFiber_card_le_degree (Q : Bivariate) (x L U z : ℝ)
    (hz : peval Q x z ≠ 0) : (boundedFiber Q x L U).ncard ≤ Q.totalDegree := by
  classical
  have hf := boundedFiber_finite Q x L U z hz
  have hp : verticalPolynomial Q x ≠ 0 := by
    intro he
    apply hz
    rw [← verticalPolynomial_eval,he,Polynomial.eval_zero]
  calc
    (boundedFiber Q x L U).ncard = hf.toFinset.card := ncard_eq_toFinset_card _ hf
    _ ≤ (verticalPolynomial Q x).natDegree := Polynomial.card_le_degree_of_subset_roots (by
      intro y hy
      apply (Polynomial.mem_roots hp).mpr
      change (verticalPolynomial Q x).eval y = 0
      exact (verticalPolynomial_eval Q x y).trans (hf.mem_toFinset.mp hy).2)
    _ ≤ (nestedY ℝ Q).natDegree := Polynomial.natDegree_map_le
    _ ≤ Q.totalDegree := nestedY_degree_le ℝ Q

namespace FiberCharts
variable {Q : Bivariate} {x L U : ℝ} (c : FiberCharts Q x L U)

theorem fiber_finite {t : ℝ} (ht : t ∈ Ioo c.a c.b) :
    (boundedFiber Q t L U).Finite := by
  let := c.finite_base.fintype
  rw [c.coverage t ht]
  exact finite_range _

theorem fiber_card_eq {t : ℝ} (ht : t ∈ Ioo c.a c.b) :
    (boundedFiber Q t L U).ncard = (boundedFiber Q x L U).ncard := by
  rw [c.coverage t ht,ncard_range_of_injective (c.ordered t ht).injective,
    Nat.card_coe_set_eq]

theorem unique_root_in_tube (r : boundedFiber Q x L U) {t : ℝ}
    (ht : t ∈ Ioo c.a c.b) :
    ∃! y, y ∈ c.tube r ∧ peval Q t y = 0 := by
  refine ⟨c.graph r t,⟨c.graph_inside r t ht,?_⟩,?_⟩
  · exact (c.zero_iff r t ht _ (c.graph_inside r t ht)).mpr rfl
  · exact fun y hy => (c.zero_iff r t ht y hy.1).mp hy.2

theorem all_roots_regular {t : ℝ} (ht : t ∈ Ioo c.a c.b) :
    ∀ y ∈ boundedFiber Q t L U, peval (partialY Q) t y ≠ 0 := by
  intro y hy
  rw [c.coverage t ht] at hy
  obtain ⟨r,rfl⟩ := hy
  exact c.graph_regular r t ht
end FiberCharts

theorem locally_constant_fiber_card (Q : Bivariate) (x L U : ℝ)
    (hL : peval Q x L ≠ 0) (hU : peval Q x U ≠ 0)
    (hregular : ∀ y ∈ boundedFiber Q x L U, peval (partialY Q) x y ≠ 0) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ ∀ t ∈ Ioo a b,
      (boundedFiber Q t L U).Finite ∧
      (boundedFiber Q t L U).ncard = (boundedFiber Q x L U).ncard := by
  obtain ⟨c⟩ := exists_bounded_fiber_charts Q x L U hL hU hregular
  exact ⟨c.a,c.b,c.left,c.right,fun t ht => ⟨c.fiber_finite ht,c.fiber_card_eq ht⟩⟩

end ErdosLocalFiberGraphs

end

section

open Set Filter
open scoped Topology
namespace ErdosLocalFiberGraphs
open ErdosImplicitCurvature ErdosDivisibleInflection

def regularParameters (Q : Bivariate) (L U : ℝ) : Set ℝ :=
  {x | peval Q x L ≠ 0 ∧ peval Q x U ≠ 0 ∧
    ∀ y ∈ boundedFiber Q x L U, peval (partialY Q) x y ≠ 0}

theorem continuous_horizontal_eval (Q : Bivariate) (y : ℝ) :
    Continuous (fun t => peval Q t y) := by
  change Continuous (planeEval Q ∘ (fun t : ℝ => (t,y)))
  exact (contDiff_planeEval Q 0).continuous.comp (continuous_id.prodMk continuous_const)

theorem regularParameters_isOpen (Q : Bivariate) (L U : ℝ) :
    IsOpen (regularParameters Q L U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨c⟩ := exists_bounded_fiber_charts Q x L U hx.1 hx.2.1 hx.2.2
  have hleft := (continuous_horizontal_eval Q L).continuousAt.eventually_ne hx.1
  have hright := (continuous_horizontal_eval Q U).continuousAt.eventually_ne hx.2.1
  filter_upwards [hleft,hright,isOpen_Ioo.mem_nhds ⟨c.left,c.right⟩] with t htL htU ht
  exact ⟨htL,htU,c.all_roots_regular ht⟩

theorem fiber_card_eventually_eq (Q : Bivariate) (L U : ℝ) {x : ℝ}
    (hx : x ∈ regularParameters Q L U) :
    ∀ᶠ t in 𝓝 x, (boundedFiber Q t L U).ncard = (boundedFiber Q x L U).ncard := by
  obtain ⟨a,b,ha,hb,h⟩ := locally_constant_fiber_card Q x L U hx.1 hx.2.1 hx.2.2
  filter_upwards [isOpen_Ioo.mem_nhds ⟨ha,hb⟩] with t ht
  exact (h t ht).2

end ErdosLocalFiberGraphs

end

section

open Set Filter
open scoped Topology
namespace ErdosGlobalFiberBranches
open ErdosImplicitCurvature ErdosLocalFiberGraphs

theorem continuousOn_fiber_card (Q : Bivariate) (L U : ℝ) (I : Set ℝ)
    (hI : I ⊆ regularParameters Q L U) :
    ContinuousOn (fun x => (boundedFiber Q x L U).ncard) I := by
  intro x hx
  have he : (fun t => (boundedFiber Q t L U).ncard) =ᶠ[𝓝 x]
      (fun _ => (boundedFiber Q x L U).ncard) := fiber_card_eventually_eq Q L U (hI hx)
  have hc : ContinuousAt (fun t => (boundedFiber Q t L U).ncard) x :=
    continuousAt_const.congr he.symm
  exact hc.continuousWithinAt

theorem fiber_card_eq_on_preconnected (Q : Bivariate) (L U : ℝ) (I : Set ℝ)
    (hconn : IsPreconnected I) (hI : I ⊆ regularParameters Q L U)
    {x t : ℝ} (hx : x ∈ I) (ht : t ∈ I) :
    (boundedFiber Q x L U).ncard = (boundedFiber Q t L U).ncard :=
  hconn.constant (continuousOn_fiber_card Q L U I hI) hx ht

end ErdosGlobalFiberBranches

end

end J970

end OAI
end U25_1

section U25_2
namespace OAI

namespace J970

section

namespace ErdosDivisibleInflection

open ErdosCriticalGeometry ErdosImplicitCurvature

noncomputable def swapVars (R : Type*) [CommSemiring R] : MV R ≃ₐ[R] MV R :=
  MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)

theorem swap_twice (R : Type*) [CommSemiring R] (Q : MV R) :
    swapVars R (swapVars R Q) = Q := by
  simpa [swapVars] using (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).apply_symm_apply Q

theorem nestedX_swap (R : Type*) [CommSemiring R] (Q : MV R) :
    nestedX R (swapVars R Q) = nestedY R Q := rfl

theorem nestedY_swap (R : Type*) [CommSemiring R] (Q : MV R) :
    nestedY R (swapVars R Q) = nestedX R Q := by
  change nestedX R (swapVars R (swapVars R Q)) = _
  rw [swap_twice]

theorem partial_zero_swap (R : Type*) [CommSemiring R] (Q : MV R) :
    MvPolynomial.pderiv 0 (swapVars R Q) = swapVars R (MvPolynomial.pderiv 1 Q) := by
  apply (nestedX R).injective
  rw [nestedX_partial_zero,nestedX_swap,nestedX_swap,nestedY_partial_one]

theorem partial_one_swap (R : Type*) [CommSemiring R] (Q : MV R) :
    MvPolynomial.pderiv 1 (swapVars R Q) = swapVars R (MvPolynomial.pderiv 0 Q) := by
  apply (nestedY R).injective
  rw [nestedY_partial_one,nestedY_swap,nestedY_swap,nestedX_partial_zero]

theorem eval_swap (R : Type*) [CommSemiring R] (Q : MV R) (x y : R) :
    MvPolynomial.eval ![x,y] (swapVars R Q) = MvPolynomial.eval ![y,x] Q := by
  have h1 := eval_nestedX R (swapVars R Q) x y
  rw [nestedX_swap] at h1
  exact h1.symm.trans (eval_nestedY R Q y x)

theorem peval_swap (Q : MV ℝ) (x y : ℝ) : peval (swapVars ℝ Q) x y = peval Q y x := by
  rw [peval_eq_eval_pair,peval_eq_eval_pair,eval_swap]

theorem complexify_swap (Q : MV ℝ) : complexify (swapVars ℝ Q) = swapVars ℂ (complexify Q) := by
  simp only [complexify,swapVars,MvPolynomial.renameEquiv_apply,MvPolynomial.map_rename]

theorem mixed_partials_complex (Q : MV ℂ) :
    MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 Q) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 Q) := by
  classical
  ext m
  simp [MvPolynomial.coeff_pderiv,add_assoc,add_left_comm,add_comm,mul_left_comm,mul_comm]

theorem inflection_swap (Q : MV ℂ) : inflection (swapVars ℂ Q) = swapVars ℂ (inflection Q) := by
  unfold inflection
  simp only [partial_zero_swap,partial_one_swap,mixed_partials_complex,map_add,map_mul,map_pow]
  have hC : swapVars ℂ (MvPolynomial.C (-2 : ℂ)) = MvPolynomial.C (-2 : ℂ) := by simp [swapVars]
  rw [hC]
  ring

theorem complex_divisibility_swap (Q : MV ℝ)
    (hdiv : complexify Q ∣ inflection (complexify Q)) :
    complexify (swapVars ℝ Q) ∣ inflection (complexify (swapVars ℝ Q)) := by
  rw [complexify_swap,inflection_swap]
  exact map_dvd (swapVars ℂ).toRingHom hdiv

end ErdosDivisibleInflection

end

section

namespace ErdosDivisibleInflection

open ErdosCriticalGeometry ErdosImplicitCurvature

theorem no_regular_y_point (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) (hdiv : complexify Q ∣ inflection (complexify Q))
    (x y : ℝ) (hzero : peval Q x y = 0) (hy : peval (partialY Q) x y ≠ 0) : False := by
  obtain ⟨a,b,f,hax,hxb,hfx,hf,hcurve,hfy⟩ := exists_local_real_graph Q x y hzero hy
  have hsecond := zero_second_derivative_on_divisible_graph Q f a b hdiv hf hcurve hfy
  obtain ⟨A,B,haffine⟩ := affine_of_second_derivative_zero f a b x ⟨hax,hxb⟩ hf hsecond
  have hdegC : 1 < (complexify Q).totalDegree := by rwa [complexify_totalDegree]
  apply no_affine_interval (complexify Q) hQ hdegC (A : ℂ) (B : ℂ) a b (hax.trans hxb)
  intro t ht
  have hz := hcurve t ht
  rw [haffine t ht] at hz
  have hc := complexify_eval Q t (A*t+B)
  rw [← peval_eq_eval_pair,hz] at hc
  simpa only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_zero] using hc

theorem no_regular_x_point (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) (hdiv : complexify Q ∣ inflection (complexify Q))
    (x y : ℝ) (hzero : peval Q x y = 0) (hx : peval (partialX Q) x y ≠ 0) : False := by
  have hirr : Irreducible (complexify (swapVars ℝ Q)) := by
    rw [complexify_swap]
    exact (MulEquiv.irreducible_iff (swapVars ℂ).toMulEquiv).mpr hQ
  have hd : 1 < (swapVars ℝ Q).totalDegree := by
    simpa only [swapVars,MvPolynomial.totalDegree_renameEquiv] using hdeg
  have hz : peval (swapVars ℝ Q) y x = 0 := by rw [peval_swap]; exact hzero
  have hpart : peval (partialY (swapVars ℝ Q)) y x ≠ 0 := by
    change peval (MvPolynomial.pderiv 1 (swapVars ℝ Q)) y x ≠ 0
    rw [partial_one_swap,peval_swap]
    exact hx
  exact no_regular_y_point (swapVars ℝ Q) hirr hd (complex_divisibility_swap Q hdiv) y x hz hpart

theorem no_real_regular_point_of_divisible_inflection (Q : MV ℝ)
    (hQ : Irreducible (complexify Q)) (hdeg : 1 < Q.totalDegree)
    (hdiv : complexify Q ∣ inflection (complexify Q)) (x y : ℝ)
    (hzero : peval Q x y = 0)
    (hregular : peval (partialX Q) x y ≠ 0 ∨ peval (partialY Q) x y ≠ 0) : False := by
  rcases hregular with hx | hy
  · exact no_regular_x_point Q hQ hdeg hdiv x y hzero hx
  · exact no_regular_y_point Q hQ hdeg hdiv x y hzero hy

theorem divisible_inflection_gradient_zero (Q : MV ℝ)
    (hQ : Irreducible (complexify Q)) (hdeg : 1 < Q.totalDegree)
    (hdiv : complexify Q ∣ inflection (complexify Q)) (x y : ℝ)
    (hzero : peval Q x y = 0) :
    peval (partialX Q) x y = 0 ∧ peval (partialY Q) x y = 0 := by
  constructor
  · by_contra hx
    exact no_regular_x_point Q hQ hdeg hdiv x y hzero hx
  · by_contra hy
    exact no_regular_y_point Q hQ hdeg hdiv x y hzero hy

theorem real_divisible_inflection_gradient_zero (Q : MV ℝ)
    (hQ : Irreducible (complexify Q)) (hdeg : 1 < Q.totalDegree)
    (hdiv : Q ∣ inflectionPolynomial Q) (x y : ℝ) (hzero : peval Q x y = 0) :
    peval (partialX Q) x y = 0 ∧ peval (partialY Q) x y = 0 :=
  divisible_inflection_gradient_zero Q hQ hdeg (real_divisibility_to_complex Q hdiv) x y hzero

end ErdosDivisibleInflection

end

end J970

end OAI
end U25_2

section U25_3
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical ComplexConjugate

noncomputable def mrtCharacterFourierCoefficient {q : ℕ} [NeZero q]
    (A : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ b : ZMod q, A b * conj (χ b)

lemma mrt_character_fourier_kernel {q : ℕ} [NeZero q] (b z : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, conj (χ b) * χ z) =
      if b = z then if IsUnit z then (q.totient : ℂ) else 0 else 0 := by
  by_cases hb : IsUnit b
  · simp_rw [character_conj_unit _ hb]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb z]
    by_cases he : b = z
    · subst z
      simp [hb]
    · simp [he]
  · have hz (χ : DirichletCharacter ℂ q) : χ b = 0 := χ.map_nonunit hb
    simp only [hz, map_zero, zero_mul, sum_const_zero]
    by_cases he : b = z
    · subst z
      simp [hb]
    · simp [he]

theorem mrt_character_fourier_inversion {q : ℕ} [NeZero q]
    (A : ZMod q → ℂ) (z : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, mrtCharacterFourierCoefficient A χ * χ z) =
      if IsUnit z then A z else 0 := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have he (χ : DirichletCharacter ℂ q) : mrtCharacterFourierCoefficient A χ * χ z =
      (q.totient : ℂ)⁻¹ * ∑ b : ZMod q, A b * (conj (χ b) * χ z) := by
    unfold mrtCharacterFourierCoefficient
    rw [mul_assoc, sum_mul]
    congr 1
    apply sum_congr rfl
    intro b _
    ring
  calc
    _ = (q.totient : ℂ)⁻¹ * ∑ b : ZMod q, A b *
        ∑ χ : DirichletCharacter ℂ q, conj (χ b) * χ z := by
      simp_rw [he]
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ = (q.totient : ℂ)⁻¹ *
        (A z * (if IsUnit z then (q.totient : ℂ) else 0)) := by
      simp only [mrt_character_fourier_kernel, mul_ite, mul_zero]
      rw [sum_eq_single z]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    _ = _ := by
      by_cases hz : IsUnit z <;> simp [hz, hφ, mul_comm]

lemma mrt_character_coefficient_conj {q : ℕ} [NeZero q]
    (A : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) :
    conj (mrtCharacterFourierCoefficient A χ) =
      (q.totient : ℂ)⁻¹ * ∑ b : ZMod q, conj (A b) * χ b := by
  simp only [mrtCharacterFourierCoefficient, map_mul, map_inv₀, map_sum,
    map_natCast, Complex.conj_conj]

theorem mrt_character_fourier_parseval {q : ℕ} [NeZero q] (A : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖mrtCharacterFourierCoefficient A χ‖ ^ 2) =
      (q.totient : ℝ)⁻¹ * ∑ b : ZMod q, if IsUnit b then ‖A b‖ ^ 2 else 0 := by
  have he (χ : DirichletCharacter ℂ q) :
      mrtCharacterFourierCoefficient A χ * conj (mrtCharacterFourierCoefficient A χ) =
      (q.totient : ℂ)⁻¹ * ∑ b : ZMod q,
        conj (A b) * (mrtCharacterFourierCoefficient A χ * χ b) := by
    rw [mrt_character_coefficient_conj]
    calc
      _ = (q.totient : ℂ)⁻¹ *
          (mrtCharacterFourierCoefficient A χ * ∑ b : ZMod q, conj (A b) * χ b) := by ring
      _ = _ := by
        rw [mul_sum]
        congr 1
        apply sum_congr rfl
        intro b _
        ring
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ χ : DirichletCharacter ℂ q,
        mrtCharacterFourierCoefficient A χ * conj (mrtCharacterFourierCoefficient A χ) := by
      apply sum_congr rfl
      intro χ _
      exact (Complex.mul_conj' _).symm
    _ = (q.totient : ℂ)⁻¹ * ∑ b : ZMod q, conj (A b) *
        ∑ χ : DirichletCharacter ℂ q, mrtCharacterFourierCoefficient A χ * χ b := by
      simp_rw [he]
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ = (q.totient : ℂ)⁻¹ * ∑ b : ZMod q,
        conj (A b) * (if IsUnit b then A b else 0) := by
      simp only [mrt_character_fourier_inversion]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro b _
      by_cases hb : IsUnit b
      · simpa only [hb, ite_true, Complex.ofReal_pow] using Complex.conj_mul' (A b)
      · simp [hb]

theorem mrt_character_fourier_l1 {q : ℕ} [NeZero q] (A : ZMod q → ℂ)
    (hA : ∀ b, ‖A b‖ ≤ 1) :
    (∑ χ : DirichletCharacter ℂ q, ‖mrtCharacterFourierCoefficient A χ‖) ≤
      Real.sqrt (q : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (DirichletCharacter ℂ q))
    (fun _ => (1 : ℝ)) (fun χ => ‖mrtCharacterFourierCoefficient A χ‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard] at hc
  rw [mrt_character_fourier_parseval, ← mul_assoc, mul_inv_cancel₀ hφ.ne', one_mul] at hc
  have hm : (∑ b : ZMod q, if IsUnit b then ‖A b‖ ^ 2 else 0) ≤ (q : ℝ) := by
    calc
      _ ≤ ∑ _b : ZMod q, (1 : ℝ) := by
        apply sum_le_sum
        intro b _
        by_cases hb : IsUnit b
        · simp only [hb, ite_true]
          nlinarith [norm_nonneg (A b), hA b]
        · simp [hb]
      _ = _ := by simp [ZMod.card]
  have hs := hc.trans hm
  have hn : 0 ≤ ∑ χ : DirichletCharacter ℂ q, ‖mrtCharacterFourierCoefficient A χ‖ :=
    sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q), Real.sqrt_nonneg (q : ℝ)]

noncomputable def mrtAdditiveCharacterCoefficient (q : ℕ) [NeZero q] (r : ℤ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  mrtCharacterFourierCoefficient (fun b : ZMod q => additiveCharacter ((r : ℝ) / q) b.val) χ

theorem mrt_additive_character_inversion (q : ℕ) [NeZero q] (r : ℤ) (z : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, mrtAdditiveCharacterCoefficient q r χ * χ z) =
      if IsUnit z then additiveCharacter ((r : ℝ) / q) z.val else 0 :=
  mrt_character_fourier_inversion _ z

theorem mrt_additive_character_l1 (q : ℕ) [NeZero q] (r : ℤ) :
    (∑ χ : DirichletCharacter ℂ q, ‖mrtAdditiveCharacterCoefficient q r χ‖) ≤
      Real.sqrt (q : ℝ) := by
  apply mrt_character_fourier_l1
  intro b
  exact (norm_additiveCharacter _ _).le

end TwoPointCorrelations

end OAI
end U25_3

section U25_4
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_correction_prefix (f : ℕ → ℂ) (hf : Multiplicative f) (hf1 : f 1 = 1)
    (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n) =
      ∑ d ∈ Icc 1 N, mrtCorrection f d * ∑ n ∈ Icc 1 (N / d), mrtCompletePart f n := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
        mrtCorrection f p.1 * mrtCompletePart f p.2 := by
      apply sum_congr rfl
      intro n hn
      rw [Nat.sum_divisorsAntidiagonal (fun d m => mrtCorrection f d * mrtCompletePart f m)]
      exact mrt_multiplicative_divisor_sum f hf hf1 (mem_Icc.mp hn).1
    _ = _ := by
      rw [halasz_sum_divisorsAntidiagonal (fun d n => mrtCorrection f d * mrtCompletePart f n),
        halasz_hyperbola_rows (fun d n => mrtCorrection f d * mrtCompletePart f n)]
      exact sum_congr rfl (fun d _ => (mul_sum _ _ _).symm)

theorem halasz_correction_mean_bound (f : ℕ → ℂ) (hf : Multiplicative f)
    (hbound : OneBounded f) (hf1 : f 1 = 1) (N W : ℕ) (hW : 0 < W)
    (A : ℝ) (hA : 0 ≤ A)
    (hmean : ∀ d ∈ Icc 1 N, d ≤ W →
      ‖∑ n ∈ Icc 1 (N / d), mrtCompletePart f n‖ ≤ A * ((N / d : ℕ) : ℝ)) :
    ‖∑ n ∈ Icc 1 N, f n‖ ≤
      mrtCorrectionBound * N * (A + (W : ℝ) ^ (-(1 / 4 : ℝ))) := by
  let S := (Icc 1 N).filter (fun d => d ≤ W)
  let U := (Icc 1 N).filter (fun d => ¬d ≤ W)
  let a := fun d : ℕ => mrtCorrection f d * ∑ n ∈ Icc 1 (N / d), mrtCompletePart f n
  have hsplit : (∑ n ∈ Icc 1 N, f n) = (∑ d ∈ S, a d) + ∑ d ∈ U, a d := by
    rw [halasz_correction_prefix f hf hf1]
    exact (sum_filter_add_sum_filter_not (Icc 1 N) (fun d => d ≤ W) a).symm
  have hs : ‖∑ d ∈ S, a d‖ ≤ (A * N) * ∑ d ∈ S, ‖mrtCorrection f d‖ / (d : ℝ) := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hdN, hdW⟩ := mem_filter.mp hd
    rw [show a d = mrtCorrection f d * ∑ n ∈ Icc 1 (N / d), mrtCompletePart f n from rfl, norm_mul]
    calc
      _ ≤ ‖mrtCorrection f d‖ * (A * ((N / d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hmean d hdN hdW) (norm_nonneg _)
      _ ≤ ‖mrtCorrection f d‖ * (A * ((N : ℝ) / d)) := by
        gcongr
        exact Nat.cast_div_le
      _ = _ := by ring
  have hu : ‖∑ d ∈ U, a d‖ ≤ (N : ℝ) * ∑ d ∈ U, ‖mrtCorrection f d‖ / (d : ℝ) := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    rw [show a d = mrtCorrection f d * ∑ n ∈ Icc 1 (N / d), mrtCompletePart f n from rfl, norm_mul]
    calc
      _ ≤ ‖mrtCorrection f d‖ * ((N / d : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left
          (halasz_bounded_prefix_norm _ (mrtCompletePart_oneBounded f hbound) _) (norm_nonneg _)
      _ ≤ ‖mrtCorrection f d‖ * ((N : ℝ) / d) :=
        mul_le_mul_of_nonneg_left Nat.cast_div_le (norm_nonneg _)
      _ = _ := by ring
  have hsmass : (∑ d ∈ S, ‖mrtCorrection f d‖ / (d : ℝ)) ≤ mrtCorrectionBound := by
    simpa using mrt_correction_tail_bound f hbound hf1 (W := 1) (by norm_num) S
      (fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).1)
  have humass := mrt_correction_tail_bound f hbound hf1 hW U
    (fun d hd => Nat.le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hd).2))
  calc
    _ ≤ ‖∑ d ∈ S, a d‖ + ‖∑ d ∈ U, a d‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ (A * N) * (∑ d ∈ S, ‖mrtCorrection f d‖ / (d : ℝ)) +
        (N : ℝ) * (∑ d ∈ U, ‖mrtCorrection f d‖ / (d : ℝ)) := add_le_add hs hu
    _ ≤ (A * N) * mrtCorrectionBound +
        (N : ℝ) * (mrtCorrectionBound * (W : ℝ) ^ (-(1 / 4 : ℝ))) := by gcongr
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U25_4

section U25_5
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszPrimeConvolution (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ p ∈ (Icc 1 N).filter Nat.Prime,
    (Real.log (p : ℝ) : ℂ) * f p * (∑ m ∈ Icc 1 (N / p), f m)

lemma halasz_log_sum_rows (f : ℕ → ℂ)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) =
      ∑ d ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt d : ℂ) * f d *
        (∑ m ∈ Icc 1 (N / d), f m) := by
  rw [halasz_logarithmic_sum f hf N, halasz_hyperbola_rows
    (fun a b => (ArithmeticFunction.vonMangoldt a : ℂ) * f a * f b) N]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]

lemma halasz_prime_convolution_difference (f : ℕ → ℂ)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) - halaszPrimeConvolution f N =
      ∑ d ∈ Icc 1 N, (halaszPrimePowerWeight d : ℂ) * f d *
        (∑ m ∈ Icc 1 (N / d), f m) := by
  rw [halasz_log_sum_rows f hf N, halaszPrimeConvolution, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.Prime
  · simp [hd, halaszPrimePowerWeight, ArithmeticFunction.vonMangoldt_apply_prime hd]
  · simp [hd, halaszPrimePowerWeight]

theorem halasz_log_sum_prime_error (f : ℕ → ℂ) (hbound : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    ‖(∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) - halaszPrimeConvolution f N‖ ≤
      (N : ℝ) * halaszPrimePowerConstant := by
  rw [halasz_prime_convolution_difference f hmul N]
  exact halasz_prime_power_error f hbound N

theorem halasz_prime_convolution_mean_bound (f : ℕ → ℂ) (hbound : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖halaszPrimeConvolution f N‖ + (halaszPrimePowerConstant + 1) * (N : ℝ) := by
  have he := halasz_log_sum_prime_error f hbound hmul N
  have ht := norm_add_le (halaszPrimeConvolution f N)
    ((∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) - halaszPrimeConvolution f N)
  rw [add_sub_cancel] at ht
  have hh := halasz_logarithmic_mean_bound f hbound N hN
  linarith

end TwoPointCorrelations

end OAI
end U25_5

section U25_6
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszPrimePowerLog (n : ℕ) : ℝ :=
  if IsPrimePow n then 2 * Real.log n else 0

lemma halaszPrimePowerLog_nonneg (n : ℕ) : 0 ≤ halaszPrimePowerLog n := by
  unfold halaszPrimePowerLog
  split_ifs with h
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast h.one_lt.le))
  · exact le_rfl

lemma halasz_log_factorization (n : ℕ) (hn : n ≠ 0) :
    Real.log n = ∑ p ∈ n.factorization.support, Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by
  have he := Nat.prod_factorization_pow_eq_self hn
  calc
    _ = Real.log ((n.factorization.prod (fun p k => p ^ k) : ℕ) : ℝ) := by rw [he]
    _ = Real.log (∏ p ∈ n.factorization.support, ((p ^ n.factorization p : ℕ) : ℝ)) := by
      simp only [Finsupp.prod, Nat.cast_prod]
    _ = _ := Real.log_prod (fun p hp => by
      exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors
        (by simpa only [Nat.support_factorization] using hp)).ne_zero)

lemma halasz_unit_correction_log_bound (F : ℕ → ℂ) (hF : OneBounded F) (n : ℕ) :
    ‖halaszUnitCorrection F n‖ * Real.log n ≤
      ∑ d ∈ n.divisors, halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ := by
  by_cases hn : n = 0
  · subst n
    simp
  let S := n.factorization.support
  let v := fun p => p ^ n.factorization p
  have hp (p : ℕ) (h : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa only [S, Nat.support_factorization] using h)
  have hk (p : ℕ) (h : p ∈ S) : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have hpower (p : ℕ) (h : p ∈ S) : IsPrimePow (v p) :=
    ⟨p, n.factorization p, (hp p h).prime, hk p h, rfl⟩
  have hvpos (p : ℕ) (h : p ∈ S) : 0 < v p := pow_pos (hp p h).pos _
  have hnorm (p : ℕ) (h : p ∈ S) :
      ‖halaszUnitCorrection F n‖ ≤ 2 * ‖halaszUnitCorrection F (n / v p)‖ := by
    have hquot : 0 < n / v p := Nat.ordCompl_pos p hn
    have hcop := (Nat.coprime_ordCompl (hp p h) hn).pow_left (n.factorization p)
    have he := fromPrimePowers_multiplicative (halaszUnitCorrectionLocal F)
      (v p) (n / v p) (hvpos p h) hquot hcop
    change halaszUnitCorrection F (v p * (n / v p)) =
      halaszUnitCorrection F (v p) * halaszUnitCorrection F (n / v p) at he
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at he
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by rw [halasz_unit_correction_prime_pow F (hp p h)];
          exact halasz_unit_correction_local_bound F hF (hp p h) (hk p h)) (norm_nonneg _)
  have hinj : Set.InjOn v (S : Set ℕ) := by
    intro p hpS q hqS he
    exact ((hp p hpS).pow_inj' (hp q hqS) (hk p hpS).ne' (hk q hqS).ne' he).1
  have hsub : S.image v ⊆ n.divisors.filter IsPrimePow := by
    intro d hd
    obtain ⟨p, hpS, rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.ordProj_dvd n p, hn⟩, hpower p hpS⟩
  calc
    _ = ∑ p ∈ S, ‖halaszUnitCorrection F n‖ * Real.log (v p) := by
      rw [halasz_log_factorization n hn, mul_sum]
    _ ≤ ∑ p ∈ S, halaszPrimePowerLog (v p) * ‖halaszUnitCorrection F (n / v p)‖ := by
      apply sum_le_sum
      intro p hpS
      rw [halaszPrimePowerLog, ite_eq_left (hpower p hpS)]
      have hl : 0 ≤ Real.log (v p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (hpower p hpS).one_lt.le)
      nlinarith [mul_le_mul_of_nonneg_right (hnorm p hpS) hl]
    _ = ∑ d ∈ S.image v, halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ :=
      (sum_image (f := fun d : ℕ => halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖) hinj).symm
    _ ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
        halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => mul_nonneg
        (halaszPrimePowerLog_nonneg d) (norm_nonneg _))
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : IsPrimePow d <;> simp [halaszPrimePowerLog, hd]

end TwoPointCorrelations

end OAI
end U25_6

section U25_7
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma sieve_boundary_numerator (X T C C₀ B : ℝ) (R : ℕ)
    (hX : 1 ≤ X) (hT : 1 ≤ T) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hB : 0 ≤ B) (hBexp : B ≤ Real.exp (3 * X)) (hR : (R : ℝ) ≤ C * T) :
    C₀ * (R + 1 : ℕ) * B ^ R ≤ Real.exp ((C₀ + 4 * C) * X * T) := by
  have hXT : 1 ≤ X * T := by nlinarith
  have hpow : B ^ R ≤ Real.exp ((R : ℝ) * (3 * X)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hB hBexp R
  have hRexp : (R + 1 : ℕ) ≤ Real.exp (R : ℝ) := by
    exact_mod_cast Real.add_one_le_exp (R : ℝ)
  have hCexp : C₀ ≤ Real.exp C₀ := by linarith [Real.add_one_le_exp C₀]
  calc
    _ ≤ Real.exp C₀ * Real.exp (R : ℝ) * Real.exp ((R : ℝ) * (3 * X)) := by
      gcongr
    _ = Real.exp (C₀ + (R : ℝ) + (R : ℝ) * (3 * X)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h₀ : C₀ ≤ C₀ * (X * T) := by nlinarith
      have h₁ : (R : ℝ) ≤ C * X * T := by
        have hh := mul_le_mul_of_nonneg_left hX (mul_nonneg hC (by linarith : 0 ≤ T))
        nlinarith
      have h₂ := mul_le_mul_of_nonneg_right hR (show 0 ≤ 3 * X by linarith)
      nlinarith

lemma sieve_base_le_exp (X Y n : ℝ) (hX : 1 ≤ X)
    (hY : 0 ≤ Y) (_hn : 0 ≤ n) (hnY : n ≤ Y) (hYexp : Y ≤ Real.exp X) :
    n * Y + 1 ≤ Real.exp (3 * X) := by
  have he : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have he₂ : 1 ≤ Real.exp (2 * X) := Real.one_le_exp (by linarith)
  calc
    _ ≤ Real.exp X * Real.exp X + 1 := by
      gcongr
      exact hnY.trans hYexp
    _ = Real.exp (2 * X) + 1 := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (2 * X) * Real.exp X := by nlinarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem eventually_sieve_boundary_cost (C C₀ : ℝ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (Y n : ℝ) (N R : ℕ),
      0 ≤ Y → 0 ≤ n → n ≤ Y → Y ≤ Real.exp (L ^ (99 / 100 : ℝ)) →
      (R : ℝ) ≤ C * Real.log L →
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      C₀ / (N : ℝ) * (R + 1 : ℕ) * (n * Y + 1) ^ R ≤ L ^ (-100 : ℝ) := by
  have hK : 0 ≤ C₀ + 4 * C + 1 := by positivity
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    eventually_sieve_boundary_exponent (C₀ + 4 * C + 1) hK] with L hL hsmall
  intro Y n N R hY hn hnY hYexp hR hN
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hX : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL₁ (by norm_num)
  have hXT : 1 ≤ L ^ (99 / 100 : ℝ) * Real.log L := by nlinarith
  have hnum := sieve_boundary_numerator (L ^ (99 / 100 : ℝ)) (Real.log L) C C₀
    (n * Y + 1) R hX hlog hC hC₀ (by positivity)
    (sieve_base_le_exp _ _ _ hX hY hn hnY hYexp) hR
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hdiv : (1 / (N : ℝ)) ≤ 2 * Real.exp (-(L ^ (199 / 200 : ℝ))) := by
    apply (div_le_iff₀ hNp).mpr
    have hh := mul_le_mul_of_nonneg_left hN
      (show 0 ≤ 2 * Real.exp (-(L ^ (199 / 200 : ℝ))) by positivity)
    have hc : (2 * Real.exp (-(L ^ (199 / 200 : ℝ)))) *
        ((1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ))) = 1 := by
      calc
        _ = Real.exp (-(L ^ (199 / 200 : ℝ))) *
            Real.exp (L ^ (199 / 200 : ℝ)) := by ring
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hc] at hh
    nlinarith only [hh]
  calc
    _ = (C₀ * (R + 1 : ℕ) * (n * Y + 1) ^ R) * (1 / (N : ℝ)) := by ring
    _ ≤ Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
        (2 * Real.exp (-(L ^ (199 / 200 : ℝ)))) := by gcongr
    _ ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) *
        Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
          Real.exp (-(L ^ (199 / 200 : ℝ))) := by
      have he : 2 ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) := by
        linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ) * Real.log L)]
      calc
        _ = 2 * (Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
            Real.exp (-(L ^ (199 / 200 : ℝ)))) := by ring
        _ ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) *
            (Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
              Real.exp (-(L ^ (199 / 200 : ℝ)))) :=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ = _ := by ring
    _ = Real.exp ((C₀ + 4 * C + 1) * L ^ (99 / 100 : ℝ) * Real.log L -
        L ^ (199 / 200 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := hsmall

end TwoPointCorrelations

end OAI
end U25_7

section U25_8
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime

def PrimeReciprocalInput : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C

lemma sievePrimesUpTo_prime (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2

lemma sievePrimesUpTo_le (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
    (hp : p ∈ sievePrimesUpTo y) : (p : ℝ) ≤ y := by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)

lemma sievePrimesUpTo_card_le (y : ℝ) (hy : 0 ≤ y) :
    ((sievePrimesUpTo y).card : ℝ) ≤ y := by
  have hs : sievePrimesUpTo y ⊆ Icc 1 ⌊y⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(sievePrimesUpTo_prime y p hp).pos,
      mem_Iic.mp (mem_filter.mp hp).1⟩
  have hc : (sievePrimesUpTo y).card ≤ ⌊y⌋₊ := by
    simpa using card_le_card hs
  exact (show ((sievePrimesUpTo y).card : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hc).trans
    (Nat.floor_le hy)

theorem PrimeReciprocalInput.rough_scale (hM : PrimeReciprocalInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      (99 / 100 : ℝ) * Real.log L - C ≤
        ∑ p ∈ sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))), 1 / (p : ℝ) ∧
      (∑ p ∈ sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))), 1 / (p : ℝ)) ≤
        (5 / 4 : ℝ) * Real.log L := by
  obtain ⟨C, hC⟩ := hM
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨C, hC₀, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (4 * C + 1))] with L hL
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by linarith)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hlog : 4 * C + 1 ≤ Real.log L := by
    rw [← Real.log_exp (4 * C + 1)]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hX : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL₁ (by norm_num)
  have hy : 2 ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
    linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ))]
  have hm := abs_le.mp (hC (Real.exp (L ^ (99 / 100 : ℝ))) hy)
  rw [Real.log_exp, Real.log_rpow hLp] at hm
  constructor <;> linarith [Real.log_nonneg hL₁]

end TwoPointCorrelations

end OAI
end U25_8

section U25_9
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingCharacteristicFactor (p : ℕ) (t : ℝ) : ℝ :=
  1 - 8 * (1 - Real.cos (t * Real.log p)) / (5 * ((p : ℝ) + 4))

noncomputable def paddingCharacteristic (Q : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ p ∈ Q, paddingCharacteristicFactor p t

noncomputable def paddingOscillation (Q : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ Q, (1 - Real.cos (t * Real.log p)) / p

lemma one_sub_cos_bounds (x : ℝ) : 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ 2 := by
  constructor <;> linarith [Real.cos_le_one x, Real.neg_one_le_cos x]

lemma paddingCharacteristicFactor_bounds (p : ℕ) (hp : 2 ≤ p) (t : ℝ) :
    7 / 15 ≤ paddingCharacteristicFactor p t ∧ paddingCharacteristicFactor p t ≤ 1 := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < 5 * ((p : ℝ) + 4) := by positivity
  have hb := one_sub_cos_bounds (t * Real.log p)
  unfold paddingCharacteristicFactor
  constructor
  · have hh : 8 * (1 - Real.cos (t * Real.log p)) / (5 * ((p : ℝ) + 4)) ≤ 8 / 15 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith
    linarith
  · have hh : 0 ≤ 8 * (1 - Real.cos (t * Real.log p)) / (5 * ((p : ℝ) + 4)) :=
      div_nonneg (mul_nonneg (by norm_num) hb.1) hd.le
    linarith

lemma padding_reciprocal_shift (p : ℕ) (hp : 2 ≤ p) (u : ℝ) (hu2 : u ≤ 2) :
    u / p - u / ((p : ℝ) + 4) ≤ 8 / (p : ℝ) ^ 2 := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (p : ℝ) ^ 2 * ((p : ℝ) + 4))).mp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu2 hpr.le]

theorem paddingCharacteristic_nonneg (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (t : ℝ) :
    0 ≤ paddingCharacteristic Q t :=
  prod_nonneg (fun p hp => (by linarith [(paddingCharacteristicFactor_bounds p (hQ p hp) t).1]))

theorem paddingCharacteristic_exp_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (t : ℝ) :
    paddingCharacteristic Q t ≤ Real.exp (64 / 5) *
      Real.exp (-(8 / 5 : ℝ) * paddingOscillation Q t) := by
  have hfirst : paddingCharacteristic Q t ≤
      Real.exp (-(8 / 5 : ℝ) * ∑ p ∈ Q, (1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4)) := by
    calc
      _ ≤ ∏ p ∈ Q, Real.exp (-(8 / 5 : ℝ) *
          ((1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4))) := by
        apply prod_le_prod₀
        · intro p hp
          linarith [(paddingCharacteristicFactor_bounds p (hQ p hp) t).1]
        · intro p hp
          have hh := Real.add_one_le_exp (-(8 / 5 : ℝ) *
            ((1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4)))
          unfold paddingCharacteristicFactor
          convert hh using 1
          field_simp
          ring
      _ = _ := by rw [← Real.exp_sum]; congr 1; rw [mul_sum]
  have hdiff : paddingOscillation Q t -
      (∑ p ∈ Q, (1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4)) ≤ 8 := by
    unfold paddingOscillation
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ Q, 8 / (p : ℝ) ^ 2 := sum_le_sum (fun p hp =>
        padding_reciprocal_shift p (hQ p hp) _
          (one_sub_cos_bounds _).2)
      _ = 8 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ 8 := by linarith [reciprocal_square_sum_le_one Q hQ]
  apply hfirst.trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem paddingCharacteristic_power_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (L C t : ℝ) (hL : 0 ≤ L)
    (hprime : (3 / 4 : ℝ) * Real.log (1 + L * |t|) - C ≤ paddingOscillation Q t) :
    paddingCharacteristic Q t ≤ Real.exp ((8 / 5 : ℝ) * C + 64 / 5) *
      (1 + L * |t|) ^ (-6 / 5 : ℝ) := by
  apply (paddingCharacteristic_exp_bound Q hQ t).trans
  have hx : 0 < 1 + L * |t| := by positivity
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

end TwoPointCorrelations

end OAI
end U25_9

section U25_10
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma selected_pairwise_coprime {ι : Type*} [DecidableEq ι]
    (s : ι → ℕ) (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (S : Finset ι) :
    Pairwise (fun i j : S => (s i).Coprime (s j)) := by
  intro i j hij
  exact hcop (fun h => hij (Subtype.ext h))

theorem sieve_one_intersection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (S : Finset ι) :
    |(uniformFiniteLaw (Fin N)).probability
        (eventIntersection (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i))) S) -
      ∏ i ∈ S, (uniformZModLaw (s i)).probability (E i)| ≤
        (∏ i ∈ S, (s i : ℝ)) / N := by
  let q : S → ℕ := fun i => s i
  have hc := selected_pairwise_coprime s hcop S
  have hmap (j : Fin N) (i : S) :
      ZMod.prodEquivPi q hc ((A : ZMod (∏ i, q i)) + (j.val : ZMod (∏ i, q i))) i =
        ((A + j.val : ℕ) : ZMod (s i)) := by
    rw [← Nat.cast_add]
    simp only [ZMod.prodEquivPi_apply, map_natCast]
  have hh := sieveCRT_one_sample_discrepancy q hc (A : ZMod (∏ i, q i)) N
    (fun i => E i)
  simp_rw [hmap] at hh
  have he : (fun j : Fin N => ∀ i : S, E i ((A + j.val : ℕ) : ZMod (s i))) =
      eventIntersection (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i))) S := by
    funext j
    simp only [eventIntersection, Subtype.forall]
  rw [he, Nat.cast_prod] at hh
  rw [← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (uniformZModLaw (s i)).probability (E i)),
    ← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (s i : ℝ))] at hh
  exact hh

theorem sieve_cube_intersection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ℕ × ℕ × ℕ) (N : ℕ) [NeZero N]
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) (S : Finset ι) :
    |(uniformFiniteLaw (Fin N × Fin N × Fin N)).probability
        (eventIntersection (fun i (j : Fin N × Fin N × Fin N) => E i
          (((A.1 + j.1.val : ℕ) : ZMod (s i)),
            ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
            ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i)))) S) -
      ∏ i ∈ S, (uniformResidueCubeLaw (s i)).probability (E i)| ≤
        3 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ) := by
  let q : S → ℕ := fun i => s i
  have hc := selected_pairwise_coprime s hcop S
  have hmap (j : Fin N × Fin N × Fin N) (i : S) :
      sieveCubeCRT q hc
        ((A.1 : ZMod (∏ i, q i)) + (j.1.val : ZMod (∏ i, q i)),
          (A.2.1 : ZMod (∏ i, q i)) + (j.2.1.val : ZMod (∏ i, q i)),
          (A.2.2 : ZMod (∏ i, q i)) + (j.2.2.val : ZMod (∏ i, q i))) i =
        (((A.1 + j.1.val : ℕ) : ZMod (s i)),
          ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
          ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i))) := by
    simp only [← Nat.cast_add]
    exact sieveCubeCRT_natCast q hc _ _ _ i
  have hh := sieveCRT_cube_sample_discrepancy q hc
    ((A.1 : ZMod (∏ i, q i)), (A.2.1 : ZMod (∏ i, q i)), (A.2.2 : ZMod (∏ i, q i))) N
    (fun i => E i)
  simp_rw [hmap] at hh
  have he : (fun j : Fin N × Fin N × Fin N => ∀ i : S, E i
      (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
        ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i)))) =
      eventIntersection (fun i (j : Fin N × Fin N × Fin N) => E i
        (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
          ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i)))) S := by
    funext j
    simp only [eventIntersection, Subtype.forall]
  rw [he, Nat.cast_prod] at hh
  rw [← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (uniformResidueCubeLaw (s i)).probability (E i)),
    ← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (s i : ℝ))] at hh
  convert hh using 1
  ring

end TwoPointCorrelations

end OAI
end U25_10

section U25_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszFiberEnergy {α β : Type*} (F : Finset α) (f : α → β) : ℕ := by
  exact ∑ t ∈ F.image f, (F.filter (fun x => f x=t)).card^2

lemma halasz_fiber_energy_rows {α β : Type*} (F : Finset α) (f : α → β) :
    halaszFiberEnergy F f = ∑ x ∈ F, (F.filter (fun y => f y=f x)).card := by
  unfold halaszFiberEnergy
  calc
    _ = ∑ t ∈ F.image f, ∑ x ∈ F.filter (fun x => f x=t),
        (F.filter (fun y => f y=f x)).card := by
      apply sum_congr rfl
      intro t _
      rw [show (∑ x ∈ F.filter (fun x => f x=t),
          (F.filter (fun y => f y=f x)).card) =
          ∑ _x ∈ F.filter (fun x => f x=t), (F.filter (fun y => f y=t)).card from
        sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])]
      simp [pow_two]
    _ = _ := sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) _

lemma halasz_fiber_energy_partition {α β γ : Type*} (F : Finset α)
    (f : α → β) (g : α → γ) :
    halaszFiberEnergy F (fun x => (f x,g x)) =
      ∑ t ∈ F.image f, halaszFiberEnergy (F.filter (fun x => f x=t)) g := by
  rw [halasz_fiber_energy_rows]
  calc
    _ = ∑ t ∈ F.image f, ∑ x ∈ F.filter (fun x => f x=t),
        (F.filter (fun y => (f y,g y)=(f x,g x))).card := by
      convert (sum_fiberwise_of_maps_to (s := F) (t := F.image f) (g := f)
        (fun x hx => mem_image_of_mem f hx)
        (fun x => (F.filter (fun y => (f y,g y)=(f x,g x))).card)).symm using 1
      apply sum_congr rfl
      intro x _
      congr 1
      ext y
      simp only [mem_filter]
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [halasz_fiber_energy_rows]
      apply sum_congr rfl
      intro x hx
      have hxt := (mem_filter.mp hx).2
      congr 1
      ext y
      simp only [mem_filter,Prod.mk.injEq]
      rw [hxt]
      tauto

lemma halasz_card_sq_le_fiber_energy {α β : Type*} (F : Finset α) (f : α → β) :
    F.card^2 ≤ (F.image f).card * halaszFiberEnergy F f := by
  have h := sq_sum_le_card_mul_sum_sq (s := F.image f)
    (f := fun t => (F.filter (fun x => f x=t)).card)
  rw [← card_eq_sum_card_image f F] at h
  exact h

theorem halasz_fiber_energy_refine {α β γ : Type*} (F : Finset α)
    (f : α → β) (g : α → γ) (B : ℕ)
    (hB : ∀ t ∈ F.image f, ((F.filter (fun x => f x=t)).image g).card ≤ B) :
    halaszFiberEnergy F f ≤ B * halaszFiberEnergy F (fun x => (f x,g x)) := by
  rw [halasz_fiber_energy_partition,mul_sum]
  change (∑ t ∈ F.image f, (F.filter (fun x => f x=t)).card^2) ≤ _
  apply sum_le_sum
  intro t ht
  exact (halasz_card_sq_le_fiber_energy _ g).trans
    (Nat.mul_le_mul_right _ (hB t ht))

lemma halasz_fiber_energy_congr {α β γ : Type*} (F : Finset α)
    (f : α → β) (g : α → γ)
    (h : ∀ x∈F, ∀ y∈F, f y=f x ↔ g y=g x) :
    halaszFiberEnergy F f = halaszFiberEnergy F g := by
  rw [halasz_fiber_energy_rows,halasz_fiber_energy_rows]
  apply sum_congr rfl
  intro x hx
  congr 1
  ext y
  simpa only [mem_filter] using and_congr_right (fun hy => h x hx y hy)

lemma halasz_fiber_energy_mono {α β : Type*} {F G : Finset α} (hFG : F⊆G)
    (f : α → β) : halaszFiberEnergy F f ≤ halaszFiberEnergy G f := by
  rw [halasz_fiber_energy_rows,halasz_fiber_energy_rows]
  calc
    _ ≤ ∑ x∈F, (G.filter (fun y => f y=f x)).card := by
      apply sum_le_sum
      intro x _
      exact card_le_card (filter_subset_filter _ hFG)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hFG (fun _ _ _ => Nat.zero_le _)

lemma halasz_fiber_energy_product {α β γ : Type*} (F : Finset α) (G : Finset β)
    (g : β → γ) :
    halaszFiberEnergy (F×ˢG) (fun x => (x.1,g x.2)) = F.card * halaszFiberEnergy G g := by
  rw [halasz_fiber_energy_rows,halasz_fiber_energy_rows,sum_product]
  have hf (a : α) (ha : a∈F) (b : β) :
      ((F×ˢG).filter (fun y => (y.1,g y.2)=(a,g b))).card =
        (G.filter (fun y => g y=g b)).card := by
    have he : (F×ˢG).filter (fun y => (y.1,g y.2)=(a,g b)) =
        {a}×ˢ(G.filter (fun y => g y=g b)) := by
      ext y
      simp only [mem_filter,mem_product,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_,hG⟩,he,hg⟩
        exact ⟨he,hG,hg⟩
      · rintro ⟨he,hG,hg⟩
        exact ⟨⟨he ▸ ha,hG⟩,he,hg⟩
    rw [he,card_product,card_singleton,one_mul]
  calc
    _ = ∑ _a∈F, ∑ b∈G, (G.filter (fun y => g y=g b)).card := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b _
      simpa only [filter_congr_decidable] using hf a ha b
    _ = _ := by simp

lemma halasz_fiber_energy_representation {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) :
    halaszFiberEnergy univ f = halaszRepresentationCount f 0 := by
  rw [halasz_fiber_energy_rows]
  unfold halaszRepresentationCount
  rw [show (univ.filter (fun xy : ι × ι => f xy.1-f xy.2=0)) =
      univ.filter (fun xy : ι × ι => f xy.2=f xy.1) by
    ext xy
    simp only [mem_filter,mem_univ,true_and,sub_eq_zero]
    exact eq_comm]
  simp_rw [card_eq_sum_ones,sum_filter]
  rw [← Fintype.sum_prod_type']
  congr 1
  funext x
  by_cases h : f x.2=f x.1 <;> simp [h]

end TwoPointCorrelations

end OAI
end U25_11

section U25_12
namespace OAI

namespace TwoPointCorrelations

open Finset Polynomial

theorem halasz_mixed_congruence_count {p r k : ℕ} [Fact p.Prime]
    (hkp : k<p) (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ i, (P i).natDegree ≤ i.val+1)
    (hunit : ∀ i, IsUnit ((P i).coeff (i.val+1)))
    (F : Finset (Fin k → ZMod (p^(r+1)))) (b : Fin k → ℕ)
    (hnonsing : ∀ x∈F, Function.Injective
      (fun i => halaszPrimePowerReduction p r (x i)))
    (hmod : ∀ x∈F, ∀ j,
      (∑ i, (P j).eval (x i)).val % (p^(min (j.val+1) (r+1))) = b j) :
    F.card ≤ k^k * ∏ j : Fin k, p^(r+1-min (j.val+1) (r+1)) := by
  classical
  let T : (Fin k → ZMod (p^(r+1))) → (Fin k → ZMod (p^(r+1))) :=
    fun x j => ∑ i, (P j).eval (x i)
  let S := F.image T
  let R : Fin k → Finset (ZMod (p^(r+1))) := fun j => F.image (fun x => T x j)
  have hR (j : Fin k) : (R j).card ≤ p^(r+1-min (j.val+1) (r+1)) := by
    apply halasz_prime_power_residue_card (Nat.min_le_right _ _) (R j)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hmod x hx j
  have hS : S ⊆ Fintype.piFinset R := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_image.mpr ⟨x,hx,rfl⟩
  have hcardS : S.card ≤ ∏ j : Fin k, p^(r+1-min (j.val+1) (r+1)) := by
    calc
      S.card ≤ (Fintype.piFinset R).card := card_le_card hS
      _ = ∏ j, (R j).card := Fintype.card_piFinset R
      _ ≤ _ := prod_le_prod (fun j _ => hR j)
  have hfiber (t : Fin k → ZMod (p^(r+1))) :
      (F.filter (fun y => T y=t)).card ≤ k^k := by
    let B := F.filter (fun y => T y=t)
    change B.card ≤ k^k
    by_cases hB : B.Nonempty
    · obtain ⟨w,hw⟩ := hB
      apply halasz_prime_power_polynomial_count hkp P hdeg hunit w
        (hnonsing w (mem_filter.mp hw).1) B
      intro y hy j
      have he : T w=T y := (mem_filter.mp hw).2.trans (mem_filter.mp hy).2.symm
      exact congrFun he j
    · simp only [not_nonempty_iff_eq_empty.mp hB,card_empty]
      exact Nat.zero_le _
  calc
    F.card = ∑ t∈S, (F.filter (fun y => T y=t)).card := card_eq_sum_card_image T F
    _ ≤ ∑ _t∈S, k^k := sum_le_sum (fun t _ => hfiber t)
    _ = S.card*k^k := by simp
    _ ≤ (∏ j : Fin k, p^(r+1-min (j.val+1) (r+1)))*k^k :=
      Nat.mul_le_mul_right _ hcardS
    _ = _ := Nat.mul_comm _ _

end TwoPointCorrelations

end OAI
end U25_12

section U25_13
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def smoothDilationTerm (q : ℕ) (f : ℕ → ℂ) (a n : ℕ) : ℂ :=
  if a.primeFactors ⊆ q.primeFactors ∧ a ∣ n then
    f (q * a) * coprimeRestriction q f (n / a) else 0

lemma smoothDilationTerm_eq_zero (q n a : ℕ) (f : ℕ → ℂ)
    (hq : 0 < q) (hn : 0 < n) (ha : a ≠ primeSmoothPart q.primeFactors n) :
    smoothDilationTerm q f a n = 0 := by
  unfold smoothDilationTerm coprimeRestriction
  split_ifs with has hc
  · exact False.elim (ha (primeSmoothPart_unique q n a hq hn has.2 has.1 hc))
  · exact mul_zero _
  · rfl

lemma smoothDilationTerm_at_part {f : ℕ → ℂ} (hf : Multiplicative f)
    (q n : ℕ) (hq : 0 < q) (hn : 0 < n) :
    smoothDilationTerm q f (primeSmoothPart q.primeFactors n) n = f (q * n) := by
  let a := primeSmoothPart q.primeFactors n
  let r := primeRoughPart q.primeFactors n
  have ha : 0 < a := primeSmoothPart_pos _ _ hn
  have hr : 0 < r := primeRoughPart_pos _ _ hn
  have he : a * r = n := primeSmoothPart_mul_primeRoughPart _ _ hn
  have hc : q.Coprime r := primeRoughPart_coprime q n hq
  have hac := coprime_of_primeFactors_subset ha (primeSmoothPart_support _ _) hc
  have hd : a ∣ n := ⟨r, he.symm⟩
  have hquot : n / a = r := by rw [← he, Nat.mul_div_cancel_left _ ha]
  change smoothDilationTerm q f a n = _
  rw [smoothDilationTerm, ite_eq_left ⟨primeSmoothPart_support _ _, hd⟩,
    hquot, coprimeRestriction, ite_eq_left hc,
    ← hf (q * a) r (Nat.mul_pos hq ha) hr (hc.mul_left hac)]
  congr 1
  rw [mul_assoc, he]

noncomputable def truncatedDilation (q : ℕ) (f : ℕ → ℂ) (K n : ℕ) : ℂ :=
  if primeSmoothPart q.primeFactors n ≤ K then f (q * n) else 0

lemma truncatedDilation_eq_sum {f : ℕ → ℂ} (hf : Multiplicative f)
    (q n K : ℕ) (hq : 0 < q) (hn : 0 < n) :
    truncatedDilation q f K n = ∑ a ∈ Icc 1 K, smoothDilationTerm q f a n := by
  let a := primeSmoothPart q.primeFactors n
  have ha : 0 < a := primeSmoothPart_pos _ _ hn
  have hsum : (∑ b ∈ Icc 1 K, smoothDilationTerm q f b n) =
      if a ∈ Icc 1 K then smoothDilationTerm q f a n else 0 := by
    by_cases hak : a ∈ Icc 1 K
    · rw [ite_eq_left hak]
      apply sum_eq_single a
      · intro b _ hba
        exact smoothDilationTerm_eq_zero q n b f hq hn hba
      · exact fun h => False.elim (h hak)
    · rw [ite_eq_right hak]
      apply sum_eq_zero
      intro b hb
      apply smoothDilationTerm_eq_zero q n b f hq hn
      intro hba
      change b = a at hba
      exact hak (hba ▸ hb)
  rw [hsum, smoothDilationTerm_at_part hf q n hq hn]
  have ha1 : 1 ≤ a := ha
  change (if a ≤ K then f (q * n) else 0) = _
  simp only [mem_Icc, ha1, true_and]

lemma norm_truncatedDilation_error {f : ℕ → ℂ} (hf : OneBounded f)
    (q n K : ℕ) (hq : 0 < q) (hn : 0 < n) :
    ‖f (q * n) - truncatedDilation q f K n‖ ≤
      if K < primeSmoothPart q.primeFactors n then (1 : ℝ) else 0 := by
  unfold truncatedDilation
  by_cases hs : primeSmoothPart q.primeFactors n ≤ K
  · simp only [hs, ite_true, sub_self, norm_zero, Nat.not_lt.mpr hs, ite_false, le_refl]
  · simp only [hs, ite_false, sub_zero, Nat.lt_of_not_ge hs, ite_true]
    exact hf _ (Nat.mul_pos hq hn)

lemma smoothPart_tail_indicator (q n K : ℕ) (hn : 0 < n) :
    (if K < primeSmoothPart q.primeFactors n then (1 : ℝ) else 0) ≤
      ∑ a ∈ (Icc (K + 1) n).filter (fun a => a.primeFactors ⊆ q.primeFactors),
        if a ∣ n then (1 : ℝ) else 0 := by
  split_ifs with htail
  · let a := primeSmoothPart q.primeFactors n
    have hd : a ∣ n := ⟨primeRoughPart q.primeFactors n,
      (primeSmoothPart_mul_primeRoughPart _ _ hn).symm⟩
    have hm : a ∈ (Icc (K + 1) n).filter (fun a => a.primeFactors ⊆ q.primeFactors) := by
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨htail, Nat.le_of_dvd hn hd⟩,
        primeSmoothPart_support _ _⟩
    have h := single_le_sum (f := fun b : ℕ => if b ∣ n then (1 : ℝ) else 0)
      (fun b _ => by split_ifs <;> positivity) hm
    simpa only [ite_eq_left hd] using h
  · exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)

end TwoPointCorrelations

end OAI
end U25_13

section U25_14
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma finitePrimeDivisorCount_eq_card (P : Finset ℕ) (n : ℕ) :
    finitePrimeDivisorCount P n = (P.filter (fun p => p ∣ n)).card := by
  simp [finitePrimeDivisorCount, sum_boole]

lemma finitePrimeDivisorCount_insert {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (n : ℕ) :
    finitePrimeDivisorCount (insert p P) n =
      (if p ∣ n then 1 else 0) + finitePrimeDivisorCount P n := by
  simp only [finitePrimeDivisorCount, sum_insert hp]

lemma finitePrimeDivisorCount_pos_of_mem {P : Finset ℕ} {p n : ℕ}
    (hp : p ∈ P) (hpn : p ∣ n) : 0 < finitePrimeDivisorCount P n := by
  rw [finitePrimeDivisorCount_eq_card, card_pos]
  exact ⟨p, mem_filter.mpr ⟨hp, hpn⟩⟩

theorem mrt_prime_divisor_count_mul (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p ∈ P) (m : ℕ) :
    finitePrimeDivisorCount P (p * m) =
      (if p ∣ m then 0 else 1) + finitePrimeDivisorCount P m := by
  have hc (n : ℕ) : finitePrimeDivisorCount P n =
      (if p ∣ n then 1 else 0) + finitePrimeDivisorCount (P.erase p) n := by
    conv_lhs => rw [← insert_erase hp]
    exact finitePrimeDivisorCount_insert (notMem_erase p P) n
  have he : finitePrimeDivisorCount (P.erase p) (p * m) =
      finitePrimeDivisorCount (P.erase p) m := by
    unfold finitePrimeDivisorCount
    apply sum_congr rfl
    intro q hq
    have hq' := mem_erase.mp hq
    have hqprime := hP q hq'.2
    have hqp : ¬q ∣ p := by
      intro hdiv
      exact hq'.1 ((Nat.prime_dvd_prime_iff_eq hqprime (hP p hp)).mp hdiv)
    simp only [hqprime.dvd_mul, hqp, false_or]
  rw [hc (p * m), hc m, he]
  simp only [dvd_mul_right, ite_true]
  split_ifs <;> omega

lemma mrt_ramare_common_denominator (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ P, if p ∣ n then F n / (finitePrimeDivisorCount P n : ℂ) else 0) =
      if finitePrimeDivisorCount P n = 0 then 0 else F n := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, ← finitePrimeDivisorCount_eq_card]
  by_cases hn : finitePrimeDivisorCount P n = 0
  · simp [hn]
  · rw [ite_eq_right hn]
    have hn' : (finitePrimeDivisorCount P n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp

theorem mrt_ramare_identity (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (n : ℕ) :
    (if finitePrimeDivisorCount P n = 0 then 0 else F n) =
      ∑ p ∈ P, if p ∣ n then
        F (p * (n / p)) /
          (((if p ∣ n / p then 0 else 1) + finitePrimeDivisorCount P (n / p) : ℕ) : ℂ)
        else 0 := by
  rw [← mrt_ramare_common_denominator P F n]
  apply sum_congr rfl
  intro p hp
  by_cases hpn : p ∣ n
  · simp only [hpn, ite_true]
    have he := Nat.mul_div_cancel' hpn
    have hc := mrt_prime_divisor_count_mul P hP hp (n / p)
    rw [he] at hc ⊢
    rw [hc]
  · simp only [hpn, ite_false]

theorem mrt_ramare_sum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, if finitePrimeDivisorCount P n = 0 then 0 else F n) =
      ∑ p ∈ P, ∑ m ∈ Icc 1 (N / p),
        F (p * m) /
          (((if p ∣ m then 0 else 1) + finitePrimeDivisorCount P m : ℕ) : ℂ) := by
  simp_rw [← mrt_ramare_common_denominator P F]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have he := divisibility_positivePrefix
    (fun n => F n / (finitePrimeDivisorCount P n : ℂ)) p N (hP p hp).pos
  simp only [positivePrefix_eq_Icc, natDivisibilityIndicator, ite_mul, one_mul, zero_mul] at he
  rw [he]
  apply sum_congr rfl
  intro m _
  rw [mrt_prime_divisor_count_mul P hP hp m]

lemma mrt_inverse_successor_difference {k : ℕ} (hk : 0 < k) :
    ‖(k : ℂ)⁻¹ - ((k + 1 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk1C : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have he : (k : ℂ)⁻¹ - ((k + 1 : ℕ) : ℂ)⁻¹ =
      ((1 / ((k : ℝ) * (k + 1)) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply (div_le_one (by positivity)).mpr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem mrt_ramare_denominator_error (P : Finset ℕ) {p m : ℕ}
    (hp : p ∈ P) (z : ℂ) :
    ‖z / (((if p ∣ m then 0 else 1) + finitePrimeDivisorCount P m : ℕ) : ℂ) -
      z / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ)‖ ≤
        if p ∣ m then ‖z‖ else 0 := by
  by_cases hpm : p ∣ m
  · simp only [hpm, ite_true, zero_add]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, norm_mul]
    have hk := finitePrimeDivisorCount_pos_of_mem hp hpm
    exact (mul_le_mul_of_nonneg_left (mrt_inverse_successor_difference hk)
      (norm_nonneg z)).trans_eq (mul_one _)
  · simp only [hpm, ite_false, Nat.add_comm 1, sub_self, norm_zero, le_refl]

theorem mrt_ramare_sum_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (N : ℕ) :
    ‖(∑ n ∈ Icc 1 N, if finitePrimeDivisorCount P n = 0 then 0 else F n) -
      (∑ p ∈ P, ∑ m ∈ Icc 1 (N / p),
        F (p * m) / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ))‖ ≤
      ∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), if p ∣ m then ‖F (p * m)‖ else 0 := by
  rw [mrt_ramare_sum P hP F N, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro m _
  exact mrt_ramare_denominator_error P hp _

lemma mrt_count_multiples {p : ℕ} (hp : 0 < p) (N : ℕ) :
    (∑ m ∈ Icc 1 N, if p ∣ m then (1 : ℝ) else 0) = (N / p : ℕ) := by
  have he := divisibility_positivePrefix (fun _ => (1 : ℂ)) p N hp
  simp only [positivePrefix_eq_Icc, natDivisibilityIndicator, mul_one,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at he
  have hr := congrArg Complex.re he
  simpa only [Complex.re_sum, apply_ite, Complex.one_re, Complex.zero_re,
    Complex.natCast_re] using hr

theorem mrt_ramare_error_of_bounded (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (N : ℕ) (hF : ∀ n, 0 < n → ‖F n‖ ≤ 1) :
    ‖(∑ n ∈ Icc 1 N, if finitePrimeDivisorCount P n = 0 then 0 else F n) -
      (∑ p ∈ P, ∑ m ∈ Icc 1 (N / p),
        F (p * m) / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ))‖ ≤
      (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
  apply (mrt_ramare_sum_error P hP F N).trans
  calc
    _ ≤ ∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), if p ∣ m then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro m hm
      split_ifs
      · exact hF (p * m) (Nat.mul_pos (hP p hp).pos (mem_Icc.mp hm).1)
      · rfl
    _ = ∑ p ∈ P, ((N / (p * p) : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro p hp
      rw [mrt_count_multiples (hP p hp).pos, Nat.div_div_eq_div_mul]
    _ ≤ ∑ p ∈ P, (N : ℝ) * (1 / (p : ℝ) ^ 2) := by
      apply sum_le_sum
      intro p _
      convert (Nat.cast_div_le (m := N) (n := p * p) :
        ((N / (p * p) : ℕ) : ℝ) ≤ (N : ℝ) / (p * p : ℕ)) using 1
      push_cast
      ring
    _ = _ := (mul_sum _ _ _).symm

end TwoPointCorrelations

end OAI
end U25_14

section U25_15
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical ComplexConjugate

lemma integral_fourierPolynomial_sq_injective {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) (hinj : Set.InjOn frequency S) :
    (∫ θ, ‖fourierPolynomial S frequency coefficient θ‖ ^ 2
      ∂AddCircle.haarAddCircle) = ∑ i ∈ S, ‖coefficient i‖ ^ 2 := by
  rw [integral_norm_fourierPolynomial_sq, sum_product]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · simp only [ite_true, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro j hj hji
    have hf : frequency i ≠ frequency j := fun he => hji (hinj hi hj he).symm
    exact ite_eq_right hf
  · exact fun hnot => False.elim (hnot hi)

lemma integral_fourierPolynomial_sq_le_card {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) (hinj : Set.InjOn frequency S)
    (hbound : ∀ i ∈ S, ‖coefficient i‖ ≤ 1) :
    (∫ θ, ‖fourierPolynomial S frequency coefficient θ‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤ S.card := by
  rw [integral_fourierPolynomial_sq_injective S frequency coefficient hinj]
  calc
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hh := hbound i hi
      have hn := norm_nonneg (coefficient i)
      nlinarith
    _ = _ := by simp

lemma continuous_forwardWindowPolynomial (f : ℕ → ℂ) (D v : ℕ) :
    Continuous (forwardWindowPolynomial f D v) := continuous_fourierPolynomial _ _ _

lemma continuous_backwardWindowPolynomial (g : ℕ → ℂ) (Q v : ℕ) :
    Continuous (backwardWindowPolynomial g Q v) := continuous_fourierPolynomial _ _ _

lemma norm_forwardWindowPolynomial_le (f : ℕ → ℂ) (hf : OneBounded f) (D v : ℕ)
    (θ : AddCircle (1 : ℝ)) : ‖forwardWindowPolynomial f D v θ‖ ≤ D := by
  apply (norm_fourierPolynomial_le _ _ _ θ).trans
  calc
    _ ≤ ∑ _m ∈ Icc 1 D, (1 : ℝ) := by
      apply sum_le_sum
      intro m hm
      have hm1 := (mem_Icc.mp hm).1
      exact hf _ (by omega)
    _ = _ := by simp

lemma norm_backwardWindowPolynomial_le (g : ℕ → ℂ) (hg : OneBounded g) (Q v : ℕ)
    (θ : AddCircle (1 : ℝ)) : ‖backwardWindowPolynomial g Q v θ‖ ≤ Q := by
  apply (norm_fourierPolynomial_le _ _ _ θ).trans
  calc
    _ ≤ ∑ _a ∈ Icc 1 Q, (1 : ℝ) := by
      apply sum_le_sum
      intro a ha
      have ha1 := (mem_Icc.mp ha).1
      exact hg _ (by omega)
    _ = _ := by simp

lemma integral_forwardWindowPolynomial_sq_le (f : ℕ → ℂ) (hf : OneBounded f)
    (D v : ℕ) :
    (∫ θ, ‖forwardWindowPolynomial f D v θ‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ D := by
  have hi : Set.InjOn (fun m : ℕ => (m : ℤ)) (Icc 1 D) := by
    intro a _ b _ he
    change (a : ℤ) = (b : ℤ) at he
    exact_mod_cast he
  have hb : ∀ m ∈ Icc 1 D, ‖f (v + m)‖ ≤ 1 := by
    intro m hm
    have hm1 := (mem_Icc.mp hm).1
    exact hf _ (by omega)
  simpa only [forwardWindowPolynomial, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.cast_id] using integral_fourierPolynomial_sq_le_card (Icc 1 D)
      (fun m : ℕ => (m : ℤ)) (fun m => f (v + m)) hi hb

lemma integral_backwardWindowPolynomial_sq_le (g : ℕ → ℂ) (hg : OneBounded g)
    (Q v : ℕ) :
    (∫ θ, ‖backwardWindowPolynomial g Q v θ‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ Q := by
  have hi : Set.InjOn (fun a : ℕ => -(a : ℤ)) (Icc 1 Q) := by
    intro a _ b _ he
    exact_mod_cast neg_injective he
  have hb : ∀ a ∈ Icc 1 Q, ‖g (v + a)‖ ≤ 1 := by
    intro a ha
    have ha1 := (mem_Icc.mp ha).1
    exact hg _ (by omega)
  simpa only [backwardWindowPolynomial, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.cast_id] using integral_fourierPolynomial_sq_le_card (Icc 1 Q)
      (fun a : ℕ => -(a : ℤ)) (fun a => g (v + a)) hi hb

lemma fourier_nat_at_real (m : ℕ) (θ : ℝ) :
    fourier (m : ℤ) (θ : AddCircle (1 : ℝ)) = additiveCharacter θ m := by
  rw [fourier_coe_apply]
  unfold additiveCharacter
  congr 1
  push_cast
  ring

lemma forwardWindowPolynomial_at_real (f : ℕ → ℂ) (D v : ℕ) (θ : ℝ) :
    forwardWindowPolynomial f D v (θ : AddCircle (1 : ℝ)) = shortWindowSum f D θ v := by
  unfold forwardWindowPolynomial fourierPolynomial
  simp_rw [fourier_nat_at_real]
  simpa only [Nat.zero_add, Nat.add_assoc, shortWindowSum] using
    (sum_Icc_shift (fun m => f (v + m) * additiveCharacter θ m) 0 D)

noncomputable def progressionSequence (f : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (n : ℕ) : ℂ := if (n : ZMod l) = a then f n else 0

lemma OneBounded.progressionSequence {f : ℕ → ℂ} (hf : OneBounded f)
    (l : ℕ) [NeZero l] (a : ZMod l) : OneBounded (progressionSequence f l a) := by
  intro n hn
  unfold TwoPointCorrelations.progressionSequence
  split_ifs
  · exact hf n hn
  · simp

theorem progression_window_sum_from_integral (f : ℕ → ℂ) (D Y l : ℕ)
    [NeZero l] (a : ZMod l) (K : ℝ)
    (hK : ∀ α, shortExponentialIntegral f (Y + 1) D α ≤ K)
    (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ range Y,
      ‖forwardWindowPolynomial (progressionSequence f l a) D (v + 1) θ‖) ≤ K := by
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective θ
  calc
    _ = ∑ v ∈ range Y, ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
        if (n : ZMod l) = a then f n * additiveCharacter α n else 0‖ := by
      apply sum_congr rfl
      intro v _
      rw [forwardWindowPolynomial_at_real, ← norm_shortExponentialSum_eq_window,
        shortExponentialSum_at_nat]
      simp only [progressionSequence, ite_mul, zero_mul]
    _ ≤ K := progression_short_sum_from_integral f D Y l a α K hK

theorem MRTLiouvilleShortInput.progression_window_polynomials
    (hMRT : MRTLiouvilleShortInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y D l : ℕ), 10 ≤ D → D ≤ Y + 1 →
      ∀ [NeZero l] (a : ZMod l) (θ : AddCircle (1 : ℝ)),
        (∑ v ∈ range Y,
          ‖forwardWindowPolynomial (progressionSequence liouville l a) D (v + 1) θ‖) ≤
          C * (D : ℝ) * (Y + 1 : ℕ) * mrtShortError (Y + 1) D := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨C, hC, ?_⟩
  intro Y D l hD hDY _ a θ
  exact progression_window_sum_from_integral liouville D Y l a _
    (fun α => hbound (Y + 1) D hD hDY α) θ

end TwoPointCorrelations

end OAI
end U25_15

section U25_16
namespace OAI

namespace TwoPointCorrelations

open Complex

lemma minor_arc_phase_gap (α : ℝ) :
    4 * ‖(α : UnitAddCircle)‖ ≤ ‖additiveCharacter α 1 - 1‖ := by
  let δ := α - (round α : ℝ)
  have hδ : |δ| ≤ 1 / 2 := by
    simpa only [UnitAddCircle.norm_eq, abs_one] using
      (AddCircle.norm_le_half_period (1 : ℝ) (by norm_num) (x := (α : UnitAddCircle)))
  have hsin := Real.mul_abs_le_abs_sin (x := Real.pi * δ) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  have hs : |Real.sin (Real.pi * δ)| = |Real.sin (Real.pi * α)| := by
    rw [show Real.pi * δ = Real.pi * α - (round α : ℝ) * Real.pi by dsimp [δ]; ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    norm_num
  have hn : ‖additiveCharacter α 1 - 1‖ = 2 * |Real.sin (Real.pi * α)| := by
    have he : additiveCharacter α 1 = Complex.exp (Complex.I * ((2 * Real.pi * α : ℝ) : ℂ)) := by
      simp only [additiveCharacter, Nat.cast_one, mul_one]
      rw [mul_comm]
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * Real.pi * α / 2 = Real.pi * α by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hn, ← hs, UnitAddCircle.norm_eq]
  have hδπ : |Real.pi * δ| = Real.pi * |δ| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  rw [hδπ] at hsin
  have he : (2 / Real.pi) * (Real.pi * |δ|) = 2 * |δ| := by field_simp
  rw [he] at hsin
  change 4 * |δ| ≤ 2 * |Real.sin (Real.pi * δ)|
  linarith

lemma minor_arc_geometric_circle {α L : ℝ} (hα : 0 < ‖(α : UnitAddCircle)‖) :
    minorArcGeometricBound L α ≤ min L (1 / (2 * ‖(α : UnitAddCircle)‖)) := by
  have hgap := minor_arc_phase_gap α
  have hn : 0 < ‖additiveCharacter α 1 - 1‖ := by linarith
  have hz : additiveCharacter α 1 ≠ 1 := by
    intro he
    simp only [he, sub_self, norm_zero] at hn
    linarith
  unfold minorArcGeometricBound
  rw [ite_eq_right hz]
  apply min_le_min_left
  apply (div_le_div_iff₀ hn (by positivity : 0 < 2 * ‖(α : UnitAddCircle)‖)).mpr
  nlinarith

end TwoPointCorrelations

end OAI
end U25_16

section U25_17
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped ComplexConjugate

lemma minor_arc_fourth_power (z : ℂ) :
    ‖z‖ ^ 4 = (z * z * conj z * conj z).re := by
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

lemma minor_arc_fourth_sum {ι : Type*} (P : Finset ι) (f : ι → ℂ) :
    ‖∑ p ∈ P, f p‖ ^ 4 =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        (f p₁ * f p₂ * conj (f p₃) * conj (f p₄)).re := by
  have h₂ : (∑ p ∈ P, f p) * (∑ p ∈ P, f p) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, f p₁ * f p₂ := sum_mul_sum _ _ _ _
  have h₃ : (∑ p ∈ P, f p) * (∑ p ∈ P, f p) * conj (∑ p ∈ P, f p) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, f p₁ * f p₂ * conj (f p₃) := by
    rw [h₂, map_sum]
    simp only [sum_mul]
    simp only [mul_sum]
  rw [minor_arc_fourth_power, h₃, map_sum]
  simp only [sum_mul]
  simp only [mul_sum, Complex.re_sum]

lemma minor_arc_fourth_moment_expansion {ι : Type*} (P : Finset ι)
    (S : Finset ℕ) (f : ι → ℕ → ℂ) :
    (∑ m ∈ S, ‖∑ p ∈ P, f p m‖ ^ 4) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        (∑ m ∈ S, f p₁ m * f p₂ m * conj (f p₃ m) * conj (f p₄ m)).re := by
  simp_rw [minor_arc_fourth_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p₁ _
  rw [sum_comm]
  apply sum_congr rfl
  intro p₂ _
  rw [sum_comm]
  apply sum_congr rfl
  intro p₃ _
  rw [sum_comm]
  apply sum_congr rfl
  intro p₄ _
  rw [Complex.re_sum]

lemma minor_arc_fourth_moment_bound {ι : Type*} (P : Finset ι)
    (S : Finset ℕ) (f : ι → ℕ → ℂ) :
    (∑ m ∈ S, ‖∑ p ∈ P, f p m‖ ^ 4) ≤
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        ‖∑ m ∈ S, f p₁ m * f p₂ m * conj (f p₃ m) * conj (f p₄ m)‖ := by
  rw [minor_arc_fourth_moment_expansion]
  repeat' apply sum_le_sum fun _ _ => ?_
  exact Complex.re_le_norm _

end TwoPointCorrelations

end OAI
end U25_17

section U25_18
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped ComplexConjugate

lemma minor_arc_geometric_nonneg {L : ℝ} (hL : 0 ≤ L) (α : ℝ) :
    0 ≤ minorArcGeometricBound L α := by
  unfold minorArcGeometricBound
  split_ifs
  · exact hL
  · exact le_min hL (by positivity)

lemma minor_arc_character_neg (α : ℝ) (n : ℕ) :
    additiveCharacter (-α) n = conj (additiveCharacter α n) := by
  simp only [additiveCharacter, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

lemma minor_arc_geometric_neg (L α : ℝ) :
    minorArcGeometricBound L (-α) = minorArcGeometricBound L α := by
  have hc : conj (additiveCharacter α 1) = 1 ↔ additiveCharacter α 1 = 1 := by
    constructor
    · intro h
      have he := congrArg conj h
      simpa only [map_one, conj_conj] using he
    · intro h
      rw [h, map_one]
  unfold minorArcGeometricBound
  rw [minor_arc_character_neg]
  by_cases h : additiveCharacter α 1 = 1
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
  · rw [ite_eq_right ((not_congr hc).mpr h), ite_eq_right h]
    have he : conj (additiveCharacter α 1) - 1 = conj (additiveCharacter α 1 - 1) := by
      rw [map_sub, map_one]
    rw [he, norm_conj]

lemma minor_arc_geometric_natAbs (L α : ℝ) (n : ℤ) :
    minorArcGeometricBound L ((n.natAbs : ℝ) * α) =
      minorArcGeometricBound L ((n : ℝ) * α) := by
  have he : (n.natAbs : ℝ) = |(n : ℝ)| := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs n)
    simpa only [Int.cast_natCast, Int.cast_abs] using h
  rw [he]
  by_cases hn : (0 : ℝ) ≤ n
  · rw [abs_of_nonneg hn]
  · rw [abs_of_neg (lt_of_not_ge hn), neg_mul, minor_arc_geometric_neg]

end TwoPointCorrelations

end OAI
end U25_18

section U25_19
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma minor_arc_origin_bounds (A B H k l m : ℕ) (hA : 0 < A)
    (hB : B ≤ 2 * A) (hk : k < A * m ∧ A * m ≤ k + H)
    (hl : l < B * m ∧ B * m ≤ l + H) :
    (B * k) / A - H ≤ l ∧ l ≤ (B * k) / A + 2 * H := by
  let c := (B * k) / A
  have hlo : A * c ≤ B * k := Nat.mul_div_le _ _
  have hhi : B * k < A * (c + 1) := Nat.lt_mul_div_succ _ hA
  have hlow : c ≤ B * m := by
    by_cases hB0 : B = 0
    · simp [c, hB0]
    · have hBpos : 0 < B := Nat.pos_of_ne_zero hB0
      have hmul : A * c < A * (B * m) := by nlinarith [hk.1]
      exact (Nat.le_of_lt ((Nat.mul_lt_mul_left hA).mp hmul))
  constructor
  · change c - H ≤ l
    omega
  · change l ≤ c + 2 * H
    have hmul₁ : A * l < A * (B * m) := Nat.mul_lt_mul_of_pos_left hl.1 hA
    have hmul₂ : A * (B * m) ≤ B * k + B * H := by
      nlinarith [hk.2]
    have hmul₃ : B * H ≤ 2 * A * H := Nat.mul_le_mul_right H hB
    have hmul : A * l < A * (c + 2 * H + 1) := by nlinarith
    have := (Nat.mul_lt_mul_left hA).mp hmul
    omega

lemma minor_arc_origin_count (X A B H k m : ℕ) (hA : 0 < A)
    (hB : B ≤ 2 * A) (hk : k < A * m ∧ A * m ≤ k + H) :
    ((range X).filter (fun l => l < B * m ∧ B * m ≤ l + H)).card ≤ 3 * H + 1 := by
  have hs : (range X).filter (fun l => l < B * m ∧ B * m ≤ l + H) ⊆
      Icc ((B * k) / A - H) ((B * k) / A + 2 * H) := by
    intro l hl
    exact mem_Icc.mpr (minor_arc_origin_bounds A B H k l m hA hB hk (mem_filter.mp hl).2)
  apply (card_le_card hs).trans
  rw [Nat.card_Icc]
  omega

end TwoPointCorrelations

end OAI
end U25_19

section U25_20
namespace OAI

namespace TwoPointCorrelations

lemma halasz_loglog_ten_pos : 0 < Real.log (Real.log (10:ℝ)) := by
  apply Real.log_pos
  have hh := Real.log_lt_log (Real.exp_pos 1)
    (show Real.exp 1 < (10:ℝ) by linarith [Real.exp_one_lt_three])
  simpa only [Real.log_exp] using hh

lemma halasz_bounded_length_ratio {B : ℝ} (hB : 10 ≤ B) {H : ℕ}
    (hH : 10 ≤ H) (hHB : (H:ℝ) ≤ B) :
    1 ≤ (Real.log B/Real.log (Real.log (10:ℝ)))*
      (Real.log (Real.log (H:ℝ))/Real.log H) := by
  have hHr : (10:ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : 0 < (H:ℝ) := by linarith
  have hB0 : 0 < B := by linarith
  have hlH : 0 < Real.log (H:ℝ) := Real.log_pos (by linarith)
  have hlB : 0 < Real.log B := Real.log_pos (by linarith)
  have hc := halasz_loglog_ten_pos
  have hLH : Real.log (10:ℝ) ≤ Real.log (H:ℝ) := Real.log_le_log (by norm_num) hHr
  have hLL : Real.log (Real.log (10:ℝ)) ≤ Real.log (Real.log (H:ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) hLH
  have hlogHB : Real.log (H:ℝ) ≤ Real.log B := Real.log_le_log hH0 hHB
  have hr : Real.log (Real.log (10:ℝ))/Real.log B ≤
      Real.log (Real.log (H:ℝ))/Real.log H :=
    (div_le_div_of_nonneg_left hc.le hlH hlogHB).trans
      (div_le_div_of_nonneg_right hLL hlH.le)
  have hh := mul_le_mul_of_nonneg_left hr (div_pos hlB hc).le
  have he : (Real.log B/Real.log (Real.log (10:ℝ)))*
      (Real.log (Real.log (10:ℝ))/Real.log B) = 1 := by field_simp
  rwa [he] at hh

lemma halasz_short_bounded_length (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) {B : ℝ} (hB : 10 ≤ B) (hH : 10 ≤ H) (hHB : (H:ℝ) ≤ B) (α : ℝ) :
    shortExponentialIntegral F X H α ≤
      (Real.log B/Real.log (Real.log (10:ℝ)))*X*H*
        (Real.log (Real.log (H:ℝ))/Real.log H) := by
  have hh := mul_le_mul_of_nonneg_right (halasz_bounded_length_ratio hB hH hHB)
    (mul_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg H) : (0:ℝ)≤X*H)
  calc
    _ ≤ (X:ℝ)*H := minor_arc_short_integral_trivial F hF X H α
    _ ≤ _ := by convert hh using 1 <;> ring

end TwoPointCorrelations

end OAI
end U25_20

section U25_21
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_short_outer_endpoint (B : ℕ → ℂ) (hB : OneBounded B)
    (Y Z D H : ℕ) (hYZ : Y ≤ Z+D) (α : ℝ) :
    shortExponentialIntegral B Y H α ≤
      shortExponentialIntegral B Z H α+(D:ℝ)*H := by
  simp only [shortExponentialIntegral_eq_sum]
  calc
    _ ≤ ∑ n ∈ range (Z+D), ‖shortExponentialSum B H α n‖ :=
      sum_le_sum_of_subset_of_nonneg (range_mono hYZ) (fun _ _ _ => norm_nonneg _)
    _ = (∑ n ∈ range Z, ‖shortExponentialSum B H α n‖)+
        ∑ n ∈ range D, ‖shortExponentialSum B H α ((Z+n : ℕ) : ℝ)‖ :=
      sum_range_add _ _ _
    _ ≤ (∑ n ∈ range Z, ‖shortExponentialSum B H α n‖)+
        ∑ _n ∈ range D, (H:ℝ) := add_le_add le_rfl (sum_le_sum (fun n _ => minor_arc_short_sum_trivial B hB H (Z+n) α))
    _ = _ := by simp

end TwoPointCorrelations

end OAI
end U25_21

section U25_22
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem mrt_dyadic_prefix_bound (f : ℕ → ℝ) (X W : ℕ) (H ε : ℝ)
    (hW : 1 ≤ W) (hH : 0 ≤ H) (hε : 0 ≤ ε) (hbudget : 1 ≤ ε*W)
    (hpos : ∀ n, 0 ≤ f n) (hbound : ∀ n, f n ≤ H)
    (hdyadic : ∀ n : ℕ, W ≤ n → 2*n ≤ X →
      (∑ k ∈ Ico n (2*n), f k) ≤ ε*n*H) :
    (∑ n ∈ range X, f n) ≤ 2*ε*X*H+2*W*H := by
  have hprefix : ∀ m : ℕ, m ≤ X →
      (∑ n ∈ range m, f n) ≤ 2*ε*m*H+2*W*H := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmX
      by_cases hm : m < 2*W
      · have hmR : (m:ℝ) ≤ 2*W := by exact_mod_cast (show m ≤ 2*W by omega)
        calc
          _ ≤ ∑ _n ∈ range m, H := sum_le_sum (fun n _ => hbound n)
          _ = (m:ℝ)*H := by simp
          _ ≤ 2*W*H := mul_le_mul_of_nonneg_right hmR hH
          _ ≤ 2*ε*m*H+2*W*H := le_add_of_nonneg_left (by positivity)
      · let n := m/2
        have hnW : W ≤ n := by dsimp [n]; omega
        have hnlt : n < m := by dsimp [n]; omega
        have hnX : n ≤ X := (Nat.le_of_lt hnlt).trans hmX
        have hnm : 2*n ≤ m := by dsimp [n]; omega
        have hmn : m ≤ 2*n+1 := by dsimp [n]; omega
        have hi := ih n hnlt hnX
        have hd := hdyadic n hnW (hnm.trans hmX)
        have hs : (∑ k ∈ range m, f k) ≤
            (∑ k ∈ range n, f k)+(∑ k ∈ Ico n (2*n), f k)+H := by
          calc
            _ ≤ ∑ k ∈ range (2*n+1), f k :=
              sum_le_sum_of_subset_of_nonneg (range_mono hmn) (fun k _ _ => hpos k)
            _ = (∑ k ∈ range (2*n), f k)+f (2*n) := sum_range_succ _ _
            _ ≤ (∑ k ∈ range (2*n), f k)+H := add_le_add le_rfl (hbound _)
            _ = _ := by rw [sum_range_add_sum_Ico _ (by omega : n ≤ 2*n)]
        have hnWR : (W:ℝ) ≤ n := by exact_mod_cast hnW
        have hen : 1 ≤ ε*n := hbudget.trans (mul_le_mul_of_nonneg_left hnWR hε)
        have hmR : 2*(n:ℝ) ≤ m := by exact_mod_cast hnm
        have hgap : H ≤ ε*n*H := by simpa using mul_le_mul_of_nonneg_right hen hH
        calc
          _ ≤ (2*ε*n*H+2*W*H)+(ε*n*H)+H := hs.trans (by linarith)
          _ ≤ 4*ε*n*H+2*W*H := by linarith
          _ ≤ 2*ε*m*H+2*W*H := by
            have hh := mul_le_mul_of_nonneg_left hmR (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hε) hH)
            nlinarith
  exact hprefix X le_rfl

end TwoPointCorrelations

end OAI
end U25_22

section U25_23
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

set_option maxHeartbeats 1600000 in
lemma mrt_short_sum_append (F : ℕ → ℂ) (a b v : ℕ) (α : ℝ) :
    shortExponentialSum F (a+b) α v =
      shortExponentialSum F a α v + shortExponentialSum F b α (v+a:ℕ) := by
  simp only [shortExponentialSum_at_nat, sum_Icc_shift]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [Nat.add_assoc]

lemma mrt_short_sum_blocks (F : ℕ → ℂ) (h K v : ℕ) (α : ℝ) :
    shortExponentialSum F (K*h) α v =
      ∑ j ∈ range K, shortExponentialSum F h α (v+j*h:ℕ) := by
  induction K with
  | zero =>
    simp only [zero_mul, shortExponentialSum_at_nat, sum_Icc_shift, sum_range_zero]
  | succ K ih =>
    rw [show (K+1)*h = K*h+h by ring, mrt_short_sum_append, ih, sum_range_succ]

lemma mrt_short_subdivision_pointwise (F : ℕ → ℂ) (hF : OneBounded F)
    (H h v : ℕ) (hh : 0 < h) (α : ℝ) :
    ‖shortExponentialSum F H α v‖ ≤
      (∑ j ∈ range (H/h), ‖shortExponentialSum F h α (v+j*h:ℕ)‖)+(h:ℝ) := by
  have he : H = (H/h)*h+H % h := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod H h).symm
  have hs := mrt_short_sum_append F ((H/h)*h) (H % h) v α
  rw [← he] at hs
  have hsum : ‖∑ j ∈ range (H/h), shortExponentialSum F h α (v+j*h:ℕ)‖ ≤
      ∑ j ∈ range (H/h), ‖shortExponentialSum F h α (v+j*h:ℕ)‖ :=
    norm_sum_le _ _
  have hrest₀ : ‖shortExponentialSum F (H % h) α (v+(H/h)*h:ℕ)‖ ≤ (H % h:ℕ) :=
    minor_arc_short_sum_trivial F hF (H % h) (v+(H/h)*h) α
  have hrest : ‖shortExponentialSum F (H % h) α (v+(H/h)*h:ℕ)‖ ≤ (h:ℝ) :=
    hrest₀.trans (by exact_mod_cast (Nat.mod_lt H hh).le)
  rw [hs, mrt_short_sum_blocks]
  exact (norm_add_le _ _).trans (add_le_add hsum hrest)

theorem mrt_short_integral_subdivision (F : ℕ → ℂ) (hF : OneBounded F)
    (X H h : ℕ) (hh : 0 < h) (α : ℝ) :
    shortExponentialIntegral F X H α ≤
      (H/h:ℕ)*shortExponentialIntegral F (X+H) h α+(X:ℝ)*h := by
  have hshift (j : ℕ) (hj : j ∈ range (H/h)) :
      (∑ v ∈ range X, ‖shortExponentialSum F h α (v+j*h:ℕ)‖) ≤
        ∑ v ∈ range (X+H), ‖shortExponentialSum F h α v‖ := by
    have hle : j*h ≤ H :=
      (Nat.mul_le_mul_right h (Nat.le_of_lt (mem_range.mp hj))).trans (Nat.div_mul_le_self H h)
    have hinj : Set.InjOn (fun v : ℕ => v+j*h) (range X) := by
      intro v _ w _ hvw
      exact Nat.add_right_cancel hvw
    calc
      _ = ∑ v ∈ (range X).image (fun v => v+j*h), ‖shortExponentialSum F h α v‖ := by
        rw [sum_image hinj]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro v hv
          obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
          exact mem_range.mpr (by have hw' := mem_range.mp hw; omega)
        · intro v _ _
          exact norm_nonneg _
  simp only [shortExponentialIntegral_eq_sum]
  calc
    _ ≤ ∑ v ∈ range X,
        ((∑ j ∈ range (H/h), ‖shortExponentialSum F h α (v+j*h:ℕ)‖)+(h:ℝ)) :=
      sum_le_sum (fun v _ => mrt_short_subdivision_pointwise F hF H h v hh α)
    _ = (∑ j ∈ range (H/h), ∑ v ∈ range X,
        ‖shortExponentialSum F h α (v+j*h:ℕ)‖)+(X:ℝ)*h := by
      rw [sum_add_distrib, sum_comm]
      simp
    _ ≤ (∑ _j ∈ range (H/h), ∑ v ∈ range (X+H),
        ‖shortExponentialSum F h α v‖)+(X:ℝ)*h := add_le_add (sum_le_sum hshift) le_rfl
    _ = _ := by simp

end TwoPointCorrelations

end OAI
end U25_23

section U25_24
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_band_complement {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (J I : Finset κ)
    (P : κ → Finset ι) (hI : I ⊆ J) (hsub : ∀ j ∈ J, P j ⊆ S)
    (hdis : Set.PairwiseDisjoint (J : Set κ) P) :
    S \ I.biUnion P = (S \ J.biUnion P) ∪ (J \ I).biUnion P := by
  ext p
  constructor
  · intro hp
    rcases mem_sdiff.mp hp with ⟨hpS, hpI⟩
    by_cases hpJ : p ∈ J.biUnion P
    · obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hpJ
      have hjI : j ∉ I := fun hi => hpI (mem_biUnion.mpr ⟨j, hi, hpj⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨hj, hjI⟩, hpj⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hpS, hpJ⟩)
  · intro hp
    rcases mem_union.mp hp with hp | hp
    · rcases mem_sdiff.mp hp with ⟨hpS, hpJ⟩
      refine mem_sdiff.mpr ⟨hpS, ?_⟩
      intro hpI
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hpI
      exact hpJ (mem_biUnion.mpr ⟨j, hI hj, hpj⟩)
    · obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
      rcases mem_sdiff.mp hj with ⟨hjJ, hjI⟩
      refine mem_sdiff.mpr ⟨hsub j hjJ hpj, ?_⟩
      intro hpI
      obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hpI
      have hne : i ≠ j := fun he => hjI (he ▸ hi)
      exact Finset.disjoint_left.mp (hdis (hI hi) hjJ hne) hpi hpj

lemma mrt_band_complement_disjoint {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (J I : Finset κ)
    (P : κ → Finset ι) :
    Disjoint (S \ J.biUnion P) ((J \ I).biUnion P) := by
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp'
  exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨j, (mem_sdiff.mp hj).1, hpj⟩)

theorem mrt_band_complement_product {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (J I : Finset κ)
    (P : κ → Finset ι) (a : ι → ℂ) (hI : I ⊆ J)
    (hsub : ∀ j ∈ J, P j ⊆ S) (hdis : Set.PairwiseDisjoint (J : Set κ) P) :
    (∏ p ∈ S \ I.biUnion P, a p) =
      (∏ p ∈ S \ J.biUnion P, a p) * ∏ j ∈ J \ I, ∏ p ∈ P j, a p := by
  rw [mrt_band_complement S J I P hI hsub hdis,
    prod_union (mrt_band_complement_disjoint S J I P)]
  congr 1
  exact prod_biUnion (fun i hi j hj hij =>
    hdis (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hij)

theorem mrt_euler_inclusion_exclusion {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (J : Finset κ)
    (P : κ → Finset ι) (a : ι → ℂ)
    (hsub : ∀ j ∈ J, P j ⊆ S) (hdis : Set.PairwiseDisjoint (J : Set κ) P) :
    (∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card * ∏ p ∈ S \ I.biUnion P, a p) =
      (∏ p ∈ S \ J.biUnion P, a p) *
        ∏ j ∈ J, ((∏ p ∈ P j, a p) - 1) := by
  rw [prod_sub, mul_sum]
  apply sum_congr rfl
  intro I hI
  rw [mrt_band_complement_product S J I P a (mem_powerset.mp hI) hsub hdis,
    prod_const_one, mul_one]
  ring

end TwoPointCorrelations

end OAI
end U25_24

section U25_25
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Metric Set
open scoped ComplexConjugate

local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

noncomputable def halaszCircleWindow (δ : ℝ) (x : AddCircle (1:ℝ)) : ℂ :=
  (closedBall 0 δ).indicator (fun _ => 1) x

lemma halasz_circle_window_memLp (δ : ℝ) :
    MemLp (halaszCircleWindow δ) 2 AddCircle.haarAddCircle :=
  (memLp_const (1:ℂ)).indicator measurableSet_closedBall.nullMeasurableSet

lemma halasz_circle_window_volume {δ : ℝ} (hδ : 0≤δ) (hδhalf : δ≤1/2) :
    AddCircle.haarAddCircle.real (closedBall (0:AddCircle (1:ℝ)) δ)=2*δ := by
  have hμ : (volume : Measure (AddCircle (1:ℝ)))=AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
  rw [← hμ,measureReal_def,AddCircle.volume_closedBall,
    min_eq_right (by linarith : 2*δ≤1),ENNReal.toReal_ofReal (by positivity)]

lemma halasz_circle_character_re {δ : ℝ} {n : ℤ}
    (hphase : 2*Real.pi*|(n:ℝ)| * δ≤1) (x : AddCircle (1:ℝ)) (hx : x∈closedBall 0 δ) :
    (1/2:ℝ)≤(fourier n x).re := by
  let y := AddCircle.equivIoc (1:ℝ) (-(1/2:ℝ)) x
  have hy : -(1/2:ℝ)<(y:ℝ) ∧ (y:ℝ)≤1/2 := by
    have hh := y.property
    change -(1/2:ℝ)<(y:ℝ) ∧ (y:ℝ)≤-(1/2:ℝ)+1 at hh
    constructor <;> linarith [hh.1,hh.2]
  have hyx : ((y:ℝ):AddCircle (1:ℝ))=x := AddCircle.coe_equivIoc
  have hn : ‖x‖=|(y:ℝ)| := by
    rw [← hyx]
    exact (AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num)).mpr
      (by simpa using abs_le.mpr ⟨hy.1.le,hy.2⟩)
  have hyδ : |(y:ℝ)|≤δ := by
    simpa only [mem_closedBall,dist_zero_right,hn] using hx
  have ha : |2*Real.pi*(n:ℝ)*(y:ℝ)|≤1 := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    exact (mul_le_mul_of_nonneg_left hyδ (by positivity)).trans hphase
  have hs : (2*Real.pi*(n:ℝ)*(y:ℝ))^2≤1 := by
    nlinarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*(n:ℝ)*(y:ℝ))
  rw [← hyx,fourier_coe_apply]
  have he : (Complex.exp (2*↑Real.pi*Complex.I*(n:ℂ)*(y:ℂ)/(1:ℂ))).re =
      Real.cos (2*Real.pi*(n:ℝ)*(y:ℝ)) := by
    rw [show 2*↑Real.pi*Complex.I*(n:ℂ)*(y:ℂ)/(1:ℂ)=
      ((2*Real.pi*(n:ℝ)*(y:ℝ):ℝ):ℂ)*Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  norm_num only [Complex.ofReal_one] at *
  rw [he]
  linarith

theorem halasz_circle_window_coefficient {δ : ℝ} {n : ℤ}
    (hδ : 0≤δ) (hδhalf : δ≤1/2) (hphase : 2*Real.pi*|(n:ℝ)| * δ≤1) :
    δ≤‖∫ x : AddCircle (1:ℝ), conj (fourier n x)*halaszCircleWindow δ x
      ∂AddCircle.haarAddCircle‖ := by
  have hi : IntegrableOn (fun x : AddCircle (1:ℝ) => conj (fourier n x))
      (closedBall 0 δ) AddCircle.haarAddCircle := by
    exact ((Complex.continuous_conj.comp (fourier n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have heq : (∫ x : AddCircle (1:ℝ), conj (fourier n x)*halaszCircleWindow δ x
      ∂AddCircle.haarAddCircle) =
      ∫ x in closedBall (0:AddCircle (1:ℝ)) δ, conj (fourier n x)
        ∂AddCircle.haarAddCircle := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x∈closedBall (0:AddCircle (1:ℝ)) δ <;>
      simp [halaszCircleWindow,hx]
  rw [heq]
  apply le_trans _ (Complex.re_le_norm _)
  change δ≤RCLike.re (∫ x in closedBall (0:AddCircle (1:ℝ)) δ,
    conj (fourier n x) ∂AddCircle.haarAddCircle)
  rw [← integral_re hi]
  have hh := setIntegral_mono_on (integrableOn_const (C := (1/2:ℝ))) hi.re
    measurableSet_closedBall (fun x hx => by
      change (1/2:ℝ)≤(conj (fourier n x)).re
      simpa only [Complex.conj_re] using halasz_circle_character_re hphase x hx)
  rw [setIntegral_const,smul_eq_mul,halasz_circle_window_volume hδ hδhalf] at hh
  linarith

end TwoPointCorrelations

end OAI
end U25_25
