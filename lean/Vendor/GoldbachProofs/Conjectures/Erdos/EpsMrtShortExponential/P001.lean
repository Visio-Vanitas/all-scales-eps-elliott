import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

section U1_0
namespace OAI

noncomputable section
open scoped BigOperators
open Finset

namespace Problem337.SelbergError

def divisorTupleCount (k n : ℕ) : ℕ :=
  (ArithmeticFunction.zeta ^ k) n

private lemma sum_divisorsAntidiagonal_le_rectangle (N : ℕ)
    (F : ℕ × ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, F x) ≤
      ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, F x := by
  have hdisj : Set.PairwiseDisjoint (Icc 1 N : Finset ℕ)
      Nat.divisorsAntidiagonal := by
    intro n hn m hm hnm
    apply disjoint_left.mpr
    intro x hxn hxm
    exact hnm ((Nat.mem_divisorsAntidiagonal.mp hxn).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hxm).1)
  rw [← sum_biUnion hdisj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_biUnion.mp hx
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hxn
    have ha : 0 < x.1 := by
      by_contra h
      have : x.1 = 0 := by omega
      simp [this] at hprod
      omega
    have hb : 0 < x.2 := by
      by_contra h
      have : x.2 = 0 := by omega
      simp [this] at hprod
      omega
    have haN : x.1 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.2, hprod.symm⟩).trans (mem_Icc.mp hn).2
    have hbN : x.2 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.1, by simpa [Nat.mul_comm] using hprod.symm⟩).trans (mem_Icc.mp hn).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha, haN⟩, mem_Icc.mpr ⟨hb, hbN⟩⟩
  · intro x hx hxnot
    exact hF x

theorem harmonic_convolution_le (f g : ArithmeticFunction ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((f * g) n : ℝ) / n) ≤
      (∑ a ∈ Icc 1 N, (f a : ℝ) / a) *
      (∑ b ∈ Icc 1 N, (g b : ℝ) / b) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) := by
      apply sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div]
      apply sum_congr rfl
      intro x hx
      have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [Nat.cast_mul, ← hp, Nat.cast_mul]
      ring
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) :=
      sum_divisorsAntidiagonal_le_rectangle N _ (by intro x; positivity)
    _ = _ := by rw [sum_product, sum_mul_sum]

lemma zeta_harmonic_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, (ArithmeticFunction.zeta n : ℝ) / n) =
      (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  simp [ArithmeticFunction.zeta_apply_ne hn0]

theorem divisorTuple_harmonic_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) / n) ≤
      (harmonic N : ℝ) ^ k := by
  induction k with
  | zero =>
    simp only [divisorTupleCount, pow_zero, ArithmeticFunction.one_apply]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_div, zero_div]
    by_cases hN : 1 ≤ N
    · simp [hN]
    · have : N = 0 := by omega
      simp [this]
  | succ k ih =>
    have h := harmonic_convolution_le (ArithmeticFunction.zeta ^ k)
      ArithmeticFunction.zeta N
    rw [zeta_harmonic_sum] at h
    calc
      _ ≤ (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) / n) *
          (harmonic N : ℝ) := by simpa [divisorTupleCount, pow_succ] using h
      _ ≤ (harmonic N : ℝ) ^ k * (harmonic N : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by rw [harmonic, Rat.cast_sum]; positivity)
      _ = _ := (pow_succ _ _).symm

theorem divisorTuple_sum_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ)) ≤
      (N : ℝ) * (harmonic N : ℝ) ^ k := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (N : ℝ) * ((divisorTupleCount k n : ℝ) / n) := by
      apply sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      rw [← mul_div_assoc, le_div_iff₀ hn0]
      nlinarith [show (0 : ℝ) ≤ divisorTupleCount k n by positivity]
    _ = (N : ℝ) * ∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) / n :=
      (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (divisorTuple_harmonic_le k N) (by positivity)

theorem divisorTupleCount_prime (k p : ℕ) (hp : p.Prime) :
    divisorTupleCount k p = k := by
  induction k with
  | zero => simp [divisorTupleCount, hp.ne_one]
  | succ k ih =>
    have h1 : (ArithmeticFunction.zeta ^ k) 1 = 1 :=
      ArithmeticFunction.isMultiplicative_zeta.pow.1
    change (ArithmeticFunction.zeta ^ (k + 1)) p = k + 1
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, hp.divisors]
    change (ArithmeticFunction.zeta ^ k) p = k at ih
    simp [hp.ne_one.symm, h1, ih, Nat.add_comm]

theorem divisorTupleCount_squarefree (k n : ℕ) (hn : Squarefree n) :
    divisorTupleCount k n = k ^ n.primeFactors.card := by
  have hmult := (ArithmeticFunction.isMultiplicative_zeta.pow
    (k := k)).prod_primeFactors hn
  change (ArithmeticFunction.zeta ^ k) n = _
  rw [← hmult]
  calc
    _ = ∏ p ∈ n.primeFactors, k := by
      apply prod_congr rfl
      intro p hp
      exact divisorTupleCount_prime k p (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp

theorem divisorTuple_sum_le_log (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ)) ≤
      (N : ℝ) * (1 + Real.log N) ^ k := by
  refine (divisorTuple_sum_le k N).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by rw [harmonic, Rat.cast_sum]; positivity)
    (harmonic_le_one_add_log N) k

theorem sum_squarefree_pow_le (S : Finset ℕ) (k N : ℕ)
    (hS : ∀ n ∈ S, Squarefree n) (hSN : S ⊆ Icc 1 N) :
    (∑ n ∈ S, (k : ℝ) ^ n.primeFactors.card) ≤
      (N : ℝ) * (1 + Real.log N) ^ k := by
  calc
    _ = ∑ n ∈ S, (divisorTupleCount k n : ℝ) := by
      apply sum_congr rfl
      intro n hn
      rw [divisorTupleCount_squarefree k n (hS n hn), Nat.cast_pow]
    _ ≤ ∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hSN (by intros; positivity)
    _ ≤ _ := divisorTuple_sum_le_log k N

end Problem337.SelbergError

end

end OAI
end U1_0

section U1_1
namespace OAI

noncomputable section

open scoped BigOperators

namespace Problem337

def GoldbachSieveRoot (u d : ℕ) :=
  {x : ZMod d // x * ((u : ZMod d) - x) = 0}

def goldbachSieveRootCount (u d : ℕ) : ℕ :=
  Nat.card (GoldbachSieveRoot u d)

def goldbachSieveRootEquiv (u a b : ℕ) (hab : a.Coprime b) :
    GoldbachSieveRoot u (a * b) ≃
      GoldbachSieveRoot u a × GoldbachSieveRoot u b := by
  let e := ZMod.chineseRemainder hab
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change x * ((u : ZMod (a * b)) - x) = 0 ↔
    (e x).1 * ((u : ZMod a) - (e x).1) = 0 ∧
      (e x).2 * ((u : ZMod b) - (e x).2) = 0
  have h := e.injective.eq_iff (a := x * ((u : ZMod (a * b)) - x)) (b := 0)
  simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.mk_zero_zero,
    Prod.mul_def, Prod.sub_def, Prod.fst_natCast, Prod.snd_natCast,
    Prod.mk.injEq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using h.symm

theorem goldbachSieveRootCount_mul (u a b : ℕ) (hab : a.Coprime b) :
    goldbachSieveRootCount u (a * b) =
      goldbachSieveRootCount u a * goldbachSieveRootCount u b := by
  unfold goldbachSieveRootCount
  rw [Nat.card_congr (goldbachSieveRootEquiv u a b hab), Nat.card_prod]

@[simp] theorem goldbachSieveRootCount_one (u : ℕ) :
    goldbachSieveRootCount u 1 = 1 := by
  unfold goldbachSieveRootCount GoldbachSieveRoot
  have e : {x : ZMod 1 // x * ((u : ZMod 1) - x) = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  rw [Nat.card_congr e, Nat.card_zmod]

theorem goldbachSieveRootCount_prime (u p : ℕ) (hp : p.Prime) :
    goldbachSieveRootCount u p = if p ∣ u then 1 else 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hroots : (Finset.univ.filter
      (fun x : ZMod p => x * ((u : ZMod p) - x) = 0)) = {0, (u : ZMod p)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
    tauto
  unfold goldbachSieveRootCount GoldbachSieveRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hroots]
  by_cases h : p ∣ u
  · simp [h, (ZMod.natCast_eq_zero_iff u p).mpr h]
  · have hne : (u : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff u p).not.mpr h
    simp [h, Ne.symm hne]

theorem goldbachSieveRootCount_prod_primes (u : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    goldbachSieveRootCount u (∏ p ∈ s, p) =
      ∏ p ∈ s, goldbachSieveRootCount u p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      have hpp := hs p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply (Nat.coprime_primes hpp (hsp q hq)).mpr
        intro heq
        exact hp (heq ▸ hq)
      rw [Finset.prod_insert hp, goldbachSieveRootCount_mul u p _ hcop,
        ih hsp, Finset.prod_insert hp]

theorem goldbachSieveRootCount_squarefree (u d : ℕ) (hd : Squarefree d) :
    goldbachSieveRootCount u d =
      ∏ p ∈ d.primeFactors, if p ∣ u then 1 else 2 := by
  calc
    goldbachSieveRootCount u d =
        goldbachSieveRootCount u (∏ p ∈ d.primeFactors, p) := by
          rw [Nat.prod_primeFactors_of_squarefree hd]
    _ = ∏ p ∈ d.primeFactors, goldbachSieveRootCount u p :=
      goldbachSieveRootCount_prod_primes u d.primeFactors
        (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact goldbachSieveRootCount_prime u p (Nat.mem_primeFactors.mp hp).1

def goldbachSieveDensity (u : ℕ) : ArithmeticFunction ℝ where
  toFun d := (goldbachSieveRootCount u d : ℝ) / (d : ℝ)
  map_zero' := by simp

@[simp] theorem goldbachSieveDensity_apply (u d : ℕ) :
    goldbachSieveDensity u d = (goldbachSieveRootCount u d : ℝ) / (d : ℝ) := rfl

theorem goldbachSieveDensity_isMultiplicative (u : ℕ) :
    (goldbachSieveDensity u).IsMultiplicative := by
  constructor
  · simp
  · intro a b hab
    simp only [goldbachSieveDensity_apply, goldbachSieveRootCount_mul u a b hab,
      Nat.cast_mul, mul_div_mul_comm]

theorem goldbachSieveDensity_prime (u p : ℕ) (hp : p.Prime) :
    goldbachSieveDensity u p = if p ∣ u then 1 / (p : ℝ) else 2 / (p : ℝ) := by
  rw [goldbachSieveDensity_apply, goldbachSieveRootCount_prime u p hp]
  split_ifs <;> norm_num

theorem goldbachSieveDensity_prime_pos (u p : ℕ) (hp : p.Prime) :
    0 < goldbachSieveDensity u p := by
  rw [goldbachSieveDensity_prime u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs <;> positivity

theorem goldbachSieveDensity_prime_lt_one (u p : ℕ) (hp : p.Prime)
    (hparity : p = 2 → 2 ∣ u) : goldbachSieveDensity u p < 1 := by
  rw [goldbachSieveDensity_prime u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs with h
  · rw [div_lt_one hpR]
    exact_mod_cast hp.one_lt
  · have hp2 : 2 < p := by
      have := hp.two_le
      by_contra hnot
      have heq : p = 2 := by omega
      exact h (heq ▸ hparity heq)
    rw [div_lt_one hpR]
    exact_mod_cast hp2

end Problem337

end

end OAI
end U1_1

section U1_2
namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.PrimePairSieve

def fiberWeight (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℝ :=
  ((A.filter (fun x => f x = y)).card : ℝ)

lemma fiberWeight_nonneg (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) :
    0 ≤ fiberWeight A f y := by
  exact Nat.cast_nonneg _

lemma sum_fiberWeight_indicator (A : Finset ℕ) (f : ℕ → ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (∑ y ∈ A.image f, if p y then fiberWeight A f y else 0) =
      ((A.filter (fun x => p (f x))).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  unfold fiberWeight
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, _, hp⟩
    exact ⟨hx, hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨hx, Finset.mem_image_of_mem f hx, hp⟩

def imageSieve (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) : BoundingSieve where
  support := A.image f
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fiberWeight A f
  weights_nonneg := fiberWeight_nonneg A f
  totalMass := A.card
  nu := ν
  nu_mult := hν
  nu_pos_of_prime := hνpos
  nu_lt_one_of_prime := hνlt

lemma imageSieve_multSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).multSum d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) := by
  exact sum_fiberWeight_indicator A f (fun y => d ∣ y)

lemma imageSieve_siftedSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) :
    (imageSieve A f P hP ν hν hνpos hνlt).siftedSum =
      ((A.filter (fun x => P.Coprime (f x))).card : ℝ) := by
  exact sum_fiberWeight_indicator A f (fun y => P.Coprime y)

def primePairs (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).filter (fun x => x.Prime ∧ (N - x).Prime)

def siftedPairs (N P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).filter (fun x => P.Coprime (x * (N - x)))

theorem primePairs_subset (N P : ℕ) (hP : P ≠ 0) :
    primePairs N ⊆ siftedPairs N P ∪
      (P.primeFactors ∪ P.primeFactors.image (fun p => N - p)) := by
  intro x hx
  obtain ⟨hxI, hxprime, hother⟩ := Finset.mem_filter.mp hx
  have hxN : x ≤ N := by
    have := (Finset.mem_Icc.mp hxI).2
    omega
  by_cases hxdvd : x ∣ P
  · exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨hxprime, hxdvd, hP⟩))
  by_cases hydvd : N - x ∣ P
  · apply Finset.mem_union_right
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨N - x, Nat.mem_primeFactors.mpr ⟨hother, hydvd, hP⟩,
      Nat.sub_sub_self hxN⟩
  apply Finset.mem_union_left
  apply Finset.mem_filter.mpr
  exact ⟨hxI, ((hxprime.coprime_iff_not_dvd.mpr hxdvd).symm).mul_right
    ((hother.coprime_iff_not_dvd.mpr hydvd).symm)⟩

theorem card_primePairs_le_sifted (N P : ℕ) (hP : P ≠ 0) :
    (primePairs N).card ≤ (siftedPairs N P).card + 2 * P.primeFactors.card := by
  calc
    (primePairs N).card ≤
        (siftedPairs N P ∪ (P.primeFactors ∪
          P.primeFactors.image (fun p => N - p))).card :=
      Finset.card_le_card (primePairs_subset N P hP)
    _ ≤ (siftedPairs N P).card + (P.primeFactors ∪
          P.primeFactors.image (fun p => N - p)).card := Finset.card_union_le _ _
    _ ≤ (siftedPairs N P).card +
        (P.primeFactors.card + (P.primeFactors.image (fun p => N - p)).card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ (siftedPairs N P).card + 2 * P.primeFactors.card := by
      have := Finset.card_image_le (s := P.primeFactors) (f := fun p => N - p)
      omega

lemma imageSieve_rem (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).rem d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) - ν d * A.card := by
  rw [BoundingSieve.rem, imageSieve_multSum]
  rfl

theorem primePairs_lambdaSquared_bound (N P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1)
    (w : ℕ → ℝ) (hw : w 1 = 1) :
    ((primePairs N).card : ℝ) ≤
      ((Finset.Icc 1 (N - 1)).card : ℝ) *
        (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared w d * ν d) +
      (∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d| *
        |(((Finset.Icc 1 (N - 1)).filter
            (fun x => d ∣ x * (N - x))).card : ℝ) -
          ν d * (Finset.Icc 1 (N - 1)).card|) +
      2 * P.primeFactors.card := by
  let s := imageSieve (Finset.Icc 1 (N - 1)) (fun x => x * (N - x))
    P hP ν hν hνpos hνlt
  have hcard : ((primePairs N).card : ℝ) ≤
      ((siftedPairs N P).card : ℝ) + 2 * P.primeFactors.card := by
    exact_mod_cast card_primePairs_le_sifted N P hP.ne_zero
  have hs : s.siftedSum = ((siftedPairs N P).card : ℝ) :=
    imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hb := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared w) (BoundingSieve.upperMoebius_lambdaSquared w hw)
  have herr : s.errSum (BoundingSieve.lambdaSquared w) =
      ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d| *
        |(((Finset.Icc 1 (N - 1)).filter
            (fun x => d ∣ x * (N - x))).card : ℝ) -
          ν d * (Finset.Icc 1 (N - 1)).card| := by
    unfold BoundingSieve.errSum
    simp only [s, imageSieve_rem]
    rfl
  rw [hs, herr] at hb
  change ((siftedPairs N P).card : ℝ) ≤
    ((Finset.Icc 1 (N - 1)).card : ℝ) *
      (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared w d * ν d) + _ at hb
  linarith

end Problem337.PrimePairSieve

end

end OAI
end U1_2

section U1_3
namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337

theorem card_range_zmod_eq {d : ℕ} [NeZero d] (N : ℕ) (r : ZMod d) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r)).card =
      N / d + if r.val < N % d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  have he : (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r) =
      (Finset.range N).filter (fun n => Nat.ModEq d n r.val) := by
    apply Finset.filter_congr
    intro n hn
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff n r.val d)
  rw [he, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hd r.val, Nat.mod_eq_of_lt r.val_lt]

theorem card_range_zmod_mem {d : ℕ} [NeZero d] (N : ℕ) (S : Finset (ZMod d)) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card =
      (N / d) * S.card + (S.filter (fun r => r.val < N % d)).card := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) S
    (fun n : ℕ => (n : ZMod d))]
  simp_rw [card_range_zmod_eq]
  rw [Finset.sum_add_distrib]
  simp [mul_comm]

theorem abs_card_range_zmod_mem_sub {d : ℕ} [NeZero d]
    (N : ℕ) (S : Finset (ZMod d)) :
    |(((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card : ℝ) -
      (N : ℝ) * S.card / d| ≤ (S.card : ℝ) := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hr : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N (NeZero.pos d)
  have hq : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by
    exact_mod_cast (show N = (N / d) * d + N % d by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod N d).symm)
  have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (S.filter (fun r => r.val < N % d)).card := Nat.cast_nonneg _
  have hts : ((S.filter (fun r => r.val < N % d)).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_filter_le S (fun r => r.val < N % d)
  have hfrac0 : (0 : ℝ) ≤ (N % d : ℕ) / d := by positivity
  have hfrac1 : ((N % d : ℕ) : ℝ) / d ≤ 1 := (div_le_one hd).2 hr.le
  have hmain : (N : ℝ) * S.card / d =
      (N / d : ℕ) * (S.card : ℝ) + ((N % d : ℕ) : ℝ) / d * S.card := by
    rw [hq]
    field_simp
  rw [card_range_zmod_mem, Nat.cast_add, Nat.cast_mul, hmain]
  rw [abs_le]
  constructor <;> nlinarith

end Problem337

end

end OAI
end U1_3

section U1_4
namespace OAI

noncomputable section

open scoped BigOperators
open Finset

namespace Problem337.SelbergError

theorem sum_lambdaSquared_mul (P : ℕ) (hP : P ≠ 0)
    (lam f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared lam d * f d) =
      ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        lam a * lam b * f (Nat.lcm a b) := by
  have henlarge (g : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then g a b d else 0) =
      ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then g a b d else 0 := by
    congr! 1 with d hd
    rw [Nat.mem_divisors] at hd
    have heq : ∀ a b, (a ∣ d ∧ b ∣ d ∧ d = Nat.lcm a b) =
        (d = Nat.lcm a b) := by
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, heq]
  calc
    _ = ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := by
      simp [BoundingSieve.lambdaSquared, sum_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := henlarge _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      have hlcm : Nat.lcm a b ∈ P.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
          ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩, hP⟩
      rw [sum_ite_eq_of_mem' _ _ _ hlcm]

theorem abs_lambdaSquared_le (lam : ℕ → ℝ) (d : ℕ) :
    |BoundingSieve.lambdaSquared lam d| ≤
      BoundingSieve.lambdaSquared (fun n => |lam n|) d := by
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ a ∈ d.divisors, |∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        |if d = Nat.lcm a b then lam a * lam b else 0| := by
      apply sum_le_sum
      intro a ha
      exact abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_ite, abs_mul, abs_zero]

theorem errSum_lambdaSquared_le (s : BoundingSieve) (lam : ℕ → ℝ) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        BoundingSieve.lambdaSquared (fun n => |lam n|) d * |s.rem d| := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right (abs_lambdaSquared_le lam d) (abs_nonneg _)
    _ = _ := sum_lambdaSquared_mul s.prodPrimes
      BoundingSieve.prodPrimes_ne_zero _ _

theorem errSum_lambdaSquared_le_sq (s : BoundingSieve) (lam w : ℕ → ℝ)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ w a * w b) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      (∑ d ∈ s.prodPrimes.divisors, |lam d| * w d) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := errSum_lambdaSquared_le s lam
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * (w a * w b) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left (hrem a ha b hb) (by positivity)
    _ = _ := by
      rw [sq, sum_mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      ring

end Problem337.SelbergError

end

end OAI
end U1_4

section U1_5
namespace OAI
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset ArithmeticFunction

namespace Problem337.SelbergOptimal

theorem sum_multiples_complement (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd

def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)

theorem sum_upperInverse (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [sum_multiples_complement P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]

theorem upperInverse_one (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]

def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [ite_eq_left hz]
    exact s.selbergTerms_pos (one_dvd _)

def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0

def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0

theorem optimalWeight_transform (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, ite_eq_left hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := sum_upperInverse _ _ s.prodPrimes_ne_zero hl _

theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, ite_eq_left (one_dvd _), s.nu_mult.map_one, div_one,
    upperInverse_one _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG

theorem mainSum_optimalWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [optimalWeight_transform s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp

theorem siftedSum_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s hz))
  rw [mainSum_optimalWeight s hz, mul_one_div] at h
  exact h

theorem optimalWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (hzd : z < d) :
    optimalWeight s z d = 0 := by
  unfold optimalWeight
  split_ifs with hdP
  · suffices upperInverse s.prodPrimes (optimalDiagonal s z) d = 0 by rw [this, zero_div]
    unfold upperInverse
    apply Finset.sum_eq_zero
    intro x hx
    have hx2 : x.2 ∣ s.prodPrimes / d :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP : x.2 ∣ s.prodPrimes := hx2.trans (Nat.div_dvd_of_dvd hdP)
    have hdx : d ∣ s.prodPrimes / x.2 := by
      apply (Nat.dvd_div_iff_mul_dvd hxP).2
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hdP).1 hx2
    have hpos : 0 < s.prodPrimes / x.2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hxP)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hxP))
    have hlong : z < s.prodPrimes / x.2 := hzd.trans_le (Nat.le_of_dvd hpos hdx)
    simp [optimalDiagonal, not_le.mpr hlong]
  · rfl

theorem abs_upperInverse_le (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    |upperInverse P y d| ≤ ∑ e ∈ P.divisors, |y e| := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b))]
  calc
    _ ≤ ∑ e ∈ (P / d).divisors, |(μ ((P / d) / e) : ℝ) * y (P / e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ (P / d).divisors, |y (P / e)| := by
      apply Finset.sum_le_sum
      intro e he
      have hmu : |(μ ((P / d) / e) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (P / d) / e)
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hmu (abs_nonneg (y (P / e)))
    _ ≤ ∑ e ∈ P.divisors, |y (P / e)| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        exact Nat.mem_divisors.mpr
          ⟨(Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd hd), hP⟩
      · intro e he hnot
        exact abs_nonneg _
    _ = _ := Nat.sum_div_divisors P (fun e => |y e|)

theorem sum_abs_optimalDiagonal (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, |optimalDiagonal s z d|) = 1 := by
  have hG := normalizer_pos s hz
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hg := s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)
      have hmu : |(μ d : ℝ)| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs
      · rw [abs_div, abs_mul, hmu, abs_of_pos hg, abs_of_pos hG, one_mul]
      · simp
    _ = 1 := div_self hG.ne'

theorem abs_optimalWeight_le (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z)
    (hd : d ∣ s.prodPrimes) :
    |optimalWeight s z d| ≤ (s.nu d)⁻¹ := by
  rw [optimalWeight, ite_eq_left hd, abs_div, abs_of_pos (s.nu_pos_of_dvd_prodPrimes hd)]
  have h := abs_upperInverse_le s.prodPrimes d s.prodPrimes_ne_zero hd
    (optimalDiagonal s z)
  rw [sum_abs_optimalDiagonal s hz] at h
  simpa only [one_div] using div_le_div_of_nonneg_right h
    (s.nu_pos_of_dvd_prodPrimes hd).le

theorem upperInverse_eq_sum_multiples (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    upperInverse P y d =
      ∑ e ∈ P.divisors, if d ∣ e then (μ (e / d) : ℝ) * y e else 0 := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b)),
    ← sum_multiples_complement P d hP hd
      (fun e => (μ ((P / d) / e) : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro e he
  have heP := Nat.dvd_of_mem_divisors he
  rw [Nat.div_div_self heP hP]
  split_ifs with hde
  · have hPe : 0 < P / e := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) heP)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP heP))
    have hquot : (P / d) / (P / e) = e / d := by
      rw [← Nat.div_mul_div heP hde, Nat.mul_comm, Nat.mul_div_cancel _ hPe]
    rw [hquot]
  · rfl

theorem sum_multiples_eq (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (f : ℕ → ℝ) :
    (∑ e ∈ P.divisors, if d ∣ e then f e else 0) =
      ∑ t ∈ (P / d).divisors, f (d * t) := by
  calc
    _ = ∑ e ∈ P.divisors, if d ∣ e then f (P / (P / e)) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hP]
    _ = ∑ t ∈ (P / d).divisors, f (P / t) :=
      sum_multiples_complement P d hP hd (fun t => f (P / t))
    _ = ∑ t ∈ (P / d).divisors, f (d * t) := by
      rw [← Nat.sum_div_divisors (P / d) (fun t => f (P / t))]
      apply Finset.sum_congr rfl
      intro t ht
      have htQ := Nat.dvd_of_mem_divisors ht
      have hQpos : 0 < P / d := Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hd)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd))
      have hQt : 0 < (P / d) / t := Nat.div_pos (Nat.le_of_dvd hQpos htQ)
        (Nat.pos_of_mem_divisors ht)
      have hprod : ((P / d) / t) * (d * t) = P := by
        calc
          _ = d * (((P / d) / t) * t) := by ring
          _ = d * (P / d) := by rw [Nat.div_mul_cancel htQ]
          _ = P := Nat.mul_div_cancel' hd
      congr 1
      conv_lhs => arg 1; rw [← hprod]
      exact Nat.mul_div_cancel_left (d * t) hQt

theorem moebius_div_mul (e d : ℕ) (he : Squarefree e) (hd : d ∣ e) :
    (μ (e / d) : ℝ) * (μ e : ℝ) = (μ d : ℝ) := by
  have hm : d * (e / d) = e := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (e / d) := Nat.coprime_of_squarefree_mul (hm.symm ▸ he)
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hm] at hmu
  have heq : (μ e : ℝ) = (μ d : ℝ) * (μ (e / d) : ℝ) := by exact_mod_cast hmu
  have hsquare : (μ (e / d) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (he.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [heq]
  calc
    _ = (μ d : ℝ) * (μ (e / d) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hsquare, mul_one]

def complementNormalizer (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ t ∈ (s.prodPrimes / d).divisors, if t ≤ z / d then s.selbergTerms t else 0

theorem optimalWeight_formula (s : BoundingSieve) (z d : ℕ)
    (hd : d ∣ s.prodPrimes) :
    optimalWeight s z d = (μ d : ℝ) * s.selbergTerms d / s.nu d *
      (complementNormalizer s z d / normalizer s z) := by
  rw [optimalWeight, ite_eq_left hd,
    upperInverse_eq_sum_multiples _ _ s.prodPrimes_ne_zero hd]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hsum :
      (∑ e ∈ s.prodPrimes.divisors,
        if d ∣ e then (μ (e / d) : ℝ) * optimalDiagonal s z e else 0) =
      (μ d : ℝ) / normalizer s z *
        (s.selbergTerms d * complementNormalizer s z d) := by
    calc
      _ = (μ d : ℝ) / normalizer s z *
          (∑ e ∈ s.prodPrimes.divisors,
            if d ∣ e then (if e ≤ z then s.selbergTerms e else 0) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hde : d ∣ e
        · rw [ite_eq_left hde, ite_eq_left hde]
          unfold optimalDiagonal
          split_ifs with hez
          · rw [mul_div_assoc, ← mul_assoc,
              moebius_div_mul e d (s.squarefree_of_mem_divisors_prodPrimes he) hde]
            ring
          · simp
        · simp [hde]
      _ = (μ d : ℝ) / normalizer s z *
          (∑ t ∈ (s.prodPrimes / d).divisors,
            if d * t ≤ z then s.selbergTerms (d * t) else 0) := by
        rw [sum_multiples_eq _ _ s.prodPrimes_ne_zero hd]
      _ = _ := by
        congr 1
        unfold complementNormalizer
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htQ := Nat.dvd_of_mem_divisors ht
        have hdt : d * t ∣ s.prodPrimes := by
          simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).1 htQ
        have hcop : d.Coprime t := Nat.coprime_of_squarefree_mul
          (s.squarefree_of_dvd_prodPrimes hdt)
        have hiff : d * t ≤ z ↔ t ≤ z / d := by
          rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm]
        simp only [hiff]
        split_ifs
        · exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        · simp
  rw [hsum]
  ring

end Problem337.SelbergOptimal

end

end OAI
end U1_5

section U1_6
namespace OAI

namespace J970

section

namespace ErdosImplicitCurvature

abbrev Bivariate := MvPolynomial (Fin 2) ℝ

noncomputable def peval (Q : Bivariate) (x y : ℝ) : ℝ :=
  MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) Q

noncomputable def partialX (Q : Bivariate) : Bivariate := MvPolynomial.pderiv 0 Q
noncomputable def partialY (Q : Bivariate) : Bivariate := MvPolynomial.pderiv 1 Q

@[simp] theorem peval_C (c x y : ℝ) : peval (MvPolynomial.C c) x y = c := by
  simp [peval]
@[simp] theorem peval_add (P Q : Bivariate) (x y : ℝ) :
    peval (P+Q) x y = peval P x y+peval Q x y := by simp [peval]
@[simp] theorem peval_mul (P Q : Bivariate) (x y : ℝ) :
    peval (P*Q) x y = peval P x y*peval Q x y := by simp [peval]
@[simp] theorem peval_X_zero (x y : ℝ) : peval (MvPolynomial.X 0) x y = x := by simp [peval]
@[simp] theorem peval_X_one (x y : ℝ) : peval (MvPolynomial.X 1) x y = y := by simp [peval]
@[simp] theorem peval_zero (x y : ℝ) : peval 0 x y = 0 := by simp [peval]
@[simp] theorem peval_one (x y : ℝ) : peval 1 x y = 1 := by simp [peval]

theorem mixed_partials (Q : Bivariate) : partialY (partialX Q) = partialX (partialY Q) := by
  classical
  ext m
  simp [partialX, partialY, MvPolynomial.coeff_pderiv, add_assoc, add_left_comm, add_comm, mul_left_comm, mul_comm]

theorem hasDerivAt_peval (Q : Bivariate) (u v : ℝ → ℝ) (du dv x : ℝ)
    (hu : HasDerivAt u du x) (hv : HasDerivAt v dv x) :
    HasDerivAt (fun t => peval Q (u t) (v t))
      (peval (partialX Q) (u x) (v x)*du+peval (partialY Q) (u x) (v x)*dv) x := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa [partialX, partialY, MvPolynomial.pderiv_C] using hasDerivAt_const x c
  | add P Q hP hQ =>
      have h := (hP.add hQ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun t => peval_add P Q (u t) (v t)))
      apply h.congr_deriv
      simp only [partialX, partialY, map_add, peval_add]
      ring
  | mul_X P i hP =>
      fin_cases i
      · have h := (hP.mul hu).congr_of_eventuallyEq
          (Filter.Eventually.of_forall (fun t => show peval (P*MvPolynomial.X 0) (u t) (v t) =
            peval P (u t) (v t)*u t by simp))
        apply h.congr_deriv
        simp [partialX, partialY]
        ring
      · have h := (hP.mul hv).congr_of_eventuallyEq
          (Filter.Eventually.of_forall (fun t => show peval (P*MvPolynomial.X 1) (u t) (v t) =
            peval P (u t) (v t)*v t by simp))
        apply h.congr_deriv
        simp [partialX, partialY]
        ring

theorem hasDerivAt_peval_graph (Q : Bivariate) (f : ℝ → ℝ) (df x : ℝ)
    (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => peval Q t (f t))
      (peval (partialX Q) x (f x)+peval (partialY Q) x (f x)*df) x := by
  simpa using hasDerivAt_peval Q id f 1 df x (hasDerivAt_id x) hf

end ErdosImplicitCurvature

end

end J970

end OAI
end U1_6

section U1_7
namespace OAI

namespace J970

section

namespace ErdosInverseHits

def hitLength (Y M b : ℕ) : ℕ := (Y+M-b)/M

theorem lt_hitLength_iff (Y M b j : ℕ) (hM : 0 < M) (hb : b ≤ M) :
    j < hitLength Y M b ↔ b+M*j ≤ Y := by
  unfold hitLength
  rw [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le hM,
    Nat.le_sub_iff_add_le (by omega : b ≤ Y+M)]
  constructor <;> intro h <;> nlinarith

theorem exists_positive_coordinate (M b n : ℕ) (_hM : 0 < M)
    (hb1 : 1 ≤ b) (hbM : b ≤ M) (hn : 1 ≤ n) (hres : Nat.ModEq M n b) :
    ∃ j : ℕ,n = b+M*j := by
  have hsub : Nat.ModEq M (n-1) (b-1) := by
    apply Nat.ModEq.add_left_cancel' 1
    simpa only [Nat.add_sub_of_le hn,Nat.add_sub_of_le hb1] using hres
  have hbsmall : b-1 < M := by omega
  have hrem : (n-1) % M = b-1 := by
    change (n-1) % M = (b-1) % M at hsub
    simpa only [Nat.mod_eq_of_lt hbsmall] using hsub
  refine ⟨(n-1)/M,?_⟩
  have heq := Nat.mod_add_div (n-1) M
  rw [hrem] at heq
  omega

noncomputable def positiveHits (Y M b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 Y).filter (fun n => Nat.ModEq M n b)

theorem positiveHits_eq_image (Y M b : ℕ) (hM : 0 < M) (hb1 : 1 ≤ b) (hbM : b ≤ M) :
    positiveHits Y M b = (Finset.range (hitLength Y M b)).image (fun j => b+M*j) := by
  classical
  ext n
  simp only [positiveHits,Finset.mem_filter,Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨⟨hn1,hnY⟩,hres⟩
    obtain ⟨j,rfl⟩ := exists_positive_coordinate M b n hM hb1 hbM hn1 hres
    exact ⟨j,(lt_hitLength_iff Y M b j hM hbM).mpr hnY,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨⟨by omega,(lt_hitLength_iff Y M b j hM hbM).mp hj⟩,?_⟩
    change (b+M*j) % M = b % M
    simp

theorem positiveHits_card (Y M b : ℕ) (hM : 0 < M) (hb1 : 1 ≤ b) (hbM : b ≤ M) :
    (positiveHits Y M b).card = hitLength Y M b := by
  rw [positiveHits_eq_image Y M b hM hb1 hbM,Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel hij)

theorem hitLength_error (Y M b : ℕ) (hM : 0 < M) (hb1 : 1 ≤ b) (hbM : b ≤ M) :
    |(hitLength Y M b : ℝ)-(Y : ℝ)/M| ≤ 1 := by
  have hsub : b ≤ Y+M := by omega
  have hdivision := Nat.mod_add_div (Y+M-b) M
  have hmod := Nat.mod_lt (Y+M-b) hM
  have heq : (((Y+M-b) % M : ℕ) : ℝ)+(M : ℝ)*hitLength Y M b = (Y : ℝ)+M-b := by
    simpa only [hitLength,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hsub] using
      congrArg (fun n : ℕ => (n : ℝ)) hdivision
  have hmR : (0 : ℝ) < M := by exact_mod_cast hM
  have hrR : (((Y+M-b) % M : ℕ) : ℝ) < M := by exact_mod_cast hmod
  have hbR : (b : ℝ) ≤ M := by exact_mod_cast hbM
  have hbR1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hremR : (0 : ℝ) ≤ ((Y+M-b) % M : ℕ) := Nat.cast_nonneg _
  have hlo : (Y : ℝ)/M ≤ (hitLength Y M b : ℝ)+1 := by
    apply (div_le_iff₀ hmR).mpr
    nlinarith
  have hhi : (hitLength Y M b : ℝ)-1 ≤ (Y : ℝ)/M := by
    apply (le_div_iff₀ hmR).mpr
    nlinarith
  rw [abs_le]
  constructor <;> linarith

end ErdosInverseHits

end

end J970

end OAI
end U1_7

section U1_8
namespace OAI

namespace J970

section

open Set
namespace ErdosMarkedStrips

noncomputable def gapLeft (E : Finset ℝ) (i : Fin (E.card-1)) : ℝ :=
  E.orderEmbOfFin rfl ⟨i.val,by have h := i.isLt; omega⟩

noncomputable def gapRight (E : Finset ℝ) (i : Fin (E.card-1)) : ℝ :=
  E.orderEmbOfFin rfl ⟨i.val+1,by have h := i.isLt; omega⟩

theorem gapLeft_mem (E : Finset ℝ) (i : Fin (E.card-1)) : gapLeft E i ∈ E :=
  E.orderEmbOfFin_mem rfl _

theorem gapRight_mem (E : Finset ℝ) (i : Fin (E.card-1)) : gapRight E i ∈ E :=
  E.orderEmbOfFin_mem rfl _

theorem gap_lt (E : Finset ℝ) (i : Fin (E.card-1)) : gapLeft E i < gapRight E i := by
  apply (E.orderEmbOfFin rfl).strictMono
  change i.val < i.val+1
  omega

theorem no_mark_in_gap (E : Finset ℝ) (i : Fin (E.card-1)) {x : ℝ}
    (hx : x ∈ Ioo (gapLeft E i) (gapRight E i)) : x ∉ E := by
  intro hE
  obtain ⟨j,hj⟩ := (E.range_orderEmbOfFin rfl).symm.subset hE
  have hl : gapLeft E i < E.orderEmbOfFin rfl j := by simpa only [hj] using hx.1
  have hh : E.orderEmbOfFin rfl j < gapRight E i := by simpa only [hj] using hx.2
  have hlo := (E.orderEmbOfFin rfl).lt_iff_lt.mp hl
  have hhi := (E.orderEmbOfFin rfl).lt_iff_lt.mp hh
  change i.val < j.val at hlo
  change j.val < i.val+1 at hhi
  omega

theorem exists_gap_of_not_mem (E : Finset ℝ) {S x : ℝ} (h0 : 0 ∈ E) (hS : S ∈ E)
    (hx : x ∈ Icc 0 S) (hxE : x ∉ E) :
    ∃ i : Fin (E.card-1), x ∈ Ioo (gapLeft E i) (gapRight E i) := by
  classical
  let e := E.orderEmbOfFin rfl
  obtain ⟨j0,hj0⟩ := (E.range_orderEmbOfFin rfl).symm.subset h0
  obtain ⟨jS,hjS⟩ := (E.range_orderEmbOfFin rfl).symm.subset hS
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 (fun he => hxE (he ▸ h0))
  let A := Finset.univ.filter (fun j : Fin E.card => e j < x)
  have hA : A.Nonempty := ⟨j0,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by simpa only [e,hj0] using hx0⟩⟩
  let j := A.max' hA
  have hjA : j ∈ A := A.max'_mem hA
  have hjx : e j < x := (Finset.mem_filter.mp hjA).2
  have hjSlt : j < jS := e.lt_iff_lt.mp (hjx.trans_le (by simpa only [e,hjS] using hx.2))
  have hnext : j.val+1 < E.card := by have hj := jS.isLt; change j.val < jS.val at hjSlt; omega
  let k : Fin E.card := ⟨j.val+1,hnext⟩
  have hnot : ¬e k < x := by
    intro hkx
    have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkx⟩
    have hle : k ≤ j := A.le_max' k hkA
    change j.val+1 ≤ j.val at hle
    omega
  have hxne : x ≠ e k := by
    intro he
    apply hxE
    rw [he]
    exact E.orderEmbOfFin_mem rfl k
  let i : Fin (E.card-1) := ⟨j.val,by omega⟩
  refine ⟨i,?_,?_⟩
  · exact hjx
  · exact lt_of_le_of_ne (le_of_not_gt hnot) hxne

theorem number_of_gaps_le (E : Finset ℝ) : Fintype.card (Fin (E.card-1)) ≤ E.card := by simp

end ErdosMarkedStrips

end

end J970

end OAI
end U1_8

section U1_9
namespace OAI

namespace J970

section

open scoped BigOperators
namespace ErdosHyperbolaFourier

noncomputable def characterProgression (N : ℕ) [NeZero N]
    (start step : ZMod N) (J : ℕ) : ℂ :=
  ∑ j ∈ Finset.range J, ZMod.stdAddChar (start + (j : ZMod N)*step)

theorem characterProgression_factor (N : ℕ) [NeZero N]
    (start step : ZMod N) (J : ℕ) :
    characterProgression N start step J =
      ZMod.stdAddChar start * ∑ j ∈ Finset.range J, (ZMod.stdAddChar step)^j := by
  unfold characterProgression
  simp only [AddChar.map_add_eq_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
    Finset.mul_sum]

theorem characterProgression_zero_length (N : ℕ) [NeZero N] (start step : ZMod N) :
    characterProgression N start step 0 = 0 := by simp [characterProgression]

theorem characterProgression_zero_step (N : ℕ) [NeZero N] (start : ZMod N) (J : ℕ) :
    characterProgression N start 0 J = (J : ℂ) * ZMod.stdAddChar start := by
  simp [characterProgression]

theorem norm_characterProgression_zero_step (N : ℕ) [NeZero N]
    (start : ZMod N) (J : ℕ) : ‖characterProgression N start 0 J‖ = J := by
  rw [characterProgression_zero_step, norm_mul]
  simp [AddChar.norm_apply]

theorem norm_geom_mul_sub_le_two (z : ℂ) (hz : ‖z‖ = 1) (J : ℕ) :
    ‖∑ j ∈ Finset.range J, z^j‖ * ‖1-z‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul_neg]
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖z^J‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

theorem norm_characterProgression_mul_chord (N : ℕ) [NeZero N]
    (start step : ZMod N) (J : ℕ) :
    ‖characterProgression N start step J‖ * ‖1-ZMod.stdAddChar step‖ ≤ 2 := by
  rw [characterProgression_factor, norm_mul, AddChar.norm_apply, one_mul]
  exact norm_geom_mul_sub_le_two _ (AddChar.norm_apply _ _) J

end ErdosHyperbolaFourier

end

section

namespace ErdosHyperbolaFourier

def cyclicDistance (N : ℕ) (step : ZMod N) : ℕ := min step.val (N-step.val)

theorem cyclicDistance_pos (N : ℕ) [NeZero N] (step : ZMod N) (hs : step ≠ 0) :
    0 < cyclicDistance N step := by
  have hv : 0 < step.val := Nat.pos_of_ne_zero (fun hv => hs ((ZMod.val_eq_zero step).mp hv))
  exact lt_min hv (Nat.sub_pos_of_lt step.val_lt)

private theorem sine_half_lower (x : ℝ) (hx : 0 ≤ x) (hxhalf : x ≤ 1/2) :
    2*x ≤ Real.sin (Real.pi*x) := by
  have ht : Real.pi*x ≤ Real.pi/2 := by nlinarith [Real.pi_pos]
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx) ht
  calc
    _ = (2/Real.pi)*(Real.pi*x) := by field_simp
    _ ≤ _ := h

theorem sine_distance_lower (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    2*min x (1-x) ≤ Real.sin (Real.pi*x) := by
  by_cases hh : x ≤ 1/2
  · rw [min_eq_left (by linarith)]
    exact sine_half_lower x hx hh
  · rw [min_eq_right (by linarith)]
    have h := sine_half_lower (1-x) (by linarith) (by linarith)
    have he : Real.pi*(1-x) = Real.pi-Real.pi*x := by ring
    simpa only [he, Real.sin_pi_sub] using h

theorem exponential_chord_lower (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    4*min x (1-x) ≤ ‖Complex.exp (Complex.I * ((2*Real.pi*x : ℝ) : ℂ))-1‖ := by
  have hs := sine_distance_lower x hx hx1
  have hs0 : 0 ≤ Real.sin (Real.pi*x) :=
    (mul_nonneg (by norm_num) (le_min hx (sub_nonneg.mpr hx1))).trans hs
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2*Real.pi*x)/2 = Real.pi*x by ring, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) hs0)]
  nlinarith

theorem standard_character_chord_lower (N : ℕ) [NeZero N] (step : ZMod N) :
    4*(cyclicDistance N step : ℝ)/(N : ℝ) ≤ ‖1-ZMod.stdAddChar step‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hv : (step.val : ℝ) ≤ N := by exact_mod_cast step.val_lt.le
  have he : ZMod.stdAddChar step =
      Complex.exp (Complex.I * ((2*Real.pi*((step.val : ℝ)/N) : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have h := exponential_chord_lower ((step.val : ℝ)/N) (by positivity)
    ((div_le_one hN).mpr hv)
  have hsub : ((N-step.val : ℕ) : ℝ) = (N : ℝ)-step.val := by
    exact Nat.cast_sub step.val_lt.le
  have hmin : min ((step.val : ℝ)/N) (1-(step.val : ℝ)/N) =
      (cyclicDistance N step : ℝ)/(N : ℝ) := by
    rw [show 1-(step.val : ℝ)/N = ((N : ℝ)-step.val)/N by field_simp,
      min_div_div_right hN.le]
    simp only [cyclicDistance, Nat.cast_min, hsub]
  rw [hmin] at h
  rw [he, norm_sub_rev]
  convert h using 1; ring

end ErdosHyperbolaFourier

end

end J970

end OAI
end U1_9

section U1_10
namespace OAI

namespace J970

namespace NumberTheoryLean.Targets

open Filter
open scoped Topology

def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

def JacobsthalQuadratic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    ∃ m : ℕ, IsJacobsthalBound k m ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2

end NumberTheoryLean.Targets

end J970

end OAI
end U1_10

section U1_11
namespace OAI

namespace J970

section

namespace ErdosRandomVariance
open scoped Classical

noncomputable def congruenceIndicator (d i j : ℕ) : ℝ := if Nat.ModEq d i j then 1 else 0

theorem congruenceIndicator_symm (d i j : ℕ) :
    congruenceIndicator d i j = congruenceIndicator d j i := by
  have he : Nat.ModEq d i j ↔ Nat.ModEq d j i := ⟨fun h => h.symm, fun h => h.symm⟩
  simp only [congruenceIndicator, he]

theorem residue_indicator_sum (J d a : ℕ) :
    (∑ i ∈ Finset.range J, congruenceIndicator d i a) =
      (((Finset.range J).filter (fun i => Nat.ModEq d i a)).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    congruenceIndicator]

theorem residue_indicator_bound (J d a : ℕ) (hd : 0 < d) :
    (∑ i ∈ Finset.range J, congruenceIndicator d i a) ≤ (J : ℝ)/d+1 := by
  rw [residue_indicator_sum]
  have hc : ((Finset.range J).filter (fun i => Nat.ModEq d i a)).card ≤ J/d+1 := by
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card J hd a]
    split_ifs <;> omega
  have hcr : (((Finset.range J).filter (fun i => Nat.ModEq d i a)).card : ℝ) ≤
      (J/d : ℕ)+1 := by exact_mod_cast hc
  have hdiv : ((J/d : ℕ) : ℝ) ≤ (J : ℝ)/d := by
    apply (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)).mpr
    exact_mod_cast Nat.div_mul_le_self J d
  linarith

theorem interval_pair_congruence_bound (J d : ℕ) (hd : 0 < d) :
    (∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, congruenceIndicator d i j) ≤
      (J : ℝ)^2/d+J := by
  calc
    _ = ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, congruenceIndicator d j i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congruenceIndicator_symm d i j
    _ ≤ ∑ _i ∈ Finset.range J, ((J : ℝ)/d+1) :=
      Finset.sum_le_sum (fun i _ => residue_indicator_bound J d i hd)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end ErdosRandomVariance

end

end J970

end OAI
end U1_11

section U1_12
namespace OAI

namespace J970

section

namespace ErdosCriticalGeometry

variable (R : Type*) [CommSemiring R]

abbrev MV := MvPolynomial (Fin 2) R
abbrev Nested := Polynomial (Polynomial R)

noncomputable def nestedX : MV R ≃ₐ[R] Nested R :=
  (MvPolynomial.finSuccEquiv R 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)))

noncomputable def nestedY : MV R ≃ₐ[R] Nested R :=
  (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans (nestedX R)

@[simp] theorem nestedX_C (c : R) : nestedX R (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  simpa using (nestedX R).commutes c

@[simp] theorem nestedX_X_zero : nestedX R (MvPolynomial.X 0) = Polynomial.X := by
  simp [nestedX, Polynomial.coe_mapAlgEquiv, MvPolynomial.finSuccEquiv_X_zero]

@[simp] theorem nestedX_X_one : nestedX R (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv R 1 (MvPolynomial.X (Fin.succ (0 : Fin 1)))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

@[simp] theorem nestedY_C (c : R) : nestedY R (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  simp [nestedY]

@[simp] theorem nestedY_X_zero : nestedY R (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [nestedY]

@[simp] theorem nestedY_X_one : nestedY R (MvPolynomial.X 1) = Polynomial.X := by
  simp [nestedY]

noncomputable def nestedEvalHom (x y : R) : Nested R →+* R :=
  (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))

@[simp] theorem nestedEvalHom_C (p : Polynomial R) (x y : R) :
    nestedEvalHom R x y (Polynomial.C p) = p.eval x := by simp [nestedEvalHom]

@[simp] theorem nestedEvalHom_X (x y : R) :
    nestedEvalHom R x y Polynomial.X = y := by simp [nestedEvalHom]

theorem eval_nestedY (Q : MV R) (x y : R) :
    nestedEvalHom R x y (nestedY R Q) = MvPolynomial.eval ![x,y] Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [nestedEvalHom]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP =>
      fin_cases i
      · simp [map_mul, hP]
      · simp [map_mul, hP]

theorem eval_nestedX (Q : MV R) (x y : R) :
    nestedEvalHom R y x (nestedX R Q) = MvPolynomial.eval ![x,y] Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [nestedEvalHom]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP =>
      fin_cases i
      · simp [map_mul, hP]
      · simp [map_mul, hP]

end ErdosCriticalGeometry

end

end J970

end OAI
end U1_12

section U1_13
namespace OAI

namespace J970

section

open scoped BigOperators
namespace ErdosInversePrimeBin

noncomputable def primeBin (R xi : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊

theorem mem_primeBin {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) (p : ℕ) :
    p ∈ primeBin R xi ↔ p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ (1+xi)*R := by
  have hb : 0 ≤ (1+xi)*R := by positivity
  constructor
  · intro hp
    obtain ⟨hpB,hpR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hup,hprime⟩ := Nat.mem_primesLE.mp hpB
    refine ⟨hprime,?_,(Nat.le_floor_iff hb).mp hup⟩
    by_contra! hlow
    exact hpR (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hR).mpr hlow,hprime⟩)
  · rintro ⟨hprime,hlo,hhi⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hb).mpr hhi,hprime⟩,?_⟩
    intro hpR
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff hR).mp (Nat.mem_primesLE.mp hpR).1)

theorem primeBin_log_sum {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) :
    (∑ p ∈ primeBin R xi,Real.log p) = Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R := by
  have hsub : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊(1+xi)*R⌋₊ := by
    intro p hp
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by nlinarith)),hprime⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  simpa only [primeBin] using (Finset.sum_sdiff_eq_sub (f := fun p : ℕ => Real.log p) hsub)

theorem primeBin_log_sum_upper {R xi : ℝ} (hR : 2 ≤ R) (hxi : 0 ≤ xi) (hxi1 : xi ≤ 1) :
    (∑ p ∈ primeBin R xi,Real.log p) ≤ (primeBin R xi).card*(2*Real.log R) := by
  have hR0 : 0 < R := by linarith
  have hupper : (1+xi)*R ≤ R^2 := by nlinarith
  have hb0 : 0 < (1+xi)*R := by positivity
  have hlog : Real.log ((1+xi)*R) ≤ 2*Real.log R := by
    have h := Real.log_le_log hb0 hupper
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ ∑ _p ∈ primeBin R xi,2*Real.log R := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime,_,hhi⟩ := (mem_primeBin hR0.le hxi p).mp hp
      exact (Real.log_le_log (by exact_mod_cast hprime.pos) hhi).trans hlog
    _ = _ := by simp

end ErdosInversePrimeBin

end

end J970

end OAI
end U1_13

section U1_14
namespace OAI

namespace J970

section

namespace ErdosDivisorBounds

theorem local_power_bound {eps : ℝ} (heps : 0 < eps) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p : ℕ, 2 ≤ p → ∀ k : ℕ,
      (k : ℝ) + 1 ≤ B * ((p : ℝ)^eps)^k := by
  let a : ℝ := (2 : ℝ)^eps - 1
  have ha : 0 < a := sub_pos.mpr (Real.one_lt_rpow (by norm_num) heps)
  let B : ℝ := 1 + a⁻¹
  have hB : 1 ≤ B := by
    dsimp [B]
    exact le_add_of_nonneg_right (inv_nonneg.mpr ha.le)
  have hBa : B*a = a+1 := by dsimp [B]; field_simp
  refine ⟨B,hB,?_⟩
  intro p hp k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlin : (k : ℝ)+1 ≤ B*(1+(k : ℝ)*a) := by
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ B*a by rw [hBa]; linarith) hk
    nlinarith
  have hbern := one_add_mul_le_pow (a:=a) (by linarith : -2 ≤ a) k
  have heq : 1+a = (2 : ℝ)^eps := by dsimp [a]; ring
  have hpp : (2 : ℝ)^eps ≤ (p : ℝ)^eps :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) heps.le
  calc
    _ ≤ B*(1+(k : ℝ)*a) := hlin
    _ ≤ B*(1+a)^k := mul_le_mul_of_nonneg_left hbern (by linarith)
    _ = B*((2 : ℝ)^eps)^k := by rw [heq]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hpp k) (by linarith)

theorem large_prime_power_bound {eps : ℝ} (heps : 0 < eps) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ k : ℕ,
      (k : ℝ)+1 ≤ ((p : ℝ)^eps)^k := by
  obtain ⟨P,hP⟩ := exists_nat_ge ((2 : ℝ)^(1/eps))
  refine ⟨P,?_⟩
  intro p hp k
  have hpp : (2 : ℝ)^(1/eps) ≤ (p : ℝ) := hP.trans (by exact_mod_cast hp)
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ)^(1/eps)) hpp heps.le
  have he : ((2 : ℝ)^(1/eps))^eps = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    norm_num
  rw [he] at hr
  have hb := one_add_mul_le_pow (a:=(1 : ℝ)) (by norm_num) k
  have hlin : (k : ℝ)+1 ≤ (2 : ℝ)^k := by simpa only [mul_one, one_add_one_eq_two, add_comm] using hb
  exact hlin.trans (pow_le_pow_left₀ (by norm_num) hr k)

end ErdosDivisorBounds

end

end J970

end OAI
end U1_14

section U1_15
namespace OAI

namespace J970

section

open scoped BigOperators

namespace ErdosHyperbola

noncomputable def harmonicWeight (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, 1/(n : ℝ)

theorem harmonicWeight_nonneg (N : ℕ) : 0 ≤ harmonicWeight N := by
  unfold harmonicWeight
  positivity

theorem multiple_reciprocal_sum_le (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), 1/(n : ℝ)) ≤
      (1/(d : ℝ))*harmonicWeight N := by
  let S := (Finset.Icc 1 N).filter (d ∣ ·)
  let f : ℕ → ℕ := fun n => n/d
  have hi : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    calc
      a = d*(a/d) := (Nat.mul_div_cancel' ha').symm
      _ = d*(b/d) := by rw [show a/d = b/d from he]
      _ = b := Nat.mul_div_cancel' hb'
  have hsub : S.image f ⊆ Finset.Icc 1 N := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hnI,hnD⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1,hnN⟩ := Finset.mem_Icc.mp hnI
    have he := Nat.mul_div_cancel' hnD
    have hjp : 0 < (n/d : ℕ) := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,mul_zero] at he
      omega
    exact Finset.mem_Icc.mpr ⟨hjp,(Nat.div_le_self n d).trans hnN⟩
  have heq : (∑ n ∈ S, 1/(n : ℝ)) =
      (1/(d : ℝ)) * ∑ j ∈ S.image f, 1/(j : ℝ) := by
    rw [Finset.mul_sum,Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro n hn
      have hnD := (Finset.mem_filter.mp hn).2
      dsimp only [f]
      rw [one_div_mul_one_div,← Nat.cast_mul,Nat.mul_div_cancel' hnD]
    · exact fun a ha b hb he => hi ha hb he
  change (∑ n ∈ S, 1/(n : ℝ)) ≤ _
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem sqrt_multiple_sum_le (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), Real.sqrt d/(n : ℝ)) ≤ harmonicWeight N := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have hs : Real.sqrt (d : ℝ)/(d : ℝ) ≤ 1 := (div_le_one hdp).mpr hsqrt
  calc
    _ = Real.sqrt d * (∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·),1/(n : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ ≤ Real.sqrt d * ((1/(d : ℝ))*harmonicWeight N) :=
      mul_le_mul_of_nonneg_left (multiple_reciprocal_sum_le N d hd) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (d : ℝ)/(d : ℝ))*harmonicWeight N := by ring
    _ ≤ 1*harmonicWeight N := mul_le_mul_of_nonneg_right hs (harmonicWeight_nonneg N)
    _ = _ := one_mul _

theorem gcd_harmonic_sum_le (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd n N)/(n : ℝ)) ≤
      (N.divisors.card : ℝ)*harmonicWeight N := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ N.divisors,
        if d ∣ n then Real.sqrt d/(n : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      have hg : Nat.gcd n N ∈ N.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,Nat.ne_of_gt hN⟩
      have h := Finset.single_le_sum (s := N.divisors)
        (f := fun d => if d ∣ n then Real.sqrt d/(n : ℝ) else 0)
        (fun _ _ => by positivity) hg
      simpa only [ite_eq_left (Nat.gcd_dvd_left n N)] using h
    _ = ∑ d ∈ N.divisors,
        ∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·),Real.sqrt d/(n : ℝ) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _d ∈ N.divisors,harmonicWeight N := by
      apply Finset.sum_le_sum
      intro d hd
      exact sqrt_multiple_sum_le N d (Nat.pos_of_mem_divisors hd)
    _ = _ := by simp

end ErdosHyperbola

end

end J970

end OAI
end U1_15

section U1_16
namespace OAI

namespace J970

section

namespace ErdosCoprimeResidueInterval
open scoped ArithmeticFunction.Moebius
open scoped Classical

theorem moebius_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using h

theorem coprime_indicator (H : ℕ) (hH : 0 < H) (m : ℤ) :
    (∑ d ∈ H.divisors, if (d : ℤ) ∣ m then (μ d : ℝ) else 0) =
      if H.Coprime m.natAbs then 1 else 0 := by
  have hg : 0 < H.gcd m.natAbs := Nat.gcd_pos_of_pos_left m.natAbs hH
  have hf : H.divisors.filter (fun d : ℕ => (d : ℤ) ∣ m) = (H.gcd m.natAbs).divisors := by
    ext d
    simp only [Finset.mem_filter,Nat.mem_divisors,Int.natCast_dvd,Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdH,_⟩,hdm⟩
      exact ⟨⟨hdH,hdm⟩,hg.ne'⟩
    · rintro ⟨⟨hdH,hdm⟩,_⟩
      exact ⟨⟨hdH,hH.ne'⟩,hdm⟩
  rw [← Finset.sum_filter,hf,moebius_divisor_sum]

theorem moebius_abs_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

theorem moebius_density (H : ℕ) (hH : 0 < H) :
    (∑ d ∈ H.divisors, (μ d : ℝ)/(d : ℝ)) = (H.totient : ℝ)/(H : ℝ) := by
  have ht : ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, (d.totient : ℝ)) = (n : ℝ) := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  have hi := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp ht H hH
  rw [Nat.sum_divisorsAntidiagonal (fun d k => (μ d : ℝ)*(k : ℝ))] at hi
  apply (eq_div_iff (show (H : ℝ) ≠ 0 by exact_mod_cast hH.ne')).mpr
  rw [Finset.sum_mul]
  calc
    _ = ∑ d ∈ H.divisors, (μ d : ℝ)*((H/d : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd)
        (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
      ring
    _ = _ := hi

theorem coprime_count_expansion (H : ℕ) (hH : 0 < H) (C : Finset ℤ) (F : ℤ → Prop) :
    ((C.filter (fun m => H.Coprime m.natAbs ∧ F m)).card : ℝ) =
      ∑ d ∈ H.divisors, (μ d : ℝ)*((C.filter (fun m => (d : ℤ) ∣ m ∧ F m)).card : ℝ) := by
  classical
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hF : F m
  · simpa only [hF,and_true,mul_ite,mul_one,mul_zero] using (coprime_indicator H hH m).symm
  · simp [hF]

end ErdosCoprimeResidueInterval

end

end J970

end OAI
end U1_16

section U1_17
namespace OAI

open scoped BigOperators

namespace TwoPointCorrelations

noncomputable def liouville (n : ℕ) : ℂ := ArithmeticFunction.liouville n

def correlationSum (f g : ℕ → ℂ) (h₁ h₂ N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, f (n + h₁) * g (n + h₂)

def affineSum (f g : ℕ → ℂ) (a₁ a₂ b₁ b₂ N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, f (a₁ * n + b₁) * g (a₂ * n + b₂)

def progressionSum (f g : ℕ → ℂ) (h l b N : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % l = b % l), f n * g (n + h)

def Multiplicative (f : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n

def OneBounded (f : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1

@[simp] theorem liouville_mul (m n : ℕ) :
    liouville (m * n) = liouville m * liouville n := by
  simp [liouville, ArithmeticFunction.liouville_apply_mul]

@[simp] theorem liouville_sq {n : ℕ} (hn : n ≠ 0) : liouville n ^ 2 = 1 := by
  have h : (ArithmeticFunction.liouville n) ^ 2 = (1 : ℤ) := by
    rw [ArithmeticFunction.liouville_apply hn, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  unfold liouville
  exact_mod_cast h

theorem liouville_affine_dilation (a₁ a₂ b₁ b₂ n : ℕ)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂) =
      liouville (a₁ * a₂) * liouville (a₂ * (a₁ * n + b₁)) *
        liouville (a₁ * (a₂ * n + b₂)) := by
  have hs := liouville_sq (Nat.mul_ne_zero ha₁ ha₂)
  calc
    _ = liouville (a₁ * a₂) ^ 2 *
        (liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂)) := by rw [hs, one_mul]
    _ = _ := by simp only [liouville_mul]; ring

theorem liouville_affine_ordered (a₁ a₂ b₁ b₂ n : ℕ)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (horder : a₂ * b₁ ≤ a₁ * b₂) :
    liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂) =
      liouville (a₁ * a₂) * liouville (a₁ * a₂ * n + a₂ * b₁) *
        liouville (a₁ * a₂ * n + a₂ * b₁ + (a₁ * b₂ - a₂ * b₁)) := by
  rw [liouville_affine_dilation a₁ a₂ b₁ b₂ n ha₁ ha₂]
  congr 2
  · congr 1; ring
  · calc
      a₁ * (a₂ * n + b₂) = a₁ * a₂ * n + a₁ * b₂ := by ring
      _ = a₁ * a₂ * n + a₂ * b₁ + (a₁ * b₂ - a₂ * b₁) := by omega

theorem liouville_multiplicative : Multiplicative liouville := by
  intro m n _ _ _
  exact liouville_mul m n

theorem liouville_oneBounded : OneBounded liouville := by
  intro n hn
  have hs : ‖liouville n‖ ^ 2 = 1 := by
    rw [← norm_pow, liouville_sq hn.ne', norm_one]
  nlinarith [norm_nonneg (liouville n)]

end TwoPointCorrelations

end OAI
end U1_17

section U1_18
namespace OAI

namespace TwoPointCorrelations

open Finset

structure FiniteLaw (α : Type*) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace FiniteLaw

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

noncomputable def average (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

noncomputable def probability (μ : FiniteLaw α) (E : α → Prop) : ℝ := by
  classical
  exact μ.average (fun x => if E x then 1 else 0)

lemma average_nonneg (μ : FiniteLaw α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ μ.average f := sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (hf x))

lemma average_mono (μ : FiniteLaw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.average f ≤ μ.average g := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))

@[simp] lemma average_const (μ : FiniteLaw α) (c : ℝ) : μ.average (fun _ => c) = c := by
  simp [average, ← sum_mul, μ.total]

lemma average_sum (μ : FiniteLaw α) (f : ι → α → ℝ) :
    μ.average (fun x => ∑ i, f i x) = ∑ i, μ.average (f i) := by
  simp only [average, mul_sum]
  rw [sum_comm]

lemma average_mul_const (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.average (fun x => f x * c) = μ.average f * c := by
  simp only [average, mul_assoc, sum_mul]

lemma average_comm (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α → β → ℝ) :
    μ.average (fun x => ν.average (f x)) = ν.average (fun y => μ.average (fun x => f x y)) := by
  simp only [average, mul_sum]
  rw [sum_comm]
  congr 1
  funext y
  apply sum_congr rfl
  intro x _
  ring

lemma square_average_le (μ : FiniteLaw α) (f : α → ℝ) :
    (μ.average f) ^ 2 ≤ μ.average (fun x => f x ^ 2) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := μ.weight) (g := fun x => μ.weight x * f x ^ 2)
    (r := fun x => μ.weight x * f x)
    (fun x _ => μ.nonneg x)
    (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  simpa only [average, μ.total, one_mul] using h

lemma square_average_eq (μ : FiniteLaw α) (f : α → ℝ) :
    (μ.average f) ^ 2 = μ.average (fun x => μ.average (fun y => f x * f y)) := by
  simp only [average, pow_two, mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem two_sample_bound (μ : FiniteLaw α) (ν : FiniteLaw β)
    (E : α → β → Prop) (D : α → β → β → Prop)
    (hD : ∀ c y z, E c y → E c z → D c y z) :
    (μ.average (fun c => ν.probability (E c))) ^ 2 ≤
      μ.average (fun c => ν.average (fun y => ν.probability (D c y))) := by
  classical
  apply (μ.square_average_le _).trans
  apply μ.average_mono
  intro c
  rw [probability, ν.square_average_eq]
  apply ν.average_mono
  intro y
  apply ν.average_mono
  intro z
  by_cases hy : E c y <;> by_cases hz : E c z
  · simp [hy, hz, hD c y z hy hz]
  · simp [hy, hz]; split_ifs <;> norm_num
  · simp [hy, hz]; split_ifs <;> norm_num
  · simp [hy, hz]; split_ifs <;> norm_num

noncomputable def product (μ : FiniteLaw α) (ν : FiniteLaw β) : FiniteLaw (α × β) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, μ.total, ν.total]

lemma average_product (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α × β → ℝ) :
    (μ.product ν).average f = μ.average (fun x => ν.average (fun y => f (x, y))) := by
  simp only [average, product, Fintype.sum_prod_type, mul_sum, mul_assoc]

noncomputable def independent [DecidableEq ι] (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]

lemma independent_average_product [DecidableEq ι] (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).average (f i) := by
  simp only [average, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm

lemma probability_nonneg (μ : FiniteLaw α) (E : α → Prop) : 0 ≤ μ.probability E := by
  classical
  apply μ.average_nonneg
  intro x
  split_ifs <;> norm_num

lemma probability_le_one (μ : FiniteLaw α) (E : α → Prop) : μ.probability E ≤ 1 := by
  classical
  apply (μ.average_mono (g := fun _ => 1) ?_).trans_eq (μ.average_const 1)
  intro x
  split_ifs <;> norm_num

lemma probability_le_atom_bound (μ : FiniteLaw α) (E : α → Prop) (a : ℝ)
    (ha : 0 ≤ a) (hatom : ∀ x, μ.weight x ≤ a)
    (hunique : ∀ x y, E x → E y → x = y) : μ.probability E ≤ a := by
  classical
  by_cases he : ∃ x, E x
  · obtain ⟨x, hx⟩ := he
    have hE (y : α) : E y ↔ y = x := ⟨fun hy => hunique y x hy hx, fun hy => hy ▸ hx⟩
    simpa [probability, average, hE] using hatom x
  · have hE (x : α) : ¬ E x := fun hx => he ⟨x, hx⟩
    simpa [probability, average, hE] using ha

end FiniteLaw

end TwoPointCorrelations

end OAI
end U1_18

section U1_19
namespace OAI

namespace TwoPointCorrelations

open Finset

def residueCount {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (r : ZMod D) : ℕ :=
  ∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0

lemma residueCount_add {D : ℕ} [NeZero D] (A : ZMod D) (M N : ℕ) (r : ZMod D) :
    residueCount A (M + N) r = residueCount A M r + residueCount (A + (M : ZMod D)) N r := by
  unfold residueCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]

lemma residueCount_period {D : ℕ} [NeZero D] (A r : ZMod D) :
    residueCount A D r = 1 := by
  unfold residueCount
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin D ≃ ZMod D :=
    { toFun := fun i => (i.val : ZMod D)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  change (∑ i : Fin D, (fun z : ZMod D => if A + z = r then (1 : ℕ) else 0) (e i)) = 1
  rw [e.sum_comp (fun z : ZMod D => if A + z = r then (1 : ℕ) else 0)]
  have htest (j : ZMod D) : A + j = r ↔ j = r - A := by
    constructor
    · intro h
      apply eq_sub_iff_add_eq.mpr
      simpa [add_comm] using h
    · intro h
      rw [h]
      ring
  simp_rw [htest]
  simp

lemma residueCount_multiple {D : ℕ} [NeZero D] (A r : ZMod D) (k : ℕ) :
    residueCount A (D * k) r = k := by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
      rw [Nat.mul_succ, residueCount_add, ih, residueCount_period]

lemma residueCount_short {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ)
    (hN : N ≤ D) : residueCount A N r = if (r - A).val < N then 1 else 0 := by
  unfold residueCount
  have htest (j : ℕ) (hj : j ∈ Finset.range N) :
      A + (j : ZMod D) = r ↔ j = (r - A).val := by
    have hjD : j < D := (Finset.mem_range.mp hj).trans_le hN
    constructor
    · intro h
      have heq : (j : ZMod D) = r - A := by
        apply eq_sub_iff_add_eq.mpr
        simpa [add_comm] using h
      have hv := congrArg ZMod.val heq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hjD] using hv
    · intro h
      rw [h, ZMod.natCast_zmod_val]
      ring
  calc
    (∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0) =
        ∑ j ∈ Finset.range N, if j = (r - A).val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [htest j hj]
    _ = if (r - A).val < N then 1 else 0 := by simp

theorem residueCount_exact {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    residueCount A N r = N / D + if (r - A).val < N % D then 1 else 0 := by
  have hsplit := residueCount_add A (D * (N / D)) (N % D) r
  have hN : D * (N / D) + N % D = N := Nat.div_add_mod N D
  rw [hN, residueCount_multiple] at hsplit
  simpa only [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    residueCount_short A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit

theorem residueCount_discrepancy {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    |(residueCount A N r : ℝ) - (N : ℝ) / D| ≤ 1 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hrem₀ : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) := by positivity
  have hrem₁ : ((N % D : ℕ) : ℝ) < D := by exact_mod_cast Nat.mod_lt N (NeZero.pos D)
  have hdiv₀ : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) / D := div_nonneg hrem₀ hD.le
  have hdiv₁ : ((N % D : ℕ) : ℝ) / D < 1 := (div_lt_one hD).mpr hrem₁
  have hquot : (N : ℝ) / D = (N / D : ℕ) + ((N % D : ℕ) : ℝ) / D := by
    have hN : (N : ℝ) = (D : ℝ) * (N / D : ℕ) + (N % D : ℕ) := by
      exact_mod_cast (Nat.div_add_mod N D).symm
    apply (div_eq_iff hD.ne').mpr
    field_simp
    nlinarith [hN]
  rw [residueCount_exact, Nat.cast_add, hquot]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith

noncomputable def residueProbability {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (r : ZMod D) : ℝ := (residueCount A N r : ℝ) / N

lemma residueCount_sum {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) :
    ∑ r : ZMod D, residueCount A N r = N := by
  unfold residueCount
  rw [Finset.sum_comm]
  simp

lemma residueProbability_sum {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (hN : 0 < N) :
    ∑ r : ZMod D, residueProbability A N r = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  simp only [residueProbability, ← Finset.sum_div, ← Nat.cast_sum, residueCount_sum]
  exact div_self hN'

lemma residueProbability_discrepancy {D : ℕ} [NeZero D] (A r : ZMod D)
    (N : ℕ) (hN : 0 < N) : |residueProbability A N r - 1 / (D : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have heq : residueProbability A N r - 1 / (D : ℝ) =
      ((residueCount A N r : ℝ) - (N : ℝ) / D) / N := by
    unfold residueProbability
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (residueCount_discrepancy A r N) hN'.le

noncomputable def residueTotalVariation {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) : ℝ :=
  (∑ r : ZMod D, |residueProbability A N r - 1 / (D : ℝ)|) / 2

theorem residueTotalVariation_le {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (hN : 0 < N) : residueTotalVariation A N ≤ (D : ℝ) / (2 * N) := by
  unfold residueTotalVariation
  have hsum : (∑ r : ZMod D, |residueProbability A N r - 1 / (D : ℝ)|) ≤
      (D : ℝ) / N := by
    calc
      (∑ r : ZMod D, |residueProbability A N r - 1 / (D : ℝ)|) ≤
          ∑ _r : ZMod D, 1 / (N : ℝ) :=
        Finset.sum_le_sum (fun r _ => residueProbability_discrepancy A r N hN)
      _ = (D : ℝ) / N := by simp [ZMod.card, nsmul_eq_mul, div_eq_mul_inv]
  have := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  convert this using 1
  ring

end TwoPointCorrelations

end OAI
end U1_19

section U1_20
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma sieve_euler_log_moment {ι : Type*} (S : Finset ι) (g ℓ : ι → ℝ)
    (hg : ∀ p ∈ S, 0 ≤ g p) :
    (∑ T ∈ S.powerset, (∏ p ∈ T, g p) * (∑ p ∈ T, ℓ p)) =
      (∏ p ∈ S, (1 + g p)) * (∑ p ∈ S, g p / (1 + g p) * ℓ p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hga : 0 ≤ g a := hg a (mem_insert_self _ _)
    have hgS : ∀ p ∈ S, 0 ≤ g p := fun p hp => hg p (mem_insert_of_mem hp)
    have hne : 1 + g a ≠ 0 := by positivity
    have hn (T : Finset ι) (hT : T ∈ S.powerset) : a ∉ T :=
      fun h => ha ((mem_powerset.mp hT) h)
    have hins :
        (∑ T ∈ S.powerset, (∏ p ∈ insert a T, g p) * (∑ p ∈ insert a T, ℓ p)) =
          g a * ℓ a * (∏ p ∈ S, (1 + g p)) +
            g a * ((∏ p ∈ S, (1 + g p)) * (∑ p ∈ S, g p / (1 + g p) * ℓ p)) := by
      calc
        _ = ∑ T ∈ S.powerset,
            (g a * ℓ a * (∏ p ∈ T, g p) + g a * ((∏ p ∈ T, g p) * (∑ p ∈ T, ℓ p))) := by
          apply sum_congr rfl
          intro T hT
          rw [prod_insert (hn T hT), sum_insert (hn T hT)]
          ring
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← prod_one_add, ih hgS]
    rw [sum_powerset_insert ha, hins, ih hgS, prod_insert ha, sum_insert ha]
    field_simp
    ring

lemma sieve_euler_truncation {ι : Type*} (S : Finset ι) (g ℓ : ι → ℝ)
    (hg : ∀ p ∈ S, 0 ≤ g p) (hℓ : ∀ p ∈ S, 0 ≤ ℓ p)
    {L : ℝ} (hL : 0 < L)
    (hmean : (∑ p ∈ S, g p / (1 + g p) * ℓ p) ≤ L / 2) :
    (∏ p ∈ S, (1 + g p)) / 2 ≤
      ∑ T ∈ S.powerset with (∑ p ∈ T, ℓ p) ≤ L, ∏ p ∈ T, g p := by
  classical
  let Z := ∏ p ∈ S, (1 + g p)
  have hZ : 0 ≤ Z := prod_nonneg (fun p hp => by linarith [hg p hp])
  have hweight (T : Finset ι) (hT : T ∈ S.powerset) : 0 ≤ ∏ p ∈ T, g p :=
    prod_nonneg (fun p hp => hg p (mem_powerset.mp hT hp))
  have hcost (T : Finset ι) (hT : T ∈ S.powerset) : 0 ≤ ∑ p ∈ T, ℓ p :=
    sum_nonneg (fun p hp => hℓ p (mem_powerset.mp hT hp))
  have htail :
      L * (∑ T ∈ S.powerset with ¬ (∑ p ∈ T, ℓ p) ≤ L, ∏ p ∈ T, g p) ≤
        ∑ T ∈ S.powerset, (∏ p ∈ T, g p) * (∑ p ∈ T, ℓ p) := by
    rw [sum_filter, mul_sum]
    apply sum_le_sum
    intro T hT
    split_ifs with h
    · simpa using mul_nonneg (hweight T hT) (hcost T hT)
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) (hweight T hT)
  rw [sieve_euler_log_moment S g ℓ hg] at htail
  have hm := mul_le_mul_of_nonneg_left hmean hZ
  have htotal := sum_filter_add_sum_filter_not S.powerset
    (fun T => (∑ p ∈ T, ℓ p) ≤ L) (fun T => ∏ p ∈ T, g p)
  rw [← prod_one_add] at htotal
  dsimp [Z] at hZ hm
  nlinarith

end TwoPointCorrelations

end OAI
end U1_20

section U1_21
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

def minorArcValueCount {α : Type*} (S : Finset α) (f : α → ℤ) (n : ℤ) : ℕ :=
  (S.filter (fun a => f a = n)).card

lemma minor_arc_value_support {α : Type*} {S : Finset α} {f : α → ℤ} {n : ℤ}
    (hn : minorArcValueCount S f n ≠ 0) : n ∈ S.image f := by
  obtain ⟨a, ha⟩ := card_ne_zero.mp hn
  obtain ⟨haS, han⟩ := mem_filter.mp ha
  exact mem_image.mpr ⟨a, haS, han⟩

lemma minor_arc_pair_fiber {α : Type*} (S : Finset α) (f : α → ℤ) (h : ℤ) :
    ((S ×ˢ S).filter (fun v => f v.1 - f v.2 = h)).card =
      ∑ n ∈ S.image f, minorArcValueCount S f n * minorArcValueCount S f (n - h) := by
  have hfirst : ((S ×ˢ S).filter (fun v => f v.1 - f v.2 = h)).card =
      ∑ a ∈ S, minorArcValueCount S f (f a - h) := by
    simp only [card_eq_sum_ones, sum_filter, sum_product, minorArcValueCount]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    have hi : f a - f b = h ↔ f b = f a - h := by omega
    by_cases hab : f a - f b = h
    · simp only [ite_eq_left hab, ite_eq_left (hi.mp hab)]
    · simp only [ite_eq_right hab, ite_eq_right ((not_congr hi).mp hab)]
  rw [hfirst, ← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem f ha)
    (fun a => minorArcValueCount S f (f a - h))]
  apply sum_congr rfl
  intro n _
  calc
    _ = ∑ _a ∈ S.filter (fun a => f a = n), minorArcValueCount S f (n - h) := by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, minorArcValueCount]

lemma minor_arc_shifted_value_squares {α : Type*} (S : Finset α) (f : α → ℤ) (h : ℤ) :
    (∑ n ∈ S.image f, minorArcValueCount S f (n - h) ^ 2) ≤
      ∑ n ∈ S.image f, minorArcValueCount S f n ^ 2 := by
  have hi : Set.InjOn (fun n : ℤ => n - h) (↑(S.image f) : Set ℤ) := by
    intro a _ b _ hab
    change a - h = b - h at hab
    omega
  rw [← sum_image (f := fun n : ℤ => minorArcValueCount S f n ^ 2) hi]
  apply sum_le_sum_of_ne_zero
  intro n _ hn
  apply minor_arc_value_support
  intro hz
  simp only [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hn
  exact hn rfl

lemma minor_arc_shifted_pair_card {α : Type*} (S : Finset α) (f : α → ℤ) (h : ℤ) :
    ((S ×ˢ S).filter (fun v => f v.1 - f v.2 = h)).card ≤
      ((S ×ˢ S).filter (fun v => f v.1 - f v.2 = 0)).card := by
  rw [minor_arc_pair_fiber, minor_arc_pair_fiber]
  simp only [sub_zero, ← pow_two]
  have he : 2 * (∑ n ∈ S.image f, minorArcValueCount S f n * minorArcValueCount S f (n - h)) ≤
      (∑ n ∈ S.image f, minorArcValueCount S f n ^ 2) +
        ∑ n ∈ S.image f, minorArcValueCount S f (n - h) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    have he : (2 : ℤ) * minorArcValueCount S f n * minorArcValueCount S f (n - h) ≤
        (minorArcValueCount S f n : ℤ) ^ 2 + (minorArcValueCount S f (n - h) : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((minorArcValueCount S f n : ℤ) - minorArcValueCount S f (n - h))]
    simpa only [mul_assoc] using (show
      2 * minorArcValueCount S f n * minorArcValueCount S f (n - h) ≤
        minorArcValueCount S f n ^ 2 + minorArcValueCount S f (n - h) ^ 2 by exact_mod_cast he)
  have hs := minor_arc_shifted_value_squares S f h
  omega

theorem minor_arc_prime_shifted_fiber (P : Finset ℕ) (h : ℤ) :
    (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
      (fun v => ((v.1.1 : ℤ) + v.1.2) - ((v.2.1 : ℤ) + v.2.2) = h)).card ≤
      Finset.addEnergy P P := by
  have he := minor_arc_shifted_pair_card (P ×ˢ P)
    (fun v => (v.1 : ℤ) + v.2) h
  have hz : (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
      (fun v => ((v.1.1 : ℤ) + v.1.2) - ((v.2.1 : ℤ) + v.2.2) = 0)).card =
      Finset.addEnergy P P := by
    rw [Finset.addEnergy_eq_card_filter]
    apply congrArg Finset.card
    apply filter_congr
    intro v _
    omega
  exact hz ▸ he

end TwoPointCorrelations

end OAI
end U1_21

section U1_22
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_sqrt_polynomial_minorant (a : ℝ) (ha : 0 ≤ a) :
    (1-a^2)/2+(1-a^2)^2/8+(1-a^2)^3/16 ≤ 1-a := by
  have h : 0 ≤ (a-1)^4*(a^2+4*a+5)/16 := by positivity
  nlinarith only [h]

lemma halasz_cosine_three_harmonics (x : ℝ) :
    (81/256:ℝ)-(175/512)*Real.cos (2*x)+(7/256)*Real.cos (4*x)-
      (1/512)*Real.cos (6*x) ≤ 1-|Real.cos x| := by
  have h := halasz_sqrt_polynomial_minorant |Real.cos x| (abs_nonneg _)
  have hsq : |Real.cos x|^2 = Real.cos x^2 := sq_abs _
  rw [hsq] at h
  have hfour : Real.cos (4*x) = 2*(2*Real.cos x^2-1)^2-1 := by
    rw [show 4*x=2*(2*x) by ring,Real.cos_two_mul,Real.cos_two_mul]
  have hsix : Real.cos (6*x) = 4*(2*Real.cos x^2-1)^3-3*(2*Real.cos x^2-1) := by
    rw [show 6*x=3*(2*x) by ring,Real.cos_three_mul,Real.cos_two_mul]
  rw [hfour,hsix,Real.cos_two_mul]
  convert h using 1; ring

theorem halasz_weighted_cosine_repulsion {ι : Type*} (P : Finset ι)
    (w θ : ι → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (E : ℝ)
    (h₁ : |∑ p ∈ P, w p*Real.cos (θ p)| ≤ E)
    (h₂ : |∑ p ∈ P, w p*Real.cos (2*θ p)| ≤ E)
    (h₃ : |∑ p ∈ P, w p*Real.cos (3*θ p)| ≤ E) :
    (81/256:ℝ)*(∑ p ∈ P, w p)-(95/256)*E ≤
      ∑ p ∈ P, w p*(1-|Real.cos (θ p/2)|) := by
  have hpoint (p : ι) (hp : p ∈ P) :=
    mul_le_mul_of_nonneg_left (halasz_cosine_three_harmonics (θ p/2)) (hw p hp)
  have hsum := sum_le_sum hpoint
  have hphase (p : ι) :
      2*(θ p/2)=θ p ∧ 4*(θ p/2)=2*θ p ∧ 6*(θ p/2)=3*θ p := by
    constructor
    · ring
    constructor <;> ring
  simp only [(hphase _).1,(hphase _).2.1,(hphase _).2.2,
    mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at hsum
  have hm (c : ℝ) (f : ι → ℝ) :
      (∑ p ∈ P, w p*(c*f p)) = c*(∑ p ∈ P, w p*f p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hm,hm,hm,← sum_mul] at hsum
  have ha := (abs_le.mp h₁).2
  have hb := (abs_le.mp h₂).1
  have hc := (abs_le.mp h₃).2
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hsum,ha,hb,hc]

end TwoPointCorrelations

end OAI
end U1_22

section U1_23
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Set

lemma halasz_cubic_balance {δ x L : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hL : 0 < L) :
    δ*x-x^3/(1000*L^2) ≤
      1000*δ^(3/2:ℝ)*L-x^3/(2000*L^2) := by
  have hr : δ^(3/2:ℝ) = δ*Real.sqrt δ := by
    by_cases hz : δ=0
    · simp [hz]
    have hδ0 : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hz)
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hδ0,Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hd : Real.sqrt δ^2 = δ := Real.sq_sqrt hδ
  have hl2 : 0 < L^2 := sq_pos_of_pos hL
  have hx3 : 0 ≤ x^3 := pow_nonneg hx _
  have he : x^3/(1000*L^2) = 2*(x^3/(2000*L^2)) := by
    field_simp
    ring
  rw [he,hr]
  by_cases hsmall : x ≤ 1000*Real.sqrt δ*L
  · have hh := mul_le_mul_of_nonneg_left hsmall hδ
    have hn : 0 ≤ x^3/(2000*L^2) := by positivity
    nlinarith only [hh,hn]
  · have hbig : 1000*Real.sqrt δ*L ≤ x := (lt_of_not_ge hsmall).le
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ 1000*Real.sqrt δ*L) hbig
    have hs' : 2000*δ*L^2 ≤ x^2 := by
      have hn : 0 ≤ δ*L^2 := by positivity
      nlinarith only [hs,hd,hn]
    have hc : δ*x ≤ x^3/(2000*L^2) := by
      apply (le_div_iff₀ (by positivity : 0 < 2000*L^2)).mpr
      have hh := mul_le_mul_of_nonneg_right hs' hx
      nlinarith only [hh]
    have hn : 0 ≤ 1000*(δ*Real.sqrt δ)*L := by positivity
    linarith only [hc,hn]

lemma halasz_cubic_kernel_integrable {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun x : ℝ => Real.exp (-x^3/(2000*L^2))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := 0) (p := 3) (b := 1/(2000*L^2)) (by norm_num) (by norm_num) (by positivity)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  norm_num only [Real.rpow_zero,one_mul,Real.rpow_ofNat]
  congr 1
  ring

lemma halasz_cubic_kernel_integral {L : ℝ} (hL : 0 < L) :
    (∫ x : ℝ in Ioi 0, Real.exp (-x^3/(2000*L^2))) =
      (2000:ℝ)^(1/3:ℝ)*Real.Gamma (4/3)*L^(2/3:ℝ) := by
  have h := integral_exp_neg_mul_rpow (p := 3) (b := 1/(2000*L^2))
    (by norm_num) (by positivity)
  have he : (1/(2000*L^2):ℝ)^(-1/3:ℝ) = (2000:ℝ)^(1/3:ℝ)*L^(2/3:ℝ) := by
    rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)]
    norm_num only [neg_div,neg_neg]
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hL.le]
    norm_num
  rw [he] at h
  norm_num only [one_div,div_self,show (3:ℝ)≠0 by norm_num] at h
  calc
    _ = ∫ x : ℝ in Ioi 0, Real.exp (-(2000*L^2)⁻¹*x^(3:ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      norm_num only [Real.rpow_ofNat]
      congr 1
      ring
    _ = _ := by rw [h]; ring

theorem halasz_cubic_laplace_bound {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L) :
    (∫ x : ℝ in Ioi 0, Real.exp (δ*x-x^3/(1000*L^2))) ≤
      ((2000:ℝ)^(1/3:ℝ)*Real.Gamma (4/3))*L^(2/3:ℝ)*
        Real.exp (1000*δ^(3/2:ℝ)*L) := by
  let A := Real.exp (1000*δ^(3/2:ℝ)*L)
  have hi := (halasz_cubic_kernel_integrable hL).const_mul A
  have hpoint (x : ℝ) (hx : x ∈ Ioi 0) :
      Real.exp (δ*x-x^3/(1000*L^2)) ≤ A*Real.exp (-x^3/(2000*L^2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa only [sub_eq_add_neg,neg_div] using halasz_cubic_balance hδ hx.le hL
  have hf : IntegrableOn (fun x : ℝ => Real.exp (δ*x-x^3/(1000*L^2))) (Ioi 0) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hpoint x hx
  calc
    _ ≤ ∫ x : ℝ in Ioi 0, A*Real.exp (-x^3/(2000*L^2)) :=
      setIntegral_mono_on hf hi measurableSet_Ioi hpoint
    _ = _ := by rw [integral_const_mul,halasz_cubic_kernel_integral hL]; dsimp only [A]; ring

end TwoPointCorrelations

end OAI
end U1_23

section U1_24
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem halasz_dyadic_prefix (f : ℕ → ℂ) {B : ℝ} (hB : 0≤B)
    (hzero : ‖f 0‖≤B)
    (K : ℕ) (hblock : ∀ k<K, ∀ H : ℕ, H≤2^k → ‖∑ i∈range H,f (2^k+i)‖≤B) :
    ∀ M : ℕ, M≤2^K → ‖∑ n∈range M,f n‖≤((K:ℝ)+1)*B := by
  induction K with
  | zero =>
    intro M hM
    have hM1 : M≤1 := by simpa only [pow_zero] using hM
    interval_cases M
    · simpa using hB
    · simpa using hzero
  | succ K ih =>
    have hprev : ∀ k<K, ∀ H : ℕ, H≤2^k → ‖∑ i∈range H,f (2^k+i)‖≤B :=
      fun k hk H hH => hblock k (by omega) H hH
    intro M hM
    by_cases hsmall : M≤2^K
    · have hh := ih hprev M hsmall
      push_cast
      linarith
    · have hsplit : M=2^K+(M-2^K) := by omega
      have htail : M-2^K≤2^K := by rw [pow_succ] at hM; omega
      conv_lhs => rw [hsplit, sum_range_add]
      apply (norm_add_le _ _).trans
      have hleft := ih hprev (2^K) le_rfl
      have hright := hblock K (by omega) (M-2^K) htail
      push_cast
      linarith

end TwoPointCorrelations

end OAI
end U1_24

section U1_25
namespace OAI

namespace TwoPointCorrelations

open Complex Filter MeasureTheory
open scoped Topology

noncomputable def halaszHurwitzDifference (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  (((n+1:ℕ):ℝ)+a:ℂ)^(-s)-((n+1:ℕ):ℂ)^(-s)

lemma halasz_shifted_cpow_difference {x a : ℝ} (hx : 0<x) (ha : 0≤a)
    {s : ℂ} (hs : 0<s.re) :
    ‖((x+a:ℝ):ℂ)^(-s)-(x:ℂ)^(-s)‖≤‖s‖*x^(-(s.re+1))*a := by
  have hs0 : -s≠0 := neg_ne_zero.mpr (fun h => by subst s; simp at hs)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y : ℝ => (y:ℂ)^(-s))
    (f' := fun y => -s*(y:ℂ)^(-s-1)) (a := x) (b := x+a)
    (C := ‖s‖*x^(-(s.re+1)))
    (fun y hy => (hasDerivAt_ofReal_cpow_const (by linarith [hy.1]) hs0).hasDerivWithinAt)
    (fun y hy => by
      rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1])]
      simp only [Complex.sub_re,Complex.neg_re,Complex.one_re]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
      rw [show -s.re-1= -(s.re+1) by ring]
      exact Real.rpow_le_rpow_of_nonpos hx hy.1 (by linarith))
    (x+a) (by constructor <;> linarith)
  simpa only [add_sub_cancel_left] using hh

lemma halasz_hurwitz_difference_norm {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    (n : ℕ) {s : ℂ} (hs : 0<s.re) :
    ‖halaszHurwitzDifference a n s‖≤‖s‖*((n+1:ℕ):ℝ)^(-(s.re+1)) := by
  have hh := halasz_shifted_cpow_difference
    (x := ((n+1:ℕ):ℝ)) (by positivity) ha.1 hs
  have hpos : 0≤‖s‖*((n+1:ℕ):ℝ)^(-(s.re+1)) := by positivity
  have hh' := hh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.2 hpos)
  simpa only [halaszHurwitzDifference,Complex.ofReal_add,Complex.ofReal_natCast] using hh'

lemma halasz_hurwitz_difference_summable {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0<s.re) : Summable (fun n => halaszHurwitzDifference a n s) := by
  have hp : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(s.re+1))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Nat.succ_injective
  exact (hp.mul_left ‖s‖).of_norm_bounded (halasz_hurwitz_difference_norm ha · hs)

lemma halasz_hurwitz_difference_differentiable {a : ℝ} (ha : 0≤a) (n : ℕ) :
    Differentiable ℂ (halaszHurwitzDifference a n) := by
  have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast (show n+1≠0 by omega)
  have hna : ((((n+1:ℕ):ℝ)+a):ℂ)≠0 := by
    exact_mod_cast (show (((n+1:ℕ):ℝ)+a)≠0 from (by positivity))
  exact (differentiable_id.neg.const_cpow (Or.inl hna)).sub
    (differentiable_id.neg.const_cpow (Or.inl hn))

lemma halasz_hurwitz_difference_tsum_differentiableAt {a : ℝ}
    (ha : a∈Set.Icc (0:ℝ) 1) {s : ℂ} (hs : 0<s.re) :
    DifferentiableAt ℂ (fun z => ∑' n,halaszHurwitzDifference a n z) s := by
  let V := Metric.ball s (s.re/2)
  have hp : Summable (fun n : ℕ => (‖s‖+s.re/2)*((n+1:ℕ):ℝ)^(-(s.re/2+1))) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -(s.re/2+1)< -1)).comp_injective
      Nat.succ_injective).mul_left _
  have hb : ∀ n z,z∈V → ‖halaszHurwitzDifference a n z‖≤
      (‖s‖+s.re/2)*((n+1:ℕ):ℝ)^(-(s.re/2+1)) := by
    intro n z hz
    have hdist : ‖z-s‖<s.re/2 := by simpa only [V,Metric.mem_ball,dist_eq_norm] using hz
    have hre : s.re/2<z.re := by
      have h := (Complex.abs_re_le_norm (z-s)).trans_lt hdist
      rw [Complex.sub_re] at h
      have := (abs_lt.mp h).1
      linarith
    have hn : ‖z‖≤‖s‖+s.re/2 := by
      have hh := norm_add_le (z-s) s
      rw [sub_add_cancel] at hh
      linarith
    exact (halasz_hurwitz_difference_norm ha n (by linarith)).trans
      (mul_le_mul hn
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤n+1 by omega))
          (by linarith)) (by positivity) (by positivity))
  exact (Complex.differentiableOn_tsum_of_summable_norm hp
    (fun n => (halasz_hurwitz_difference_differentiable ha.1 n).differentiableOn)
    Metric.isOpen_ball hb).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hs)))

end TwoPointCorrelations

end OAI
end U1_25
