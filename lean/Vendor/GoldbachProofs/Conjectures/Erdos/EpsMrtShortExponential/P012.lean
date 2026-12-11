import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic
import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P002
import Conjectures.Erdos.EpsMrtShortExponential.P006

section U12_0
namespace OAI

noncomputable section

namespace Problem337

theorem goldbachSieveRootCount_eq_filter_card (u d : ℕ) [NeZero d] :
    goldbachSieveRootCount u d =
      (Finset.univ.filter (fun x : ZMod d => x * ((u : ZMod d) - x) = 0)).card := by
  classical
  unfold goldbachSieveRootCount GoldbachSieveRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem goldbach_polynomial_dvd_iff_zmod (u d n : ℕ) (hn : n ≤ u) :
    d ∣ n * (u - n) ↔
      (n : ZMod d) * ((u : ZMod d) - (n : ZMod d)) = 0 := by
  rw [← Nat.cast_sub hn, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]

theorem goldbach_polynomial_count_discrepancy (u d : ℕ) [NeZero d] :
    |(((Finset.Icc 1 (u - 1)).filter (fun n => d ∣ n * (u - n))).card : ℝ) -
      ((u - 1 : ℕ) : ℝ) * goldbachSieveRootCount u d / d| ≤
        goldbachSieveRootCount u d := by
  classical
  have hI : Finset.Icc 1 (u - 1) = Finset.Ico 1 (1 + (u - 1)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hfilter : (Finset.Icc 1 (u - 1)).filter (fun n => d ∣ n * (u - n)) =
      (Finset.Ico 1 (1 + (u - 1))).filter
        (fun n : ℕ => (n : ZMod d) * ((u : ZMod d) - (n : ZMod d)) = 0) := by
    rw [← hI]
    apply Finset.filter_congr
    intro n hn
    exact goldbach_polynomial_dvd_iff_zmod u d n
      ((Finset.mem_Icc.mp hn).2.trans (Nat.sub_le u 1))
  rw [hfilter, goldbachSieveRootCount_eq_filter_card]
  exact zmod_predicate_Ico_discrepancy d
    (fun x : ZMod d => x * ((u : ZMod d) - x) = 0) 1 (u - 1)

theorem goldbach_polynomial_count_density_discrepancy (u d : ℕ) [NeZero d] :
    |(((Finset.Icc 1 (u - 1)).filter (fun n => d ∣ n * (u - n))).card : ℝ) -
      goldbachSieveDensity u d * ((u - 1 : ℕ) : ℝ)| ≤
        goldbachSieveRootCount u d := by
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, mul_div_assoc, mul_comm] using
    goldbach_polynomial_count_discrepancy u d

end Problem337

end

end OAI
end U12_0

section U12_1
namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction.Moebius
open Finset

namespace Problem337.SelbergOptimal

theorem optimalWeight_primeFactor_mass_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, |optimalWeight s z d| *
      (2 : ℝ) ^ d.primeFactors.card) ≤ (z : ℝ) * (1 + Real.log z) ^ 2 := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then (2 : ℝ) ^ d.primeFactors.card else 0 := by
      apply sum_le_sum
      intro d hd
      by_cases hdz : d ≤ z
      · rw [ite_eq_left hdz]
        have hw : |optimalWeight s z d| ≤ 1 := by
          rw [optimalWeight_formula s z d (Nat.dvd_of_mem_divisors hd)]
          convert abs_normalized_complement_le_one s hz (Nat.dvd_of_mem_divisors hd) using 1
          unfold complementNormalizer
          congr 1
          ring
        simpa using mul_le_mul_of_nonneg_right hw
          (by positivity : 0 ≤ (2 : ℝ) ^ d.primeFactors.card)
      · rw [ite_eq_right hdz, optimalWeight_eq_zero_of_lt s (lt_of_not_ge hdz)]
        simp
    _ = ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z),
        (2 : ℝ) ^ d.primeFactors.card := (sum_filter _ _).symm
    _ ≤ _ := SelbergError.sum_squarefree_pow_le _ 2 z
      (fun d hd => s.squarefree_of_mem_divisors_prodPrimes (mem_filter.mp hd).1)
      (by
        intro d hd
        obtain ⟨hdP, hdz⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, hdz⟩)

theorem errSum_optimalWeight_le_log (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤
        (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card) :
    s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) ≤
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 := by
  calc
    _ ≤ (∑ d ∈ s.prodPrimes.divisors, |optimalWeight s z d| *
        (2 : ℝ) ^ d.primeFactors.card) ^ 2 :=
      SelbergError.errSum_lambdaSquared_le_sq s (optimalWeight s z)
        (fun d => (2 : ℝ) ^ d.primeFactors.card) hrem
    _ ≤ ((z : ℝ) * (1 + Real.log z) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg (by intros; positivity))
        (optimalWeight_primeFactor_mass_le s hz) 2
    _ = _ := by ring

theorem siftedSum_le_log_error (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤
        (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 :=
  (siftedSum_le s hz).trans
    (add_le_add le_rfl (errSum_optimalWeight_le_log s hz hrem))

end Problem337.SelbergOptimal

end

end OAI
end U12_1

section U12_2
namespace OAI

namespace J970

section

open scoped BigOperators
namespace ErdosLatticeChain

def vectorLength (v : ℕ × ℕ) : ℕ := v.1+v.2

def totalLength (V : Finset (ℕ × ℕ)) : ℕ := ∑ v ∈ V, vectorLength v

def shortVectors (V : Finset (ℕ × ℕ)) (T : ℕ) : Finset (ℕ × ℕ) :=
  V.filter fun v => vectorLength v ≤ T

def longVectors (V : Finset (ℕ × ℕ)) (T : ℕ) : Finset (ℕ × ℕ) :=
  V.filter fun v => T < vectorLength v

def shortSquareEmbedding (V : Finset (ℕ × ℕ)) (T : ℕ) :
    ↥(shortVectors V T) ↪ (Fin (T+1) × Fin (T+1)) where
  toFun v :=
    (⟨v.1.1, by
      have h := (Finset.mem_filter.mp v.2).2
      dsimp [vectorLength] at h
      omega⟩,
     ⟨v.1.2, by
      have h := (Finset.mem_filter.mp v.2).2
      dsimp [vectorLength] at h
      omega⟩)
  inj' := by
    intro u v h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun w : Fin (T+1) × Fin (T+1) => w.1.val) h
    · exact congrArg (fun w : Fin (T+1) × Fin (T+1) => w.2.val) h

theorem short_card_le_square (V : Finset (ℕ × ℕ)) (T : ℕ) :
    (shortVectors V T).card ≤ (T+1)^2 := by
  have h := Fintype.card_le_of_embedding (shortSquareEmbedding V T)
  simpa [pow_two] using h

theorem short_long_card (V : Finset (ℕ × ℕ)) (T : ℕ) :
    (shortVectors V T).card+(longVectors V T).card = V.card := by
  simpa only [shortVectors, longVectors, not_le] using
    Finset.card_filter_add_card_filter_not (s := V) (fun v => vectorLength v ≤ T)

theorem long_card_mul_le_length (V : Finset (ℕ × ℕ)) (T : ℕ) :
    (T+1)*(longVectors V T).card ≤ totalLength V := by
  calc
    _ = ∑ _v ∈ longVectors V T, (T+1) := by simp [mul_comm]
    _ ≤ ∑ v ∈ longVectors V T, vectorLength v := by
      apply Finset.sum_le_sum
      intro v hv
      exact (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ V, vectorLength v := Finset.sum_le_sum_of_subset
      (Finset.filter_subset _ _)
    _ = _ := rfl

theorem card_le_square_add_div (V : Finset (ℕ × ℕ)) (T : ℕ) {L : ℝ}
    (hL : (totalLength V : ℝ) ≤ L) :
    (V.card : ℝ) ≤ ((T : ℝ)+1)^2+L/((T : ℝ)+1) := by
  have hden : (0 : ℝ) < (T : ℝ)+1 := by positivity
  have hs : ((shortVectors V T).card : ℝ) ≤ ((T : ℝ)+1)^2 := by
    exact_mod_cast short_card_le_square V T
  have hl : ((T : ℝ)+1)*((longVectors V T).card : ℝ) ≤ L := by
    have h : ((T : ℝ)+1)*((longVectors V T).card : ℝ) ≤ (totalLength V : ℝ) := by
      exact_mod_cast long_card_mul_le_length V T
    exact h.trans hL
  have hld : ((longVectors V T).card : ℝ) ≤ L/((T : ℝ)+1) :=
    (le_div_iff₀ hden).mpr (by nlinarith only [hl])
  have he : ((shortVectors V T).card : ℝ)+((longVectors V T).card : ℝ) = (V.card : ℝ) := by
    exact_mod_cast short_long_card V T
  linarith

end ErdosLatticeChain

end

section

open scoped BigOperators
namespace ErdosLatticeChain

theorem consecutive_sum {n : ℕ} (f : Fin (n+1) → ℤ) :
    (∑ i : Fin n, (f i.succ-f i.castSucc)) = f (Fin.last n)-f 0 := by
  have hfirst := Fin.sum_univ_succ f
  have hlast := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  linarith

def coordinateVariation {n : ℕ} (f : Fin (n+1) → ℤ) : ℕ :=
  ∑ i : Fin n, (f i.succ-f i.castSucc).natAbs

theorem variation_of_monotone {n : ℕ} (f : Fin (n+1) → ℤ) (hf : Monotone f) :
    (coordinateVariation f : ℝ) = (f (Fin.last n) : ℝ)-(f 0 : ℝ) := by
  have he : (coordinateVariation f : ℤ) = f (Fin.last n)-f 0 := by
    unfold coordinateVariation
    push_cast
    rw [← consecutive_sum f]
    apply Finset.sum_congr rfl
    intro i _
    exact abs_of_nonneg (sub_nonneg.mpr (hf (by exact_mod_cast Nat.le_succ i.val)))
  exact_mod_cast he

theorem variation_of_antitone {n : ℕ} (f : Fin (n+1) → ℤ) (hf : Antitone f) :
    (coordinateVariation f : ℝ) = (f 0 : ℝ)-(f (Fin.last n) : ℝ) := by
  have he : (coordinateVariation f : ℤ) = f 0-f (Fin.last n) := by
    unfold coordinateVariation
    push_cast
    have h := consecutive_sum f
    have hneg : (∑ i : Fin n, -(f i.succ-f i.castSucc)) = f 0-f (Fin.last n) := by
      rw [Finset.sum_neg_distrib, h]
      ring
    rw [← hneg]
    apply Finset.sum_congr rfl
    intro i _
    exact abs_of_nonpos (sub_nonpos.mpr (hf (by exact_mod_cast Nat.le_succ i.val)))
  exact_mod_cast he

theorem variation_le_box {n : ℕ} (f : Fin (n+1) → ℤ) (S : ℝ)
    (hf : Monotone f ∨ Antitone f) (hbox : ∀ i, 0 ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ S) :
    (coordinateVariation f : ℝ) ≤ S := by
  rcases hf with hf | hf
  · rw [variation_of_monotone f hf]
    linarith [(hbox 0).1, (hbox (Fin.last n)).2]
  · rw [variation_of_antitone f hf]
    linarith [(hbox (Fin.last n)).1, (hbox 0).2]

end ErdosLatticeChain

end

namespace ErdosLatticeChain

theorem vector_card_bound (V : Finset (ℕ × ℕ)) {L : ℝ} (hL : 0 ≤ L)
    (hlength : (totalLength V : ℝ) ≤ L) :
    (V.card : ℝ) ≤ 5*(1+L^((2 : ℝ)/3)) := by
  by_cases hL1 : 1 ≤ L
  · have hLp : 0 < L := by linarith
    let r := L^((1 : ℝ)/3)
    let T := ⌊r⌋₊
    have hr : 1 ≤ r := Real.one_le_rpow hL1 (by norm_num)
    have hrp : 0 < r := by linarith
    have hT : (T : ℝ) ≤ r := Nat.floor_le hrp.le
    have hTr : r ≤ (T : ℝ)+1 := (Nat.lt_floor_add_one r).le
    have hT2 : (T : ℝ)+1 ≤ 2*r := by linarith
    have hsquare : ((T : ℝ)+1)^2 ≤ 4*L^((2 : ℝ)/3) := by
      calc
        _ ≤ (2*r)^2 := by gcongr
        _ = _ := by
          dsimp [r]
          rw [mul_pow, ← Real.rpow_mul_natCast hL]
          norm_num
    have hlong : L/((T : ℝ)+1) ≤ L^((2 : ℝ)/3) := by
      calc
        _ ≤ L/r := div_le_div_of_nonneg_left hL hrp hTr
        _ = _ := by
          dsimp [r]
          rw [show (2 : ℝ)/3 = 1-1/3 by norm_num, Real.rpow_sub hLp, Real.rpow_one]
    have h := card_le_square_add_div V T hlength
    linarith
  · have h := card_le_square_add_div V 0 hlength
    have hp := Real.rpow_nonneg hL ((2 : ℝ)/3)
    norm_num at h
    linarith

theorem vector_card_bound_actual (V : Finset (ℕ × ℕ)) :
    (V.card : ℝ) ≤ 5*(1+(totalLength V : ℝ)^((2 : ℝ)/3)) :=
  vector_card_bound V (Nat.cast_nonneg _) le_rfl

end ErdosLatticeChain

section

open scoped BigOperators
namespace ErdosLatticeChain

def earlierIndex {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val, by have := i.isLt; omega⟩
def laterIndex {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩

theorem earlier_lt_later {n : ℕ} (i : Fin (n-1)) : earlierIndex i < laterIndex i :=
  Nat.lt_succ_self i.val

def consecutiveDifference {n : ℕ} (P : Fin n → ℤ × ℤ) (i : Fin (n-1)) : ℤ × ℤ :=
  ((P (laterIndex i)).1-(P (earlierIndex i)).1,
   (P (laterIndex i)).2-(P (earlierIndex i)).2)

def natIncrement {n : ℕ} (P : Fin n → ℤ × ℤ) (i : Fin (n-1)) : ℕ × ℕ :=
  ((consecutiveDifference P i).1.natAbs, (consecutiveDifference P i).2.natAbs)

noncomputable def incrementVectors {n : ℕ} (P : Fin n → ℤ × ℤ) : Finset (ℕ × ℕ) :=
  Finset.univ.image (natIncrement P)

theorem int_eq_of_natAbs_eq_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a.natAbs = b.natAbs) : a = b := by
  have hc := congrArg (fun n : ℕ => (n : ℤ)) h
  simpa only [Int.natCast_natAbs, abs_of_nonneg ha, abs_of_nonneg hb] using hc

theorem int_eq_of_natAbs_eq_nonpos {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0)
    (h : a.natAbs = b.natAbs) : a = b := by
  have hc := congrArg (fun n : ℕ => (n : ℤ)) h
  have hn : -a = -b := by
    simpa only [Int.natCast_natAbs, abs_of_nonpos ha, abs_of_nonpos hb] using hc
  exact neg_injective hn

theorem natIncrement_injective {n : ℕ} (P : Fin n → ℤ × ℤ)
    (hx : Monotone fun i => (P i).1)
    (hy : (Monotone fun i => (P i).2) ∨ (Antitone fun i => (P i).2))
    (hd : Function.Injective (consecutiveDifference P)) : Function.Injective (natIncrement P) := by
  intro i j h
  apply hd
  apply Prod.ext
  · apply int_eq_of_natAbs_eq_nonneg
      (sub_nonneg.mpr (hx (earlier_lt_later i).le))
      (sub_nonneg.mpr (hx (earlier_lt_later j).le))
    exact congrArg Prod.fst h
  · rcases hy with hy | hy
    · apply int_eq_of_natAbs_eq_nonneg
        (sub_nonneg.mpr (hy (earlier_lt_later i).le))
        (sub_nonneg.mpr (hy (earlier_lt_later j).le))
      exact congrArg Prod.snd h
    · apply int_eq_of_natAbs_eq_nonpos
        (sub_nonpos.mpr (hy (earlier_lt_later i).le))
        (sub_nonpos.mpr (hy (earlier_lt_later j).le))
      exact congrArg Prod.snd h

theorem incrementVectors_card {n : ℕ} (P : Fin n → ℤ × ℤ)
    (hi : Function.Injective (natIncrement P)) : (incrementVectors P).card = n-1 := by
  rw [incrementVectors, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

theorem incrementVectors_length {n : ℕ} (P : Fin (n+1) → ℤ × ℤ)
    (hi : Function.Injective (natIncrement P)) :
    totalLength (incrementVectors P) =
      coordinateVariation (fun i => (P i).1)+coordinateVariation (fun i => (P i).2) := by
  unfold totalLength incrementVectors
  rw [Finset.sum_image]
  · change (∑ i : Fin n, (((P i.succ).1-(P i.castSucc).1).natAbs +
        ((P i.succ).2-(P i.castSucc).2).natAbs)) = _
    rw [Finset.sum_add_distrib]
    rfl
  · exact fun i _ j _ h => hi h

theorem consecutive_first_pos {n : ℕ} (P : Fin n → ℤ × ℤ)
    (hx : StrictMono fun i => (P i).1) (i : Fin (n-1)) :
    0 < (consecutiveDifference P i).1 := sub_pos.mpr (hx (earlier_lt_later i))

end ErdosLatticeChain

end

namespace ErdosImplicitCurvature

noncomputable def inflectionPolynomial (Q : Bivariate) : Bivariate :=
  partialX (partialX Q)*(partialY Q)^2 -
    2*partialX (partialY Q)*partialX Q*partialY Q +
    partialY (partialY Q)*(partialX Q)^2

theorem peval_inflectionPolynomial (Q : Bivariate) (x y : ℝ) :
    peval (inflectionPolynomial Q) x y =
      peval (partialX (partialX Q)) x y*(peval (partialY Q) x y)^2 -
      2*peval (partialX (partialY Q)) x y*peval (partialX Q) x y*peval (partialY Q) x y +
      peval (partialY (partialY Q)) x y*(peval (partialX Q) x y)^2 := by
  simp [inflectionPolynomial, peval]

theorem curvature_scalar_identity {a b c d e u v : ℝ} (hb : b ≠ 0)
    (h1 : a+b*u = 0) (h2 : c+2*d*u+e*u^2+b*v = 0) :
    u = -a/b ∧ v = -(c*b^2-2*d*a*b+e*a^2)/b^3 := by
  have hu : u = -a/b := (eq_div_iff hb).mpr (by nlinarith only [h1])
  refine ⟨hu, ?_⟩
  apply (eq_div_iff (pow_ne_zero 3 hb)).mpr
  rw [hu] at h2
  field_simp at h2
  linear_combination h2

theorem implicit_derivatives (Q : Bivariate) (f : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I)
    (hcurve : ∀ t ∈ I, peval Q t (f t) = 0) {x : ℝ} (hx : x ∈ I)
    (hQy : peval (partialY Q) x (f x) ≠ 0) :
    deriv f x = -peval (partialX Q) x (f x)/peval (partialY Q) x (f x) ∧
      deriv (deriv f) x = -peval (inflectionPolynomial Q) x (f x)/(peval (partialY Q) x (f x))^3 := by
  rw [peval_inflectionPolynomial]
  exact curvature_scalar_identity hQy
    (implicit_first_equation Q f hI (hf.differentiableOn (by norm_num)) hcurve hx)
    (implicit_second_equation Q f hI hf hcurve hx)

theorem implicit_second_derivative (Q : Bivariate) (f : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I)
    (hcurve : ∀ t ∈ I, peval Q t (f t) = 0) {x : ℝ} (hx : x ∈ I)
    (hQy : peval (partialY Q) x (f x) ≠ 0) :
    deriv (deriv f) x = -peval (inflectionPolynomial Q) x (f x)/(peval (partialY Q) x (f x))^3 :=
  (implicit_derivatives Q f hI hf hcurve hx hQy).2

theorem curvature_zero_iff (Q : Bivariate) (f : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I)
    (hcurve : ∀ t ∈ I, peval Q t (f t) = 0) {x : ℝ} (hx : x ∈ I)
    (hQy : peval (partialY Q) x (f x) ≠ 0) :
    deriv (deriv f) x = 0 ↔ peval (inflectionPolynomial Q) x (f x) = 0 := by
  rw [implicit_second_derivative Q f hI hf hcurve hx hQy]
  simp [div_eq_zero_iff, hQy]

theorem curvature_ne_zero_iff (Q : Bivariate) (f : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I)
    (hcurve : ∀ t ∈ I, peval Q t (f t) = 0) {x : ℝ} (hx : x ∈ I)
    (hQy : peval (partialY Q) x (f x) ≠ 0) :
    deriv (deriv f) x ≠ 0 ↔ peval (inflectionPolynomial Q) x (f x) ≠ 0 :=
  not_congr (curvature_zero_iff Q f hI hf hcurve hx hQy)

end ErdosImplicitCurvature

namespace ErdosLatticeChain

theorem lattice_chain_bound {n : ℕ} (P : Fin n → ℤ × ℤ) (S : ℝ) (hS : 0 ≤ S)
    (hx : StrictMono fun i => (P i).1)
    (hy : (Monotone fun i => (P i).2) ∨ (Antitone fun i => (P i).2))
    (hbox : ∀ i, (0 ≤ ((P i).1 : ℝ) ∧ ((P i).1 : ℝ) ≤ S) ∧
      (0 ≤ ((P i).2 : ℝ) ∧ ((P i).2 : ℝ) ≤ S))
    (hd : Function.Injective (consecutiveDifference P)) :
    (n : ℝ) ≤ 12*(1+S^((2 : ℝ)/3)) := by
  have hp : 0 ≤ S^((2 : ℝ)/3) := Real.rpow_nonneg hS _
  cases n with
  | zero => simp only [Nat.cast_zero]; positivity
  | succ n =>
    have hi := natIncrement_injective P hx.monotone hy hd
    have hcard : (incrementVectors P).card = n := by
      simpa using incrementVectors_card P hi
    have hlength : (totalLength (incrementVectors P) : ℝ) ≤ 2*S := by
      rw [incrementVectors_length P hi, Nat.cast_add]
      have h1 := variation_le_box (fun i => (P i).1) S (Or.inl hx.monotone) (fun i => (hbox i).1)
      have h2 := variation_le_box (fun i => (P i).2) S hy (fun i => (hbox i).2)
      linarith
    have hv := vector_card_bound (incrementVectors P) (show 0 ≤ 2*S by positivity) hlength
    rw [hcard] at hv
    have htwo : (2*S)^((2 : ℝ)/3) ≤ 2*S^((2 : ℝ)/3) := by
      rw [Real.mul_rpow (by norm_num) hS]
      apply mul_le_mul_of_nonneg_right _ hp
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (2 : ℝ)/3 ≤ 1 by norm_num)
      simpa only [Real.rpow_one] using h
    simp only [Nat.cast_succ]
    linarith

noncomputable def chainPoints {n : ℕ} (P : Fin n → ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.univ.image P

theorem lattice_chain_card_bound {n : ℕ} (P : Fin n → ℤ × ℤ) (S : ℝ) (hS : 0 ≤ S)
    (hx : StrictMono fun i => (P i).1)
    (hy : (Monotone fun i => (P i).2) ∨ (Antitone fun i => (P i).2))
    (hbox : ∀ i, (0 ≤ ((P i).1 : ℝ) ∧ ((P i).1 : ℝ) ≤ S) ∧
      (0 ≤ ((P i).2 : ℝ) ∧ ((P i).2 : ℝ) ≤ S))
    (hd : Function.Injective (consecutiveDifference P)) :
    ((chainPoints P).card : ℝ) ≤ 12*(1+S^((2 : ℝ)/3)) := by
  have hi : Function.Injective P := by
    intro i j h
    exact hx.injective (congrArg Prod.fst h)
  rw [chainPoints, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  exact lattice_chain_bound P S hS hx hy hbox hd

noncomputable def consecutiveSlope {n : ℕ} (P : Fin n → ℤ × ℤ) (i : Fin (n-1)) : ℝ :=
  ((consecutiveDifference P i).2 : ℝ)/((consecutiveDifference P i).1 : ℝ)

theorem difference_injective_of_slope {n : ℕ} (P : Fin n → ℤ × ℤ)
    (hs : Function.Injective (consecutiveSlope P)) :
    Function.Injective (consecutiveDifference P) := by
  intro i j h
  apply hs
  exact congrArg (fun v : ℤ × ℤ => (v.2 : ℝ)/(v.1 : ℝ)) h

theorem lattice_chain_strict_slopes {n : ℕ} (P : Fin n → ℤ × ℤ) (S : ℝ) (hS : 0 ≤ S)
    (hx : StrictMono fun i => (P i).1)
    (hy : (Monotone fun i => (P i).2) ∨ (Antitone fun i => (P i).2))
    (hbox : ∀ i, (0 ≤ ((P i).1 : ℝ) ∧ ((P i).1 : ℝ) ≤ S) ∧
      (0 ≤ ((P i).2 : ℝ) ∧ ((P i).2 : ℝ) ≤ S))
    (hs : StrictMono (consecutiveSlope P) ∨ StrictAnti (consecutiveSlope P)) :
    ((chainPoints P).card : ℝ) ≤ 12*(1+S^((2 : ℝ)/3)) := by
  apply lattice_chain_card_bound P S hS hx hy hbox
  apply difference_injective_of_slope P
  rcases hs with hs | hs
  · exact hs.injective
  · exact hs.injective

end ErdosLatticeChain

namespace ErdosConvexGraph

open ErdosLatticeChain

theorem convex_secants_lt {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ I f)
    {a b c d : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (f b-f a)/(b-a) < (f d-f c)/(d-c) := by
  rcases eq_or_lt_of_le hbc with hbc | hbc
  · subst c
    exact hf.slope_strict_mono_adjacent ha hd hab hcd
  · exact (hf.slope_strict_mono_adjacent ha hc hab hbc).trans
      (hf.slope_strict_mono_adjacent hb hd hbc hcd)

theorem concave_secants_lt {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ I f)
    {a b c d : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (f d-f c)/(d-c) < (f b-f a)/(b-a) := by
  rcases eq_or_lt_of_le hbc with hbc | hbc
  · subst c
    exact hf.slope_anti_adjacent ha hd hab hcd
  · exact (hf.slope_anti_adjacent hb hd hbc hcd).trans
      (hf.slope_anti_adjacent ha hc hab hbc)

noncomputable def secantSlopes {n : ℕ} (f : ℝ → ℝ) (x : Fin n → ℝ)
    (i : Fin (n-1)) : ℝ :=
  (f (x (laterIndex i))-f (x (earlierIndex i)))/(x (laterIndex i)-x (earlierIndex i))

theorem consecutive_intervals_ordered {n : ℕ} {i j : Fin (n-1)} (hij : i < j) :
    laterIndex i ≤ earlierIndex j := Nat.succ_le_of_lt hij

theorem convex_secantSlopes_strictMono {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) (x : Fin n → ℝ) (hx : StrictMono x)
    (hdom : ∀ i, x i ∈ I) : StrictMono (secantSlopes f x) := by
  intro i j hij
  exact convex_secants_lt hf (hdom _) (hdom _) (hdom _) (hdom _)
    (hx (earlier_lt_later i)) (hx.monotone (consecutive_intervals_ordered hij))
    (hx (earlier_lt_later j))

theorem concave_secantSlopes_strictAnti {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ I f) (x : Fin n → ℝ) (hx : StrictMono x)
    (hdom : ∀ i, x i ∈ I) : StrictAnti (secantSlopes f x) := by
  intro i j hij
  exact concave_secants_lt hf (hdom _) (hdom _) (hdom _) (hdom _)
    (hx (earlier_lt_later i)) (hx.monotone (consecutive_intervals_ordered hij))
    (hx (earlier_lt_later j))

theorem consecutiveSlope_eq_secantSlopes {n : ℕ} (P : Fin n → ℤ × ℤ) (f : ℝ → ℝ)
    (hgraph : ∀ i, ((P i).2 : ℝ) = f ((P i).1 : ℝ)) :
    consecutiveSlope P = secantSlopes f (fun i => ((P i).1 : ℝ)) := by
  funext i
  simp only [consecutiveSlope, consecutiveDifference, secantSlopes, Int.cast_sub, hgraph]

end ErdosConvexGraph

namespace ErdosConvexGraph

open ErdosLatticeChain

def OnGraph (I : Set ℝ) (f : ℝ → ℝ) (p : ℤ × ℤ) : Prop :=
  (p.1 : ℝ) ∈ I ∧ (p.2 : ℝ) = f (p.1 : ℝ)

def InSquare (S : ℝ) (p : ℤ × ℤ) : Prop :=
  (0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ S) ∧ (0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ S)

theorem graph_chain_y_monotone {n : ℕ} (P : Fin n → ℤ × ℤ) (I : Set ℝ) (f : ℝ → ℝ)
    (hx : Monotone fun i => (P i).1)
    (hf : MonotoneOn f I ∨ AntitoneOn f I) (hgraph : ∀ i, OnGraph I f (P i)) :
    (Monotone fun i => (P i).2) ∨ (Antitone fun i => (P i).2) := by
  rcases hf with hf | hf
  · left
    intro i j hij
    have h := hf (hgraph i).1 (hgraph j).1 (show ((P i).1 : ℝ) ≤ ((P j).1 : ℝ) by
      exact_mod_cast hx hij)
    rw [← (hgraph i).2, ← (hgraph j).2] at h
    exact_mod_cast h
  · right
    intro i j hij
    have h := hf (hgraph i).1 (hgraph j).1 (show ((P i).1 : ℝ) ≤ ((P j).1 : ℝ) by
      exact_mod_cast hx hij)
    rw [← (hgraph i).2, ← (hgraph j).2] at h
    exact_mod_cast h

theorem graph_chain_slopes {n : ℕ} (P : Fin n → ℤ × ℤ) (I : Set ℝ) (f : ℝ → ℝ)
    (hx : StrictMono fun i => (P i).1)
    (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f)
    (hgraph : ∀ i, OnGraph I f (P i)) :
    StrictMono (consecutiveSlope P) ∨ StrictAnti (consecutiveSlope P) := by
  have hxr : StrictMono fun i => ((P i).1 : ℝ) := by
    intro i j hij
    change ((P i).1 : ℝ) < ((P j).1 : ℝ)
    exact_mod_cast (show (P i).1 < (P j).1 from hx hij)
  rw [consecutiveSlope_eq_secantSlopes P f (fun i => (hgraph i).2)]
  rcases hf with hf | hf
  · exact Or.inl (convex_secantSlopes_strictMono hf _ hxr (fun i => (hgraph i).1))
  · exact Or.inr (concave_secantSlopes_strictAnti hf _ hxr (fun i => (hgraph i).1))

theorem graph_chain_bound {n : ℕ} (P : Fin n → ℤ × ℤ) (I : Set ℝ) (f : ℝ → ℝ)
    (S : ℝ) (hS : 0 ≤ S) (hx : StrictMono fun i => (P i).1)
    (hcurve : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f)
    (hmono : MonotoneOn f I ∨ AntitoneOn f I)
    (hgraph : ∀ i, OnGraph I f (P i)) (hbox : ∀ i, InSquare S (P i)) :
    (n : ℝ) ≤ 12*(1+S^((2 : ℝ)/3)) := by
  apply lattice_chain_bound P S hS hx (graph_chain_y_monotone P I f hx.monotone hmono hgraph) hbox
  apply difference_injective_of_slope P
  rcases graph_chain_slopes P I f hx hcurve hgraph with hs | hs
  · exact hs.injective
  · exact hs.injective

theorem graph_chain_card_bound {n : ℕ} (P : Fin n → ℤ × ℤ) (I : Set ℝ) (f : ℝ → ℝ)
    (S : ℝ) (hS : 0 ≤ S) (hx : StrictMono fun i => (P i).1)
    (hcurve : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f)
    (hmono : MonotoneOn f I ∨ AntitoneOn f I)
    (hgraph : ∀ i, OnGraph I f (P i)) (hbox : ∀ i, InSquare S (P i)) :
    ((chainPoints P).card : ℝ) ≤ 12*(1+S^((2 : ℝ)/3)) :=
  lattice_chain_strict_slopes P S hS hx (graph_chain_y_monotone P I f hx.monotone hmono hgraph)
    hbox (graph_chain_slopes P I f hx hcurve hgraph)

end ErdosConvexGraph

namespace ErdosConvexGraph

def graphAbscissae (G : Finset (ℤ × ℤ)) : Finset ℤ := G.image Prod.fst

noncomputable def graphEnumeration (G : Finset (ℤ × ℤ)) (f : ℝ → ℝ)
    (i : Fin (graphAbscissae G).card) : ℤ × ℤ :=
  ((graphAbscissae G).orderEmbOfFin rfl i,
    ⌊f (((graphAbscissae G).orderEmbOfFin rfl i : ℤ) : ℝ)⌋)

theorem onGraph_fst_injective {I : Set ℝ} {f : ℝ → ℝ} {p q : ℤ × ℤ}
    (hp : OnGraph I f p) (hq : OnGraph I f q) (h : p.1 = q.1) : p = q := by
  apply Prod.ext h
  have he : (p.2 : ℝ) = (q.2 : ℝ) := by rw [hp.2, hq.2, h]
  exact_mod_cast he

theorem graphAbscissae_card (G : Finset (ℤ × ℤ)) (I : Set ℝ) (f : ℝ → ℝ)
    (hG : ∀ p ∈ G, OnGraph I f p) : (graphAbscissae G).card = G.card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq h
  exact onGraph_fst_injective (hG p hp) (hG q hq) h

theorem graphEnumeration_mem (G : Finset (ℤ × ℤ)) (I : Set ℝ) (f : ℝ → ℝ)
    (hG : ∀ p ∈ G, OnGraph I f p) (i : Fin (graphAbscissae G).card) :
    graphEnumeration G f i ∈ G := by
  have hm := (graphAbscissae G).orderEmbOfFin_mem rfl i
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hm
  have hpoint : graphEnumeration G f i = p := by
    apply Prod.ext
    · exact he.symm
    · change ⌊f (((graphAbscissae G).orderEmbOfFin rfl i : ℤ) : ℝ)⌋ = p.2
      rw [← he, ← (hG p hp).2]
      exact Int.floor_intCast _
  rw [hpoint]
  exact hp

theorem graphEnumeration_strictMono (G : Finset (ℤ × ℤ)) (f : ℝ → ℝ) :
    StrictMono fun i => (graphEnumeration G f i).1 :=
  ((graphAbscissae G).orderEmbOfFin rfl).strictMono

theorem finite_graph_set_bound (G : Finset (ℤ × ℤ)) (I : Set ℝ) (f : ℝ → ℝ)
    (S : ℝ) (hS : 0 ≤ S)
    (hcurve : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f)
    (hmono : MonotoneOn f I ∨ AntitoneOn f I)
    (hgraph : ∀ p ∈ G, OnGraph I f p) (hbox : ∀ p ∈ G, InSquare S p) :
    (G.card : ℝ) ≤ 12*(1+S^((2 : ℝ)/3)) := by
  have h := graph_chain_bound (graphEnumeration G f) I f S hS
    (graphEnumeration_strictMono G f) hcurve hmono
    (fun i => hgraph _ (graphEnumeration_mem G I f hgraph i))
    (fun i => hbox _ (graphEnumeration_mem G I f hgraph i))
  rwa [graphAbscissae_card G I f hgraph] at h

open scoped Classical

noncomputable def graphLatticePoints (I : Set ℝ) (f : ℝ → ℝ) (S : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) ⌊S⌋).product (Finset.Icc (0 : ℤ) ⌊S⌋)).filter (OnGraph I f)

theorem mem_graphLatticePoints (I : Set ℝ) (f : ℝ → ℝ) (S : ℝ) (p : ℤ × ℤ) :
    p ∈ graphLatticePoints I f S ↔ InSquare S p ∧ OnGraph I f p := by
  simp only [graphLatticePoints, InSquare, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_Icc, Int.le_floor, Int.cast_nonneg_iff]

theorem graph_arc_lattice_bound (I : Set ℝ) (f : ℝ → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hcurve : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f)
    (hmono : MonotoneOn f I ∨ AntitoneOn f I) :
    ((graphLatticePoints I f S).card : ℝ) ≤ 12*(1+S^((2 : ℝ)/3)) :=
  finite_graph_set_bound _ I f S hS hcurve hmono
    (fun p hp => ((mem_graphLatticePoints I f S p).mp hp).2)
    (fun p hp => ((mem_graphLatticePoints I f S p).mp hp).1)

theorem closed_graph_arc_bound (a b : ℝ) (f : ℝ → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hcurve : StrictConvexOn ℝ (Set.Icc a b) f ∨ StrictConcaveOn ℝ (Set.Icc a b) f)
    (hmono : MonotoneOn f (Set.Icc a b) ∨ AntitoneOn f (Set.Icc a b)) :
    ((graphLatticePoints (Set.Icc a b) f S).card : ℝ) ≤ 12*(1+S^((2 : ℝ)/3)) :=
  graph_arc_lattice_bound _ f S hS hcurve hmono

theorem open_graph_arc_bound (a b : ℝ) (f : ℝ → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hcurve : StrictConvexOn ℝ (Set.Ioo a b) f ∨ StrictConcaveOn ℝ (Set.Ioo a b) f)
    (hmono : MonotoneOn f (Set.Ioo a b) ∨ AntitoneOn f (Set.Ioo a b)) :
    ((graphLatticePoints (Set.Ioo a b) f S).card : ℝ) ≤ 12*(1+S^((2 : ℝ)/3)) :=
  graph_arc_lattice_bound _ f S hS hcurve hmono

end ErdosConvexGraph

namespace ErdosImplicitCurvature

noncomputable def curvatureRatio (Q : Bivariate) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  peval (inflectionPolynomial Q) x (f x)/(peval (partialY Q) x (f x))^3

theorem strictConvexOn_of_curvatureRatio (Q : Bivariate) (f : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hconv : Convex ℝ I) (hf : ContDiffOn ℝ 2 f I)
    (hcurve : ∀ x ∈ I, peval Q x (f x) = 0)
    (hQy : ∀ x ∈ I, peval (partialY Q) x (f x) ≠ 0)
    (hsign : ∀ x ∈ I, curvatureRatio Q f x < 0) : StrictConvexOn ℝ I f := by
  apply strictConvexOn_of_deriv2_pos hconv hf.continuousOn
  intro x hx
  have hxI := interior_subset hx
  change 0 < deriv (deriv f) x
  rw [implicit_second_derivative Q f hI hf hcurve hxI (hQy x hxI), neg_div]
  exact neg_pos.mpr (hsign x hxI)

theorem strictConcaveOn_of_curvatureRatio (Q : Bivariate) (f : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hconv : Convex ℝ I) (hf : ContDiffOn ℝ 2 f I)
    (hcurve : ∀ x ∈ I, peval Q x (f x) = 0)
    (hQy : ∀ x ∈ I, peval (partialY Q) x (f x) ≠ 0)
    (hsign : ∀ x ∈ I, 0 < curvatureRatio Q f x) : StrictConcaveOn ℝ I f := by
  apply strictConcaveOn_of_deriv2_neg hconv hf.continuousOn
  intro x hx
  have hxI := interior_subset hx
  change deriv (deriv f) x < 0
  rw [implicit_second_derivative Q f hI hf hcurve hxI (hQy x hxI), neg_div]
  exact neg_neg_of_pos (hsign x hxI)

theorem implicit_graph_lattice_bound (Q : Bivariate) (f : ℝ → ℝ) (a b S : ℝ)
    (hS : 0 ≤ S) (hf : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hcurve : ∀ x ∈ Set.Ioo a b, peval Q x (f x) = 0)
    (hQy : ∀ x ∈ Set.Ioo a b, peval (partialY Q) x (f x) ≠ 0)
    (hsign : (∀ x ∈ Set.Ioo a b, curvatureRatio Q f x < 0) ∨
      (∀ x ∈ Set.Ioo a b, 0 < curvatureRatio Q f x))
    (hmono : MonotoneOn f (Set.Ioo a b) ∨ AntitoneOn f (Set.Ioo a b)) :
    ((ErdosConvexGraph.graphLatticePoints (Set.Ioo a b) f S).card : ℝ) ≤
      12*(1+S^((2 : ℝ)/3)) := by
  apply ErdosConvexGraph.open_graph_arc_bound a b f S hS _ hmono
  rcases hsign with hsign | hsign
  · exact Or.inl (strictConvexOn_of_curvatureRatio Q f isOpen_Ioo (convex_Ioo a b) hf hcurve hQy hsign)
  · exact Or.inr (strictConcaveOn_of_curvatureRatio Q f isOpen_Ioo (convex_Ioo a b) hf hcurve hQy hsign)

theorem continuous_nonzero_fixed_sign {I : Set ℝ} {g : ℝ → ℝ}
    (hI : IsPreconnected I) (hg : ContinuousOn g I) (hne : ∀ x ∈ I, g x ≠ 0) :
    (∀ x ∈ I, 0 < g x) ∨ (∀ x ∈ I, g x < 0) := by
  by_cases hp : ∀ x ∈ I, 0 < g x
  · exact Or.inl hp
  · right
    push Not at hp
    obtain ⟨a, ha, hga⟩ := hp
    have hneg : g a < 0 := by
      rcases lt_or_eq_of_le hga with h | h
      · exact h
      · exact (hne a ha h).elim
    intro y hy
    by_contra! hgy
    have hz : 0 ∈ g '' I := hI.intermediate_value ha hy hg ⟨hneg.le, hgy⟩
    obtain ⟨z, hz, he⟩ := hz
    exact hne z hz he

theorem regular_implicit_monotone (Q : Bivariate) (f : ℝ → ℝ) (a b : ℝ)
    (hf : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hcurve : ∀ x ∈ Set.Ioo a b, peval Q x (f x) = 0)
    (hQx : ∀ x ∈ Set.Ioo a b, peval (partialX Q) x (f x) ≠ 0)
    (hQy : ∀ x ∈ Set.Ioo a b, peval (partialY Q) x (f x) ≠ 0) :
    MonotoneOn f (Set.Ioo a b) ∨ AntitoneOn f (Set.Ioo a b) := by
  have hd : DifferentiableOn ℝ f (Set.Ioo a b) := hf.differentiableOn (by norm_num)
  have hc : ContDiffOn ℝ 1 (deriv f) (Set.Ioo a b) := hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hne : ∀ x ∈ Set.Ioo a b, deriv f x ≠ 0 := by
    intro x hx
    rw [implicit_first_derivative Q f isOpen_Ioo hd hcurve hx (hQy x hx)]
    exact div_ne_zero (neg_ne_zero.mpr (hQx x hx)) (hQy x hx)
  rcases continuous_nonzero_fixed_sign isPreconnected_Ioo hc.continuousOn hne with hp | hn
  · left
    exact monotoneOn_of_deriv_nonneg (convex_Ioo a b) hf.continuousOn
      (hd.mono interior_subset) (fun x hx => (hp x (interior_subset hx)).le)
  · right
    exact antitoneOn_of_deriv_nonpos (convex_Ioo a b) hf.continuousOn
      (hd.mono interior_subset) (fun x hx => (hn x (interior_subset hx)).le)

theorem regular_implicit_convex_or_concave (Q : Bivariate) (f : ℝ → ℝ) (a b : ℝ)
    (hf : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hcurve : ∀ x ∈ Set.Ioo a b, peval Q x (f x) = 0)
    (hQy : ∀ x ∈ Set.Ioo a b, peval (partialY Q) x (f x) ≠ 0)
    (hInf : ∀ x ∈ Set.Ioo a b, peval (inflectionPolynomial Q) x (f x) ≠ 0) :
    StrictConvexOn ℝ (Set.Ioo a b) f ∨ StrictConcaveOn ℝ (Set.Ioo a b) f := by
  have hc1 : ContDiffOn ℝ 1 (deriv f) (Set.Ioo a b) := hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hc2 : ContDiffOn ℝ 0 (deriv (deriv f)) (Set.Ioo a b) :=
    hc1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hne : ∀ x ∈ Set.Ioo a b, deriv (deriv f) x ≠ 0 := by
    intro x hx
    exact (curvature_ne_zero_iff Q f isOpen_Ioo hf hcurve hx (hQy x hx)).mpr (hInf x hx)
  rcases continuous_nonzero_fixed_sign isPreconnected_Ioo hc2.continuousOn hne with hp | hn
  · left
    apply strictConvexOn_of_deriv2_pos (convex_Ioo a b) hf.continuousOn
    intro x hx
    exact hp x (interior_subset hx)
  · right
    apply strictConcaveOn_of_deriv2_neg (convex_Ioo a b) hf.continuousOn
    intro x hx
    exact hn x (interior_subset hx)

theorem regular_implicit_arc_lattice_bound (Q : Bivariate) (f : ℝ → ℝ) (a b S : ℝ)
    (hS : 0 ≤ S) (hf : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hcurve : ∀ x ∈ Set.Ioo a b, peval Q x (f x) = 0)
    (hQx : ∀ x ∈ Set.Ioo a b, peval (partialX Q) x (f x) ≠ 0)
    (hQy : ∀ x ∈ Set.Ioo a b, peval (partialY Q) x (f x) ≠ 0)
    (hInf : ∀ x ∈ Set.Ioo a b, peval (inflectionPolynomial Q) x (f x) ≠ 0) :
    ((ErdosConvexGraph.graphLatticePoints (Set.Ioo a b) f S).card : ℝ) ≤
      12*(1+S^((2 : ℝ)/3)) :=
  ErdosConvexGraph.open_graph_arc_bound a b f S hS
    (regular_implicit_convex_or_concave Q f a b hf hcurve hQy hInf)
    (regular_implicit_monotone Q f a b hf hcurve hQx hQy)

end ErdosImplicitCurvature

end J970

end OAI
end U12_2

section U12_3
namespace OAI

namespace J970

section

namespace ErdosRandomVariance
open scoped Classical

noncomputable def sieveProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-(1 : ℝ)/p)
noncomputable def pairKernel (P : Finset ℕ) (i j : ℕ) : ℝ :=
  ∏ p ∈ P, (((1 : ℝ)/p)*congruenceIndicator p i j+(1-2/(p : ℝ)))
noncomputable def pairCoefficient (P S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (1 : ℝ)/p)*(∏ p ∈ P \ S, (1-2/(p : ℝ)))

theorem prime_indicator_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (i j : ℕ) :
    (∏ p ∈ P, congruenceIndicator p i j) = congruenceIndicator (∏ p ∈ P,p) i j := by
  by_cases h : Nat.ModEq (∏ p ∈ P,p) i j
  · have hh := (ErdosInverseHits.modEq_prime_product_iff P hP i j).mp h
    rw [show congruenceIndicator (∏ p ∈ P,p) i j = 1 by simp [congruenceIndicator,h]]
    apply Finset.prod_eq_one
    intro p hp
    simp [congruenceIndicator,hh p hp]
  · have hn : ¬∀ p ∈ P, Nat.ModEq p i j :=
      fun hh => h ((ErdosInverseHits.modEq_prime_product_iff P hP i j).mpr hh)
    push Not at hn
    obtain ⟨p,hp,hn⟩ := hn
    rw [show congruenceIndicator (∏ p ∈ P,p) i j = 0 by simp [congruenceIndicator,h]]
    apply Finset.prod_eq_zero hp
    simp [congruenceIndicator,hn]

theorem pairCoefficient_nonneg (P S : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) :
    0 ≤ pairCoefficient P S := by
  unfold pairCoefficient
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p _ => by positivity)
  · apply Finset.prod_nonneg
    intro p hp
    have hh := hP p (Finset.mem_sdiff.mp hp).1
    apply sub_nonneg.mpr
    exact (div_le_one (show (0 : ℝ) < p by exact_mod_cast hh.pos)).mpr (by exact_mod_cast hh.two_le)

theorem pairKernel_expansion (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (i j : ℕ) :
    pairKernel P i j = ∑ S ∈ P.powerset,
      pairCoefficient P S*congruenceIndicator (∏ p ∈ S,p) i j := by
  rw [pairKernel, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S hS
  have hpS : ∀ p ∈ S,p.Prime := fun p hp => hP p ((Finset.mem_powerset.mp hS) hp)
  rw [Finset.prod_mul_distrib, prime_indicator_product S hpS]
  unfold pairCoefficient
  ring

theorem pairCoefficient_sum (P : Finset ℕ) :
    (∑ S ∈ P.powerset, pairCoefficient P S) = sieveProduct P := by
  unfold pairCoefficient sieveProduct
  rw [← Finset.prod_add]
  apply Finset.prod_congr rfl
  intro p _
  ring

theorem pairCoefficient_div_product (P S : Finset ℕ) :
    pairCoefficient P S/((∏ p ∈ S,p : ℕ) : ℝ) =
      (∏ p ∈ S, ((1 : ℝ)/p)^2)*(∏ p ∈ P \ S, (1-2/(p : ℝ))) := by
  unfold pairCoefficient
  rw [Nat.cast_prod]
  calc
    _ = ((∏ p ∈ S,(1 : ℝ)/p)/(∏ p ∈ S,(p : ℝ)))*(∏ p ∈ P \ S,(1-2/(p : ℝ))) := by ring
    _ = _ := by
      rw [← Finset.prod_div_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro p _
      ring

theorem pairCoefficient_normalized_sum (P : Finset ℕ) :
    (∑ S ∈ P.powerset, pairCoefficient P S/((∏ p ∈ S,p : ℕ) : ℝ)) = (sieveProduct P)^2 := by
  simp only [pairCoefficient_div_product]
  rw [← Finset.prod_add]
  unfold sieveProduct
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  ring

theorem pairKernel_diagonal (P : Finset ℕ) (i : ℕ) : pairKernel P i i = sieveProduct P := by
  unfold pairKernel sieveProduct
  apply Finset.prod_congr rfl
  intro p _
  simp only [congruenceIndicator, Nat.ModEq.refl, ite_true, mul_one]
  ring

theorem pairKernel_parity_zero (P : Finset ℕ) (h2 : 2 ∈ P) (i j : ℕ)
    (hodd : ¬Nat.ModEq 2 i j) : pairKernel P i j = 0 := by
  unfold pairKernel
  apply Finset.prod_eq_zero h2
  norm_num [congruenceIndicator,hodd]

theorem pairKernel_interval_sum (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (J : ℕ) :
    (∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, pairKernel P i j) ≤
      ((J : ℝ)*sieveProduct P)^2+(J : ℝ)*sieveProduct P := by
  have hexpand :
      (∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, pairKernel P i j) =
      ∑ S ∈ P.powerset, pairCoefficient P S*
        (∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, congruenceIndicator (∏ p ∈ S,p) i j) := by
    simp only [pairKernel_expansion P hP]
    have hs (i : ℕ) :
        (∑ j ∈ Finset.range J, ∑ S ∈ P.powerset,
          pairCoefficient P S*congruenceIndicator (∏ p ∈ S,p) i j) =
        ∑ S ∈ P.powerset, ∑ j ∈ Finset.range J,
          pairCoefficient P S*congruenceIndicator (∏ p ∈ S,p) i j := Finset.sum_comm
    simp only [hs]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [hexpand]
  calc
    _ ≤ ∑ S ∈ P.powerset, pairCoefficient P S*((J : ℝ)^2/((∏ p ∈ S,p : ℕ) : ℝ)+J) := by
      apply Finset.sum_le_sum
      intro S hS
      have hprod : 0 < ∏ p ∈ S,p := Finset.prod_pos
        (fun p hp => (hP p ((Finset.mem_powerset.mp hS) hp)).pos)
      exact mul_le_mul_of_nonneg_left (interval_pair_congruence_bound J _ hprod) (pairCoefficient_nonneg P S hP)
    _ = (J : ℝ)^2*(∑ S ∈ P.powerset,pairCoefficient P S/((∏ p ∈ S,p : ℕ) : ℝ))+
        (J : ℝ)*(∑ S ∈ P.powerset,pairCoefficient P S) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro S _
      ring
    _ = _ := by rw [pairCoefficient_normalized_sum,pairCoefficient_sum]; ring

end ErdosRandomVariance

end

end J970

end OAI
end U12_3

section U12_4
namespace OAI

namespace J970

section

namespace ErdosCriticalGeometry

theorem irreducible_of_constant_polynomial (p : Polynomial ℂ)
    (hp : Irreducible (Polynomial.C p : Nested ℂ)) : Irreducible p := by
  refine ⟨fun h => hp.not_isUnit (Polynomial.isUnit_C.mpr h), ?_⟩
  intro a b hab
  have h := hp.2 (show Polynomial.C p = Polynomial.C a*Polynomial.C b by rw [hab, map_mul])
  exact h.imp Polynomial.isUnit_C.mp Polynomial.isUnit_C.mp

theorem nonlinear_outer_degree_pos (E : MV ℂ ≃ₐ[ℂ] Nested ℂ) (i : Fin 2)
    (hXi : E (MvPolynomial.X i) = Polynomial.C Polynomial.X)
    (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree) : 0 < (E Q).natDegree := by
  have hC (c : ℂ) : E (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
    simpa using E.commutes c
  have hEQ : Irreducible (E Q) := (MulEquiv.irreducible_iff E.toMulEquiv).mpr hQ
  by_contra! hzero
  have he : E Q = Polynomial.C ((E Q).coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hzero
  have hc : Irreducible ((E Q).coeff 0) := irreducible_of_constant_polynomial _ (he ▸ hEQ)
  have hlin := Polynomial.eq_X_add_C_of_degree_le_one
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ hc).le
  let a : ℂ := ((E Q).coeff 0).coeff 1
  let b : ℂ := ((E Q).coeff 0).coeff 0
  have hQlin : Q = MvPolynomial.C a*MvPolynomial.X i+MvPolynomial.C b := by
    apply E.injective
    rw [map_add, map_mul, hC, hC, hXi, he, hlin]
    simp only [map_add, map_mul, a, b]
  have ht : Q.totalDegree ≤ 1 := by
    rw [hQlin]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · simp
  omega

theorem nonlinear_nestedX_degree_pos (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree) :
    0 < (nestedX ℂ Q).natDegree :=
  nonlinear_outer_degree_pos (nestedX ℂ) 1 (nestedX_X_one ℂ) Q hQ hdeg

theorem nonlinear_nestedY_degree_pos (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree) :
    0 < (nestedY ℂ Q).natDegree :=
  nonlinear_outer_degree_pos (nestedY ℂ) 0 (nestedY_X_zero ℂ) Q hQ hdeg

theorem nonlinear_partial_zero_ne (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree) :
    MvPolynomial.pderiv 0 Q ≠ 0 := by
  intro hz
  have hd := congrArg (nestedX ℂ) hz
  rw [nestedX_partial_zero, map_zero] at hd
  exact (nonlinear_nestedX_degree_pos Q hQ hdeg).ne' (Polynomial.derivative_eq_zero.mp hd)

theorem nonlinear_partial_one_ne (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree) :
    MvPolynomial.pderiv 1 Q ≠ 0 := by
  intro hz
  have hd := congrArg (nestedY ℂ) hz
  rw [nestedY_partial_one, map_zero] at hd
  exact (nonlinear_nestedY_degree_pos Q hQ hdeg).ne' (Polynomial.derivative_eq_zero.mp hd)

theorem nonlinear_partial_not_dvd (Q : MV ℂ) (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree)
    (i : Fin 2) : ¬ Q ∣ MvPolynomial.pderiv i Q := by
  have hn : MvPolynomial.pderiv i Q ≠ 0 := by
    fin_cases i
    · exact nonlinear_partial_zero_ne Q hQ hdeg
    · exact nonlinear_partial_one_ne Q hQ hdeg
  intro hd
  have h1 := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd hn
  have h2 := partial_totalDegree_le ℂ Q i
  omega

end ErdosCriticalGeometry

end

end J970

end OAI
end U12_4

section U12_5
namespace OAI

namespace J970

section

open scoped BigOperators
namespace ErdosDivisorBounds

theorem prime_factor_product (n : ℕ) (hn : n ≠ 0) (eps : ℝ) :
    (∏ p ∈ n.primeFactors, ((p : ℝ)^eps)^(n.factorization p)) = (n : ℝ)^eps := by
  calc
    _ = ∏ p ∈ n.primeFactors, ((p : ℝ)^(n.factorization p))^eps := by
      apply Finset.prod_congr rfl
      intro p _
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg p)]
      congr 1
      ring
    _ = (∏ p ∈ n.primeFactors, (p : ℝ)^(n.factorization p))^eps :=
      Real.finsetProd_rpow _ _ (fun p _ => by positivity) eps
    _ = _ := by
      have h : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ)^(n.factorization p) := by
        exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
      rw [← h]

theorem small_factor_product (s : Finset ℕ) (P : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    (∏ p ∈ s, if p < P then B else 1) ≤ B^P := by
  classical
  have hcard : (s.filter (fun p => p < P)).card ≤ P := by
    calc
      _ ≤ (Finset.range P).card := Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = P := Finset.card_range P
  rw [Finset.prod_ite]
  simpa using pow_le_pow_right₀ hB hcard

theorem divisor_subpower {eps : ℝ} (heps : 0 < eps) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ A*(n : ℝ)^eps := by
  classical
  obtain ⟨B,hB,hsmall⟩ := local_power_bound heps
  obtain ⟨P,hlarge⟩ := large_prime_power_bound heps
  refine ⟨B^P, pow_pos (by linarith) _, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ)+1) := by
    exact_mod_cast Nat.card_divisors hn0
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ)+1 ≤
        (if p < P then B else 1)*((p : ℝ)^eps)^(n.factorization p) := by
    by_cases h : p < P
    · simpa only [h,ite_true] using hsmall p (Nat.prime_of_mem_primeFactors hp).two_le (n.factorization p)
    · simpa only [h,ite_false,one_mul] using hlarge p (by omega) (n.factorization p)
  calc
    _ = _ := hcard
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < P then B else 1)*((p : ℝ)^eps)^(n.factorization p) :=
      Finset.prod_le_prod₀ (fun p _ => by positivity) hlocal
    _ = (∏ p ∈ n.primeFactors, if p < P then B else 1) *
        (∏ p ∈ n.primeFactors, ((p : ℝ)^eps)^(n.factorization p)) := Finset.prod_mul_distrib
    _ ≤ B^P*(∏ p ∈ n.primeFactors, ((p : ℝ)^eps)^(n.factorization p)) :=
      mul_le_mul_of_nonneg_right (small_factor_product _ P hB) (by positivity)
    _ = _ := by rw [prime_factor_product n hn0 eps]

theorem divisor_power_subpower (C : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ)^C ≤ A*(n : ℝ)^eps := by
  let delta : ℝ := eps/((C : ℝ)+1)
  have hden : 0 < (C : ℝ)+1 := by positivity
  have hd : 0 < delta := div_pos heps hden
  obtain ⟨A,hA,hbound⟩ := divisor_subpower hd
  refine ⟨A^C,pow_pos hA _,?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hde : delta*(C : ℝ) ≤ eps := by
    have he : delta*((C : ℝ)+1) = eps := by dsimp [delta]; field_simp
    nlinarith

  calc
    _ ≤ (A*(n : ℝ)^delta)^C := pow_le_pow_left₀ (Nat.cast_nonneg _) (hbound n hn) C
    _ = A^C*(n : ℝ)^(delta*(C : ℝ)) := by
      rw [mul_pow,Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 hde) (pow_nonneg hA.le _)

end ErdosDivisorBounds

end

section

namespace ErdosUniformMobiusRemainder

theorem totient_ratio_le_divisors (H : ℕ) (hH : 1 ≤ H) :
    (H : ℝ)/(H.totient : ℝ) ≤ (H.divisors.card : ℝ) := by
  have hphi : 0 < H.totient := Nat.totient_pos.mpr hH
  have hs : H ≤ H.divisors.card*H.totient := by
    calc
      _ = ∑ d ∈ H.divisors,d.totient := (Nat.sum_totient H).symm
      _ ≤ ∑ _d ∈ H.divisors,H.totient := Finset.sum_le_sum (fun d hd =>
        Nat.le_of_dvd hphi (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
      _ = _ := by simp
  apply (div_le_iff₀ (show (0 : ℝ) < H.totient by exact_mod_cast hphi)).mpr
  exact_mod_cast hs

theorem divisor_totient_quarter : ∃ C : ℝ,0 < C ∧ ∀ H : ℕ,1 ≤ H →
    (H.divisors.card : ℝ)*(H : ℝ)/(H.totient : ℝ) ≤ C*(H : ℝ)^((1 : ℝ)/4) := by
  obtain ⟨C,hC,hb⟩ := ErdosDivisorBounds.divisor_power_subpower 2 (by norm_num : (0 : ℝ) < 1/4)
  refine ⟨C,hC,?_⟩
  intro H hH
  calc
    _ = (H.divisors.card : ℝ)*((H : ℝ)/(H.totient : ℝ)) := by ring
    _ ≤ (H.divisors.card : ℝ)*(H.divisors.card : ℝ) :=
      mul_le_mul_of_nonneg_left (totient_ratio_le_divisors H hH) (Nat.cast_nonneg _)
    _ = (H.divisors.card : ℝ)^2 := by ring
    _ ≤ _ := hb H hH

theorem divisor_totient_length_bound : ∃ C : ℝ,0 < C ∧ ∀ (H : ℕ) (Y : ℝ),
    1 ≤ H → (H : ℝ) ≤ Y →
      (H.divisors.card : ℝ)*(H : ℝ)/(Y*(H.totient : ℝ)) ≤ C/Y^((1 : ℝ)/2) := by
  obtain ⟨C,hC,hb⟩ := divisor_totient_quarter
  refine ⟨C,hC,?_⟩
  intro H Y hH hHY
  have hY1 : 1 ≤ Y := (show (1 : ℝ) ≤ H by exact_mod_cast hH).trans hHY
  have hY : 0 < Y := by linarith
  have hpow : (H : ℝ)^((1 : ℝ)/4) ≤ Y^((1 : ℝ)/2) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hHY (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
  have hroot : 0 < Y^((1 : ℝ)/2) := Real.rpow_pos_of_pos hY _
  have hrootSq : Y^((1 : ℝ)/2)*Y^((1 : ℝ)/2)=Y := by
    rw [← Real.rpow_add hY]
    norm_num
  calc
    _ = ((H.divisors.card : ℝ)*(H : ℝ)/(H.totient : ℝ))/Y := by ring
    _ ≤ (C*(H : ℝ)^((1 : ℝ)/4))/Y := div_le_div_of_nonneg_right (hb H hH) hY.le
    _ ≤ (C*Y^((1 : ℝ)/2))/Y := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hY.le
    _ = _ := by
      apply (div_eq_div_iff hY.ne' hroot.ne').mpr
      rw [mul_assoc,hrootSq]

end ErdosUniformMobiusRemainder

end

section

namespace ErdosHyperbolaWeighted

theorem divisor_log_square_subpower (C : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 1 ≤ N →
      (N.divisors.card : ℝ)^C*(Real.log (2*(N : ℝ)))^2 ≤ A*(N : ℝ)^eps := by
  let alpha := eps/2
  let beta := eps/4
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have hb : 0 < beta := by dsimp [beta]; positivity
  obtain ⟨A, hA, hdiv⟩ := ErdosDivisorBounds.divisor_power_subpower C ha
  let L := (2 : ℝ)^beta/beta
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨A*L^2, by positivity, ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 0 ≤ Real.log (2*(N : ℝ)) := Real.log_nonneg (by linarith)
  have hlogbound : (Real.log (2*(N : ℝ)))^2 ≤ L^2*(N : ℝ)^(beta*2) := by
    calc
      _ ≤ (L*(N : ℝ)^beta)^2 := pow_le_pow_left₀ hlog (log_two_mul_le_power hb hNpos) 2
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
        norm_num
  calc
    _ ≤ (A*(N : ℝ)^alpha)*(L^2*(N : ℝ)^(beta*2)) :=
      mul_le_mul (hdiv N hN) hlogbound (sq_nonneg _) (by positivity)
    _ = A*L^2*(N : ℝ)^eps := by
      have he : alpha+beta*2 = eps := by dsimp [alpha,beta]; ring
      rw [← he, Real.rpow_add hNpos]
      ring

end ErdosHyperbolaWeighted

end

end J970

end OAI
end U12_5

section U12_6
namespace OAI

open scoped BigOperators

namespace TwoPointCorrelations

noncomputable def localComponent (f : ℕ → ℂ) (B C : ℕ → ℕ → ℂ)
    (P E : Finset ℕ) : ℕ → ℂ :=
  fromPrimePowers (fun p k => if p ∈ P then if p ∈ E then C p k else B p k else f (p ^ k))

theorem localComponent_multiplicative (f : ℕ → ℂ) (B C : ℕ → ℕ → ℂ)
    (P E : Finset ℕ) : Multiplicative (localComponent f B C P E) :=
  fromPrimePowers_multiplicative _

theorem localComponent_oneBounded (f : ℕ → ℂ) (B C : ℕ → ℕ → ℂ)
    (P E : Finset ℕ) (hf : OneBounded f)
    (hB : ∀ p k, p ∈ P → 0 < k → ‖B p k‖ ≤ 1)
    (hC : ∀ p k, p ∈ P → 0 < k → ‖C p k‖ ≤ 1) :
    OneBounded (localComponent f B C P E) := by
  apply fromPrimePowers_oneBounded
  intro p k hp hk
  split_ifs with hpP hpE
  · exact hC p k hpP hk
  · exact hB p k hpP hk
  · exact hf _ (pow_pos hp.pos _)

theorem localComponent_prime (f : ℕ → ℂ) (B C : ℕ → ℕ → ℂ)
    (P E : Finset ℕ) {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) :
    localComponent f B C P E p = f p := by
  simp [localComponent, fromPrimePowers_prime _ hp, hpP]

theorem fromPrimePowers_split (F : ℕ → ℕ → ℂ) (P : Finset ℕ)
    (hF : ∀ p, F p 0 = 1) (n : ℕ) :
    fromPrimePowers F n =
      (∏ p ∈ P, F p (n.factorization p)) *
        ∏ p ∈ n.primeFactors \ P, F p (n.factorization p) := by
  unfold fromPrimePowers
  rw [Finsupp.prod_of_support_subset _ (s := P ∪ n.primeFactors)
    (by simp) F (fun p _ => hF p)]
  rw [← Finset.union_sdiff_self_eq_union (s := P) (t := n.primeFactors),
    Finset.prod_union disjoint_sdiff_self_left.symm]

theorem localComponent_split (f : ℕ → ℂ) (B C : ℕ → ℕ → ℂ)
    (P E : Finset ℕ) (hE : E ⊆ P) (hf : f 1 = 1)
    (hB : ∀ p, B p 0 = 1) (hC : ∀ p, C p 0 = 1) (n : ℕ) :
    localComponent f B C P E n =
      ((∏ p ∈ P \ E, B p (n.factorization p)) * ∏ p ∈ E, C p (n.factorization p)) *
        ∏ p ∈ n.primeFactors \ P, f (p ^ n.factorization p) := by
  unfold localComponent
  rw [fromPrimePowers_split _ P (by intro p; simp [hB, hC, hf])]
  congr 1
  · rw [← Finset.sdiff_union_of_subset hE, Finset.prod_union Finset.sdiff_disjoint]
    congr 1
    · simp only [Finset.union_sdiff_cancel_right (Finset.sdiff_disjoint)]
      apply Finset.prod_congr rfl
      intro p hp
      have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
      have hpE : p ∉ E := (Finset.mem_sdiff.mp hp).2
      simp [hpP, hpE]
    · apply Finset.prod_congr rfl
      intro p hp
      simp [hp, hE hp]
  · apply Finset.prod_congr rfl
    intro p hp
    simp [(Finset.mem_sdiff.mp hp).2]

theorem local_difference_expansion (f : ℕ → ℂ) (B C : ℕ → ℕ → ℂ)
    (P : Finset ℕ) (hf : f 1 = 1)
    (hB : ∀ p, B p 0 = 1) (hC : ∀ p, C p 0 = 1) (n : ℕ) :
    (∏ p ∈ P, (B p (n.factorization p) - C p (n.factorization p))) *
        (∏ p ∈ n.primeFactors \ P, f (p ^ n.factorization p)) =
      ∑ E ∈ P.powerset, (-1 : ℂ) ^ E.card * localComponent f B C P E n := by
  rw [Finset.prod_sub, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro E hE
  rw [localComponent_split f B C P E (Finset.mem_powerset.mp hE) hf hB hC n]
  ring

theorem localComponent_nonpretentious (f : ℕ → ℂ) (B C : ℕ → ℕ → ℂ)
    (P E : Finset ℕ) (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (hB : ∀ p k, p ∈ P → 0 < k → ‖B p k‖ ≤ 1)
    (hC : ∀ p k, p ∈ P → 0 < k → ‖C p k‖ ≤ 1) :
    UniformlyNonpretentious (localComponent f B C P E) := by
  apply hfnp.finite_prime_change P hf (localComponent_oneBounded f B C P E hf hB hC)
  intro p hp hpP
  exact localComponent_prime f B C P E hp hpP

end TwoPointCorrelations

end OAI
end U12_6

section U12_7
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtCompletePart (f : ℕ → ℂ) : ℕ → ℂ :=
  fromPrimePowers (fun p k => f p ^ k)

noncomputable def mrtCorrectionLocal (f : ℕ → ℂ) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else f (p ^ k) - f p * f (p ^ (k - 1))

noncomputable def mrtCorrection (f : ℕ → ℂ) : ℕ → ℂ :=
  fromPrimePowers (mrtCorrectionLocal f)

lemma fromPrimePowers_prime_pow (F : ℕ → ℕ → ℂ)
    (hF : ∀ p, F p 0 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fromPrimePowers F (p ^ k) = F p k := by
  unfold fromPrimePowers
  rw [hp.factorization_pow]
  exact Finsupp.prod_single_index (hF p)

lemma mrtCompletePart_prime_pow (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mrtCompletePart f (p ^ k) = f p ^ k :=
  fromPrimePowers_prime_pow _ (fun _ => pow_zero _) hp k

lemma mrtCompletePart_mul (f : ℕ → ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    mrtCompletePart f (m * n) = mrtCompletePart f m * mrtCompletePart f n := by
  unfold mrtCompletePart fromPrimePowers
  rw [Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma mrtCompletePart_oneBounded (f : ℕ → ℂ) (hf : OneBounded f) :
    OneBounded (mrtCompletePart f) := by
  apply fromPrimePowers_oneBounded
  intro p k hp _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hf p hp.pos)

@[simp] lemma mrtCorrectionLocal_zero (f : ℕ → ℂ) (p : ℕ) :
    mrtCorrectionLocal f p 0 = 1 := by
  simp [mrtCorrectionLocal]

@[simp] lemma mrtCorrectionLocal_one (f : ℕ → ℂ) (h1 : f 1 = 1) (p : ℕ) :
    mrtCorrectionLocal f p 1 = 0 := by
  simp [mrtCorrectionLocal, h1]

lemma mrtCorrectionLocal_succ (f : ℕ → ℂ) (p k : ℕ) :
    mrtCorrectionLocal f p (k + 1) = f (p ^ (k + 1)) - f p * f (p ^ k) := by
  simp [mrtCorrectionLocal]

lemma mrtCorrection_prime_pow (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mrtCorrection f (p ^ k) = mrtCorrectionLocal f p k :=
  fromPrimePowers_prime_pow _ (mrtCorrectionLocal_zero f) hp k

lemma mrtCorrectionLocal_norm_le (f : ℕ → ℂ) (hf : OneBounded f)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ‖mrtCorrectionLocal f p k‖ ≤ 2 := by
  rw [mrtCorrectionLocal, ite_eq_right hk.ne']
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have hpow := hf (p ^ k) (pow_pos hp.pos k)
  have hprev := hf (p ^ (k - 1)) (pow_pos hp.pos (k - 1))
  have hmul := mul_le_mul (hf p hp.pos) hprev (norm_nonneg _) zero_le_one
  nlinarith

lemma mrt_local_convolution (f : ℕ → ℂ) (h1 : f 1 = 1) (p k : ℕ) :
    (∑ i ∈ range (k + 1), f p ^ i * mrtCorrectionLocal f p (k - i)) =
      f (p ^ k) := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_mul, mrtCorrectionLocal_succ,
      Nat.add_sub_add_right, pow_succ']
    simp only [mul_assoc]
    rw [← mul_sum, ih]
    ring

noncomputable def mrtArithmetic (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩

@[simp] lemma mrtArithmetic_apply_pos (f : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    mrtArithmetic f n = f n := ite_eq_right hn.ne'

lemma mrtArithmetic_isMultiplicative (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) : (mrtArithmetic f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [h1], ?_⟩
  intro m n hm hn hcop
  simp only [mrtArithmetic_apply_pos _ (Nat.pos_of_ne_zero hm),
    mrtArithmetic_apply_pos _ (Nat.pos_of_ne_zero hn),
    mrtArithmetic_apply_pos _ (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))]
  exact hf m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hcop

theorem mrt_multiplicative_convolution (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) :
    mrtArithmetic (mrtCompletePart f) * mrtArithmetic (mrtCorrection f) =
      mrtArithmetic f := by
  have hc : (mrtArithmetic (mrtCompletePart f)).IsMultiplicative :=
    mrtArithmetic_isMultiplicative _ (fromPrimePowers_multiplicative _) (fromPrimePowers_one _)
  have hh : (mrtArithmetic (mrtCorrection f)).IsMultiplicative :=
    mrtArithmetic_isMultiplicative _ (fromPrimePowers_multiplicative _) (fromPrimePowers_one _)
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hc.mul hh)
    _ (mrtArithmetic_isMultiplicative f hf h1)).mpr
  intro p k hp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun a b => mrtArithmetic (mrtCompletePart f) a * mrtArithmetic (mrtCorrection f) b),
    Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k + 1), f p ^ i * mrtCorrectionLocal f p (k - i) := by
      apply sum_congr rfl
      intro i hi
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      rw [Nat.pow_div hik hp.pos, mrtArithmetic_apply_pos _ (pow_pos hp.pos i),
        mrtArithmetic_apply_pos _ (pow_pos hp.pos (k - i)),
        mrtCompletePart_prime_pow f hp, mrtCorrection_prime_pow f hp]
    _ = _ := by rw [mrt_local_convolution f h1, mrtArithmetic_apply_pos _ (pow_pos hp.pos k)]

theorem mrt_multiplicative_divisor_sum (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) {n : ℕ} (hn : 0 < n) :
    f n = ∑ d ∈ n.divisors, mrtCorrection f d * mrtCompletePart f (n / d) := by
  have he := congrArg (fun a : ArithmeticFunction ℂ => a n)
    (mrt_multiplicative_convolution f hf h1)
  rw [mul_comm, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (mrtCorrection f) a * mrtArithmetic (mrtCompletePart f) b)] at he
  rw [mrtArithmetic_apply_pos _ hn] at he
  rw [← he]
  apply sum_congr rfl
  intro d hd
  rcases Nat.mem_divisors.mp hd with ⟨hdn, hn0⟩
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hquot : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
  rw [mrtArithmetic_apply_pos _ hd0, mrtArithmetic_apply_pos _ hquot]

end TwoPointCorrelations

end OAI
end U12_7

section U12_8
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

def halaszHyperbola (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N).product (Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)

theorem halasz_sum_divisorsAntidiagonal (F : ℕ → ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2) =
      ∑ p ∈ halaszHyperbola N, F p.1 p.2 := by
  rw [sum_sigma' (Icc 1 N) (fun n => n.divisorsAntidiagonal) (fun _ p => F p.1 p.2)]
  apply sum_bij (fun x _ => x.2)
  · intro x hx
    obtain ⟨hn, hp⟩ := mem_sigma.mp hx
    obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hpos : 0 < x.2.1 * x.2.2 := by rw [hmul]; exact (mem_Icc.mp hn).1
    have h₁ : 1 ≤ x.2.1 := Nat.pos_of_mul_pos_right hpos
    have h₂ : 1 ≤ x.2.2 := Nat.pos_of_mul_pos_left hpos
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h₁, ?_⟩, mem_Icc.mpr ⟨h₂, ?_⟩⟩, ?_⟩
    · calc
        _ ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_right _ h₂
        _ = x.1 := hmul
        _ ≤ N := (mem_Icc.mp hn).2
    · calc
        _ ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_left _ h₁
        _ = x.1 := hmul
        _ ≤ N := (mem_Icc.mp hn).2
    · exact hmul ▸ (mem_Icc.mp hn).2
  · intro x hx y hy hxy
    obtain ⟨_, hpx⟩ := mem_sigma.mp hx
    obtain ⟨_, hpy⟩ := mem_sigma.mp hy
    have hxprod := (Nat.mem_divisorsAntidiagonal.mp hpx).1
    have hyprod := (Nat.mem_divisorsAntidiagonal.mp hpy).1
    have hn : x.1 = y.1 := by rw [← hxprod, ← hyprod, hxy]
    cases x
    cases y
    simp_all
  · intro p hp
    obtain ⟨hp, hprod⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    have hpos : 0 < p.1 * p.2 := Nat.mul_pos (mem_Icc.mp h₁).1 (mem_Icc.mp h₂).1
    refine ⟨⟨p.1 * p.2, p⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos, hprod⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hpos⟩⟩, rfl⟩
  · intro x _
    rfl

theorem halasz_logarithmic_sum (f : ℕ → ℂ)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) =
      ∑ p ∈ halaszHyperbola N,
        (ArithmeticFunction.vonMangoldt p.1 : ℂ) * f p.1 * f p.2 := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.vonMangoldt p.1 : ℂ) * f p.1 * f p.2 := by
      apply sum_congr rfl
      intro n _
      rw [Nat.sum_divisorsAntidiagonal (fun a b =>
        (ArithmeticFunction.vonMangoldt a : ℂ) * f a * f b)]
      exact halasz_logarithmic_convolution f hf n
    _ = _ := halasz_sum_divisorsAntidiagonal
      (fun a b => (ArithmeticFunction.vonMangoldt a : ℂ) * f a * f b) N

end TwoPointCorrelations

end OAI
end U12_8

section U12_9
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace FiniteLaw

noncomputable def dependentIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i)) :
    FiniteLaw (∀ i, A i) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg (x i))
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]

lemma dependentIndependent_average_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (f : ∀ i, A i → ℝ) :
    (dependentIndependent μ).average (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).average (f i) := by
  simp only [average, dependentIndependent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm

lemma dependentIndependent_probability_all {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) :
    (dependentIndependent μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  unfold probability
  calc
    _ = (dependentIndependent μ).average
        (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      congr 1
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := dependentIndependent_average_product μ
      (fun i x => if E i x then (1 : ℝ) else 0)

lemma probability_complement {α : Type*} [Fintype α] (μ : FiniteLaw α) (E : α → Prop) :
    μ.probability (fun x => ¬E x) = 1 - μ.probability E := by
  have hsum : μ.probability E + μ.probability (fun x => ¬E x) = 1 := by
    unfold probability average
    rw [← sum_add_distrib]
    calc
      _ = ∑ x, μ.weight x := by
        apply sum_congr rfl
        intro x _
        by_cases hx : E x <;> simp [hx]
      _ = 1 := μ.total
  linarith

lemma dependentIndependent_intersection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) (S : Finset ι) :
    (dependentIndependent μ).probability (eventIntersection (fun i x => E i (x i)) S) =
      ∏ i ∈ S, (μ i).probability (E i) := by
  have he : eventIntersection (fun i (x : ∀ i, A i) => E i (x i)) S =
      (fun (x : ∀ i, A i) => ∀ i, i ∈ S → E i (x i)) := rfl
  rw [he, dependentIndependent_probability_all μ (fun i a => i ∈ S → E i a)]
  have hi (i : ι) : (μ i).probability (fun x => i ∈ S → E i x) =
      if i ∈ S then (μ i).probability (E i) else 1 := by
    by_cases h : i ∈ S
    · simp [h]
    · simp [probability, h]
  simp only [hi]
  simp

lemma dependentIndependent_avoid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) :
    (dependentIndependent μ).probability (avoidsEvents univ (fun i x => E i (x i))) =
      ∏ i, (1 - (μ i).probability (E i)) := by
  have he : avoidsEvents univ (fun i (x : ∀ i, A i) => E i (x i)) =
      (fun (x : ∀ i, A i) => ∀ i, ¬E i (x i)) := by funext x; simp [avoidsEvents]
  rw [he, dependentIndependent_probability_all μ (fun i a => ¬E i a)]
  simp only [probability_complement]

end FiniteLaw

noncomputable def elementarySymmetric {ι : Type*} (P : Finset ι) (a : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, ∏ i ∈ S, a i

lemma independent_intersectionMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) (P : Finset ι) (j : ℕ) :
    eventIntersectionMass (FiniteLaw.dependentIndependent μ) P
      (fun i x => E i (x i)) j = elementarySymmetric P
        (fun i => (μ i).probability (E i)) j := by
  simp only [eventIntersectionMass, elementarySymmetric,
    FiniteLaw.dependentIndependent_intersection]

theorem elementarySymmetric_exp_bound {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (j : ℕ) (t : ℝ) (ht : 0 < t) :
    elementarySymmetric P a j ≤ Real.exp (t * ∑ i ∈ P, a i) / t ^ j := by
  have hm : t ^ j * elementarySymmetric P a j =
      ∑ S ∈ P.powersetCard j, ∏ i ∈ S, t * a i := by
    unfold elementarySymmetric
    rw [mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hS).2]
  have hsub : P.powersetCard j ⊆ P.powerset := by
    intro S hS
    exact mem_powerset.mpr (mem_powersetCard.mp hS).1
  have hb : t ^ j * elementarySymmetric P a j ≤ Real.exp (t * ∑ i ∈ P, a i) := by
    rw [hm]
    calc
      _ ≤ ∑ S ∈ P.powerset, ∏ i ∈ S, t * a i := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro S hS _
        exact prod_nonneg (fun i hi => mul_nonneg ht.le
          (ha i ((mem_powerset.mp hS) hi)))
      _ = ∏ i ∈ P, (1 + t * a i) := (prod_one_add P).symm
      _ ≤ ∏ i ∈ P, Real.exp (t * a i) := by
        apply prod_le_prod₀
        · intro i hi
          exact add_nonneg zero_le_one (mul_nonneg ht.le (ha i hi))
        · intro i _
          linarith [Real.add_one_le_exp (t * a i)]
      _ = Real.exp (∑ i ∈ P, t * a i) := (Real.exp_sum P _).symm
      _ = _ := by rw [mul_sum]
  exact (le_div_iff₀ (pow_pos ht j)).mpr (by simpa [mul_comm] using hb)

lemma elementarySymmetric_two_bound {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (j : ℕ) :
    elementarySymmetric P a j ≤ Real.exp (2 * ∑ i ∈ P, a i) / (2 : ℝ) ^ j :=
  elementarySymmetric_exp_bound P a ha j 2 (by norm_num)

theorem elementarySymmetric_log_tail {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (j : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hmass : (∑ i ∈ P, a i) ≤ 5 * Real.log L)
    (hj : 220 * Real.log L ≤ (j : ℝ)) :
    elementarySymmetric P a j ≤ L ^ (-100 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh
    linarith
  apply (elementarySymmetric_two_bound P a ha j).trans
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num),
    ← Real.exp_sub, Real.rpow_def_of_pos hLp]
  apply Real.exp_le_exp.mpr
  have horder : 110 * Real.log L ≤ (j : ℝ) * Real.log 2 := by
    calc
      _ = (220 * Real.log L) * (1 / 2 : ℝ) := by ring
      _ ≤ (j : ℝ) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hj (by norm_num)
      _ ≤ (j : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)
  nlinarith

theorem finite_independent_sieve_bound {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (actual : FiniteLaw α) (E : ι → α → Prop)
    (laws : ∀ i, FiniteLaw (A i)) (bad : ∀ i, A i → Prop)
    (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ (univ : Finset ι).powerset, S.card ≤ 2 * r →
      |actual.probability (eventIntersection E S) -
        ∏ i ∈ S, (laws i).probability (bad i)| ≤ err S) :
    actual.probability (avoidsEvents univ E) ≤
      (∏ i, (1 - (laws i).probability (bad i))) +
      elementarySymmetric univ (fun i => (laws i).probability (bad i)) (2 * r + 1) +
      sieveIntersectionError univ err (2 * r) := by
  have hh := bonferroni_transfer actual (FiniteLaw.dependentIndependent laws) univ
    E (fun i x => bad i (x i)) r err (fun S hS hcard => by
      rw [FiniteLaw.dependentIndependent_intersection]
      exact herr S hS hcard)
  simpa only [FiniteLaw.dependentIndependent_avoid, independent_intersectionMass] using hh

end TwoPointCorrelations

end OAI
end U12_9

section U12_10
namespace OAI

namespace TwoPointCorrelations

open Finset

noncomputable def uniformAverage {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

@[simp] lemma uniformAverage_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformAverage (fun _ : α => c) = c := by simp [uniformAverage]

lemma uniformAverage_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : uniformAverage (fun x => f (e x)) = uniformAverage f := by
  unfold uniformAverage
  rw [e.sum_comp, Fintype.card_congr e]

lemma uniformAverage_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    uniformAverage (fun x : α × β => f x.1 x.2) =
      uniformAverage (fun x => uniformAverage (f x)) := by
  unfold uniformAverage
  rw [Fintype.sum_prod_type', Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div]
  congr 1
  ring

lemma uniformAverage_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (S : Finset ι)
    (f : (∀ i : S, β i) → ℝ) :
    uniformAverage (fun x : ∀ i, β i => f (fun i : S => x i)) = uniformAverage f := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) β
  calc
    _ = uniformAverage (fun x : (∀ i : S, β i) × (∀ i : {i // i ∉ S}, β i) => f x.1) :=
      uniformAverage_equiv e (fun x => f x.1)
    _ = uniformAverage f := by
      rw [uniformAverage_prod (fun (x : ∀ i : S, β i)
        (_y : ∀ i : {i // i ∉ S}, β i) => f x)]
      simp only [uniformAverage_const]

lemma abs_uniformAverage_le_one {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : |uniformAverage f| ≤ 1 := by
  unfold uniformAverage
  rw [abs_div, show |(Fintype.card α : ℝ)| = (Fintype.card α : ℝ) from
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    |∑ x, f x| / (Fintype.card α : ℝ) ≤
        (∑ x, |f x|) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ (∑ _x : α, (1 : ℝ)) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hf x)) (Nat.cast_nonneg _)
    _ ≤ 1 := by simp [div_self_le_one]

lemma crtJointProbability_expectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, crtJointProbability s hcop A N r * F r) =
      uniformAverage (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) := by
  simp_rw [crtJointProbability_eq_count, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => F (ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))))) N).symm

lemma crtUniform_expectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, crtUniform s r * F r) = uniformAverage F := by
  unfold crtUniform uniformAverage
  rw [← Finset.mul_sum]
  simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  ring

theorem crt_observable_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N)
    (F : (∀ i, ZMod (s i)) → ℝ) (hF : ∀ r, |F r| ≤ 1) :
    |uniformAverage (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) -
      uniformAverage F| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  have h := finite_observable_difference (crtJointProbability s hcop A N) (crtUniform s) F hF
  rw [crtJointProbability_expectation, crtUniform_expectation] at h
  calc
    _ ≤ 2 * finiteTotalVariation (crtJointProbability s hcop A N) (crtUniform s) := h
    _ = 2 * residueTotalVariation A N := by rw [crtJointProbability_totalVariation]
    _ ≤ 2 * ((∏ i, s i : ℕ) / (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (residueTotalVariation_le A N hN) (by norm_num)
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U12_10

section U12_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma finiteTotalVariation_product {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ ν₁ : FiniteLaw α) (μ₂ ν₂ : FiniteLaw β) :
    finiteTotalVariation (μ₁.product μ₂).weight (ν₁.product ν₂).weight ≤
      finiteTotalVariation μ₁.weight ν₁.weight + finiteTotalVariation μ₂.weight ν₂.weight := by
  have hpoint (x : α) (y : β) :
      |μ₁.weight x * μ₂.weight y - ν₁.weight x * ν₂.weight y| ≤
        |μ₁.weight x - ν₁.weight x| * μ₂.weight y +
          ν₁.weight x * |μ₂.weight y - ν₂.weight y| := by
    calc
      _ = |(μ₁.weight x - ν₁.weight x) * μ₂.weight y +
          ν₁.weight x * (μ₂.weight y - ν₂.weight y)| := by congr 1; ring
      _ ≤ |(μ₁.weight x - ν₁.weight x) * μ₂.weight y| +
          |ν₁.weight x * (μ₂.weight y - ν₂.weight y)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (μ₂.nonneg y),
        abs_of_nonneg (ν₁.nonneg x)]
  have hsum := sum_le_sum (fun x (_ : x ∈ (univ : Finset α)) =>
    sum_le_sum (fun y (_ : y ∈ (univ : Finset β)) => hpoint x y))
  have heq : (∑ x : α, ∑ y : β,
      (|μ₁.weight x - ν₁.weight x| * μ₂.weight y +
        ν₁.weight x * |μ₂.weight y - ν₂.weight y|)) =
      (∑ x, |μ₁.weight x - ν₁.weight x|) +
        ∑ y, |μ₂.weight y - ν₂.weight y| := by
    simp only [sum_add_distrib, ← mul_sum, μ₂.total, mul_one]
    rw [← sum_mul, ν₁.total, one_mul]
  rw [heq] at hsum
  unfold finiteTotalVariation
  simp only [FiniteLaw.product, Fintype.sum_prod_type]
  exact (div_le_div_of_nonneg_right hsum (by norm_num)).trans_eq (add_div _ _ 2)

noncomputable def uniformZModLaw (D : ℕ) [NeZero D] : FiniteLaw (ZMod D) where
  weight _ := 1 / D
  nonneg _ := by positivity
  total := by simp [ZMod.card, nsmul_eq_mul, NeZero.ne D]

noncomputable def intervalResidueLaw {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) : FiniteLaw (ZMod D) where
  weight := residueProbability A N
  nonneg _ := by unfold residueProbability; positivity
  total := residueProbability_sum A N hN

lemma intervalResidueLaw_totalVariation {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) :
    finiteTotalVariation (intervalResidueLaw A N hN).weight (uniformZModLaw D).weight ≤
      (D : ℝ) / (2 * N) :=
  residueTotalVariation_le A N hN

lemma intervalResidueLaw_average {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (intervalResidueLaw A N hN).average f =
      (∑ j ∈ range N, f (A + (j : ZMod D))) / N := by
  unfold FiniteLaw.average intervalResidueLaw residueProbability residueCount
  simp only [div_mul_eq_mul_div, ← sum_div, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul, one_mul, zero_mul]
  simp

noncomputable def residueCubeLaw {D : ℕ} [NeZero D]
    (A : ZMod D × ZMod D × ZMod D) (N : ℕ) (hN : 0 < N) :
    FiniteLaw (ZMod D × ZMod D × ZMod D) :=
  (intervalResidueLaw A.1 N hN).product
    ((intervalResidueLaw A.2.1 N hN).product (intervalResidueLaw A.2.2 N hN))

noncomputable def uniformResidueCubeLaw (D : ℕ) [NeZero D] :
    FiniteLaw (ZMod D × ZMod D × ZMod D) :=
  (uniformZModLaw D).product ((uniformZModLaw D).product (uniformZModLaw D))

theorem residueCube_totalVariation {D : ℕ} [NeZero D]
    (A : ZMod D × ZMod D × ZMod D) (N : ℕ) (hN : 0 < N) :
    finiteTotalVariation (residueCubeLaw A N hN).weight (uniformResidueCubeLaw D).weight ≤
      3 * D / (2 * (N : ℝ)) := by
  have h₁ := intervalResidueLaw_totalVariation A.1 N hN
  have h₂ := intervalResidueLaw_totalVariation A.2.1 N hN
  have h₃ := intervalResidueLaw_totalVariation A.2.2 N hN
  have h₂₃ := finiteTotalVariation_product
    (intervalResidueLaw A.2.1 N hN) (uniformZModLaw D)
    (intervalResidueLaw A.2.2 N hN) (uniformZModLaw D)
  have h₁₂₃ := finiteTotalVariation_product
    (intervalResidueLaw A.1 N hN) (uniformZModLaw D)
    ((intervalResidueLaw A.2.1 N hN).product (intervalResidueLaw A.2.2 N hN))
    ((uniformZModLaw D).product (uniformZModLaw D))
  change finiteTotalVariation
    ((intervalResidueLaw A.1 N hN).product
      ((intervalResidueLaw A.2.1 N hN).product (intervalResidueLaw A.2.2 N hN))).weight
    ((uniformZModLaw D).product ((uniformZModLaw D).product (uniformZModLaw D))).weight ≤ _
  calc
    _ ≤ 3 * ((D : ℝ) / (2 * N)) := by linarith
    _ = _ := by ring

theorem residueCube_probability_discrepancy {D : ℕ} [NeZero D]
    (A : ZMod D × ZMod D × ZMod D) (N : ℕ) (hN : 0 < N)
    (E : (ZMod D × ZMod D × ZMod D) → Prop) :
    |(residueCubeLaw A N hN).probability E - (uniformResidueCubeLaw D).probability E| ≤
      3 * D / (N : ℝ) := by
  have hb := finite_observable_difference (residueCubeLaw A N hN).weight
    (uniformResidueCubeLaw D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv := residueCube_totalVariation A N hN
  change |(residueCubeLaw A N hN).probability E -
    (uniformResidueCubeLaw D).probability E| ≤ _ at hb
  calc
    _ ≤ 2 * finiteTotalVariation (residueCubeLaw A N hN).weight
        (uniformResidueCubeLaw D).weight := hb
    _ ≤ 2 * (3 * D / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U12_11

section U12_12
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def multiplicativeExtractionGap (f g : ℕ → ℂ) (u d n : ℕ) : ℂ :=
  f (u * n) * g (u * (n + d)) - f u * g u * f n * g (n + d)

lemma multiplicativeExtractionGap_eq_zero {f g : ℕ → ℂ}
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (u d n : ℕ) (hu : 0 < u) (hn : 0 < n)
    (hcop : u.Coprime (n * (n + d))) :
    multiplicativeExtractionGap f g u d n = 0 := by
  obtain ⟨h₁, h₂⟩ := Nat.coprime_mul_iff_right.mp hcop
  unfold multiplicativeExtractionGap
  rw [hfm u n hu hn h₁, hgm u (n + d) hu (by omega) h₂]
  ring

lemma norm_multiplicativeExtractionGap_le {f g : ℕ → ℂ}
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (hf : OneBounded f) (hg : OneBounded g)
    (u d n : ℕ) (hu : 0 < u) (hn : 0 < n) :
    ‖multiplicativeExtractionGap f g u d n‖ ≤
      2 * (if ¬u.Coprime (n * (n + d)) then (1 : ℝ) else 0) := by
  by_cases hcop : u.Coprime (n * (n + d))
  · rw [multiplicativeExtractionGap_eq_zero hfm hgm u d n hu hn hcop]
    simp [hcop]
  · simp only [hcop, not_false_eq_true, ite_true, mul_one]
    have hn' : 0 < n + d := by omega
    have h₁ : ‖f (u * n) * g (u * (n + d))‖ ≤ 1 := by
      rw [norm_mul]
      calc
        _ ≤ (1 : ℝ) * 1 := mul_le_mul (hf _ (Nat.mul_pos hu hn))
          (hg _ (Nat.mul_pos hu hn')) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h₂ : ‖f u * g u * f n * g (n + d)‖ ≤ 1 := by
      simp only [norm_mul]
      calc
        _ ≤ ((1 : ℝ) * 1) * 1 * 1 := by gcongr <;> first | exact hf _ hu | exact hg _ hu | exact hf _ hn | exact hg _ hn'
        _ = _ := by norm_num
    exact (norm_sub_le _ _).trans (by linarith)

theorem multiplicativeExtraction_sum_bound {f g : ℕ → ℂ}
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (hf : OneBounded f) (hg : OneBounded g)
    (u d Y : ℕ) (hu : 0 < u) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcover : ∀ p, Nat.Prime p → p ∣ u → p ∈ P) :
    ‖positivePrefix (multiplicativeExtractionGap f g u d) Y‖ ≤
      4 * (Y : ℝ) * (∑ p ∈ P, 1 / (p : ℝ)) + 4 * P.card := by
  have hb : ‖positivePrefix (multiplicativeExtractionGap f g u d) Y‖ ≤
      2 * (coprimeExceptionCount u d Y : ℝ) := by
    unfold positivePrefix
    calc
      _ ≤ ∑ v ∈ range Y, ‖multiplicativeExtractionGap f g u d (v + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ range Y,
          2 * (if ¬u.Coprime ((v + 1) * (v + 1 + d)) then (1 : ℝ) else 0) := by
        apply sum_le_sum
        intro v _
        exact norm_multiplicativeExtractionGap_le hfm hgm hf hg u d (v + 1) hu (by omega)
      _ = _ := by simp [coprimeExceptionCount, mul_sum]
  have hc := coprimeExceptionCount_bound u d Y P hP hcover
  nlinarith only [hb, hc]

theorem weightedMultiplicativeExtraction_sum_bound {f g : ℕ → ℂ}
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (hf : OneBounded f) (hg : OneBounded g)
    (u d Y : ℕ) (hu : 0 < u) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcover : ∀ p, Nat.Prime p → p ∣ u → p ∈ P)
    (q : ℕ → ℂ) (K : ℝ) (hK : 0 ≤ K) (hq : ∀ n, 0 < n → ‖q n‖ ≤ K) :
    ‖positivePrefix (fun n => q n * multiplicativeExtractionGap f g u d n) Y‖ ≤
      K * (4 * (Y : ℝ) * (∑ p ∈ P, 1 / (p : ℝ)) + 4 * P.card) := by
  have hb : ‖positivePrefix (fun n => q n * multiplicativeExtractionGap f g u d n) Y‖ ≤
      (K * 2) * (coprimeExceptionCount u d Y : ℝ) := by
    unfold positivePrefix
    calc
      _ ≤ ∑ v ∈ range Y, ‖q (v + 1) * multiplicativeExtractionGap f g u d (v + 1)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ v ∈ range Y,
          K * (2 * (if ¬u.Coprime ((v + 1) * (v + 1 + d)) then (1 : ℝ) else 0)) := by
        apply sum_le_sum
        intro v _
        rw [norm_mul]
        exact mul_le_mul (hq (v + 1) (by omega))
          (norm_multiplicativeExtractionGap_le hfm hgm hf hg u d (v + 1) hu (by omega))
          (norm_nonneg _) hK
      _ = _ := by simp [coprimeExceptionCount, mul_sum]
  have hc := mul_le_mul_of_nonneg_left (coprimeExceptionCount_bound u d Y P hP hcover) (by positivity : 0 ≤ K * 2)
  nlinarith only [hb, hc]

theorem finiteShift_extraction_sum_bound {ι : Type*} {f g : ℕ → ℂ}
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (hf : OneBounded f) (hg : OneBounded g)
    (u Y : ℕ) (hu : 0 < u) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcover : ∀ p, Nat.Prime p → p ∣ u → p ∈ P)
    (S : Finset ι) (a : ι → ℂ) (d : ι → ℕ) (q : ι → ℕ → ℂ)
    (K : ℝ) (hK : 0 ≤ K) (hq : ∀ i ∈ S, ∀ n, 0 < n → ‖q i n‖ ≤ K) :
    ‖∑ i ∈ S, a i * positivePrefix (fun n => q i n * multiplicativeExtractionGap f g u (d i) n) Y‖ ≤
      (∑ i ∈ S, ‖a i‖) *
        (K * (4 * (Y : ℝ) * (∑ p ∈ P, 1 / (p : ℝ)) + 4 * P.card)) := by
  calc
    _ ≤ ∑ i ∈ S, ‖a i * positivePrefix
        (fun n => q i n * multiplicativeExtractionGap f g u (d i) n) Y‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, ‖a i‖ *
        (K * (4 * (Y : ℝ) * (∑ p ∈ P, 1 / (p : ℝ)) + 4 * P.card)) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (weightedMultiplicativeExtraction_sum_bound hfm hgm hf hg u (d i) Y hu P hP hcover
          (q i) K hK (hq i hi)) (norm_nonneg _)
    _ = _ := (sum_mul _ _ _).symm

theorem multiplicativeExtraction_average_bound {f g : ℕ → ℂ}
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (hf : OneBounded f) (hg : OneBounded g)
    (u d Y : ℕ) (hu : 0 < u) (hY : 0 < Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcover : ∀ p, Nat.Prime p → p ∣ u → p ∈ P) :
    ‖positivePrefix (multiplicativeExtractionGap f g u d) Y / (Y : ℂ)‖ ≤
      4 * (∑ p ∈ P, 1 / (p : ℝ)) + 4 * P.card / (Y : ℝ) := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hY').mpr
  calc
    _ ≤ 4 * (Y : ℝ) * (∑ p ∈ P, 1 / (p : ℝ)) + 4 * P.card :=
      multiplicativeExtraction_sum_bound hfm hgm hf hg u d Y hu P hP hcover
    _ = _ := by field_simp

lemma primeReciprocalSum_le_card_div (P : Finset ℕ) (P₀ : ℝ) (hP₀ : 0 < P₀)
    (hlarge : ∀ p ∈ P, P₀ ≤ (p : ℝ)) :
    (∑ p ∈ P, 1 / (p : ℝ)) ≤ P.card / P₀ := by
  calc
    _ ≤ ∑ _p ∈ P, 1 / P₀ := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hP₀ (hlarge p hp)
    _ = _ := by simp [div_eq_mul_inv]

theorem multiplicativeExtraction_rough_bound {f g : ℕ → ℂ}
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (hf : OneBounded f) (hg : OneBounded g)
    (u d Y : ℕ) (hu : 0 < u) (hY : 0 < Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcover : ∀ p, Nat.Prime p → p ∣ u → p ∈ P)
    (P₀ : ℝ) (hP₀ : 0 < P₀) (hlarge : ∀ p ∈ P, P₀ ≤ (p : ℝ)) :
    ‖positivePrefix (multiplicativeExtractionGap f g u d) Y / (Y : ℂ)‖ ≤
      4 * (P.card : ℝ) / P₀ + 4 * P.card / (Y : ℝ) := by
  have hb := multiplicativeExtraction_average_bound hfm hgm hf hg u d Y hu hY P hP hcover
  have hs := primeReciprocalSum_le_card_div P P₀ hP₀ hlarge
  calc
    _ ≤ 4 * ((P.card : ℝ) / P₀) + 4 * P.card / (Y : ℝ) :=
      hb.trans (add_le_add
        (mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 4 by norm_num))
        (le_refl (4 * P.card / (Y : ℝ))))
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U12_12

section U12_13
namespace OAI

namespace TwoPointCorrelations

lemma halasz_weak_strip_cost {δ L : ℝ} (hδ : 0≤δ) (hL : 0<L)
    (hδhi : δ≤4*L^(-(2/3:ℝ))) :
    δ^(3/2:ℝ)*L≤(4:ℝ)^(3/2:ℝ) := by
  calc
    _ ≤ (4*L^(-(2/3:ℝ)))^(3/2:ℝ)*L := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hδ hδhi (by norm_num)) hL.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL.le _),
        ← Real.rpow_mul hL.le]
      norm_num only [show (-(2/3:ℝ))*(3/2)=-1 by norm_num,Real.rpow_neg_one]
      field_simp

lemma halasz_dyadic_log (k : ℕ) : Real.log ((2^k:ℕ):ℝ)=(k:ℝ)*Real.log 2 := by
  push_cast
  rw [Real.log_pow]

lemma halasz_dyadic_size {k : ℕ} (hk : 3≤k) :
    1≤Real.log ((2^k:ℕ):ℝ) ∧
      ((2^k:ℕ):ℝ)^(2/3:ℝ)≤((2^k:ℕ):ℝ)/2 := by
  have hkR : (3:ℝ)≤k := by exact_mod_cast hk
  have hlog2 : (1/2:ℝ)≤Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    exact hh
  refine ⟨?_,?_⟩
  · rw [halasz_dyadic_log]
    nlinarith
  · have hp : ((2^k:ℕ):ℝ)=(2:ℝ)^(k:ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    rw [hp,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    have he : (k:ℝ)*(2/3)≤(k:ℝ)-1 := by linarith
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he
    simpa only [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one] using hh

end TwoPointCorrelations

end OAI
end U12_13

section U12_14
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped ComplexConjugate

noncomputable def halaszVinogradovPolynomial (k N : ℕ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∑ n : Fin N, halaszVinogradovCharacter
    (fun j => (((n.val+1)^(j.val+1):ℕ):ℤ)) α

def halaszVinogradovFrequency {s N : ℕ} (k : ℕ) (x : Fin s → Fin N) : Fin k → ℤ :=
  fun j => ∑ i, (((x i).val+1)^(j.val+1):ℕ)

lemma halasz_vinogradov_character_sum {s k : ℕ} (S : Finset (Fin s))
    (m : Fin s → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovCharacter (∑ i ∈ S, m i) α =
      ∏ i ∈ S, halaszVinogradovCharacter (m i) α := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [halaszVinogradovCharacter]
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,halasz_vinogradov_character_add,ih]

lemma halasz_vinogradov_power_expand (s k N : ℕ) (α : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovPolynomial k N α ^ s =
      ∑ x : Fin s → Fin N, halaszVinogradovCharacter (halaszVinogradovFrequency k x) α := by
  classical
  rw [halaszVinogradovPolynomial,Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  rw [← halasz_vinogradov_character_sum]
  congr 1
  ext j
  simp [halaszVinogradovFrequency]

lemma halasz_vinogradov_frequency_eq {s k N : ℕ} (x y : Fin s → Fin N) :
    halaszVinogradovFrequency k x = halaszVinogradovFrequency k y ↔
      y ∈ halaszVinogradovFiber x k := by
  classical
  constructor
  · intro h
    apply mem_halaszVinogradovFiber.mpr
    intro j hj
    have hj1 := (mem_Icc.mp hj).1
    have hjk := (mem_Icc.mp hj).2
    have hq := congrFun h (⟨j-1,by omega⟩ : Fin k)
    simp only [halaszVinogradovFrequency,Nat.sub_add_cancel hj1] at hq
    exact_mod_cast hq
  · intro h
    funext j
    have hj : j.val+1 ∈ Icc 1 k := mem_Icc.mpr ⟨by omega,by omega⟩
    have hq := (mem_halaszVinogradovFiber.mp h) (j.val+1) hj
    dsimp only [halaszVinogradovFrequency]
    exact_mod_cast hq

theorem halasz_vinogradov_moment (s k N : ℕ) :
    (∫ α, (halaszVinogradovPolynomial k N α)^s *
        conj ((halaszVinogradovPolynomial k N α)^s) ∂halaszVinogradovHaar k) =
      (halaszVinogradovCount s k N:ℂ) := by
  classical
  have hi (x y : Fin s → Fin N) :
      Integrable (fun α => halaszVinogradovCharacter (halaszVinogradovFrequency k x) α *
        conj (halaszVinogradovCharacter (halaszVinogradovFrequency k y) α))
        (halaszVinogradovHaar k) := by
    simp_rw [← halasz_vinogradov_character_neg,← halasz_vinogradov_character_add]
    exact halasz_vinogradov_character_integrable _
  simp_rw [halasz_vinogradov_power_expand,map_sum,sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y),halasz_vinogradov_character_inner,
    halasz_vinogradov_frequency_eq]
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,halaszVinogradovCount,Nat.cast_sum]

end TwoPointCorrelations

end OAI
end U12_14

section U12_15
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_finite_power_translate {ι R : Type*} [Fintype ι] [CommSemiring R]
    {k : ℕ} (x y : ι → R)
    (hpower : ∀ j : ℕ, 1≤j → j≤k → ∑ i, x i^j=∑ i, y i^j)
    (c : R) : ∀ j : ℕ, 1≤j → j≤k → ∑ i, (x i+c)^j=∑ i, (y i+c)^j := by
  intro j _ hjk
  have he (z : ι → R) : (∑ i, (z i+c)^j) =
      ∑ m∈range (j+1), (∑ i, z i^m)*c^(j-m)*(Nat.choose j m:R) := by
    simp only [add_pow]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    rw [← sum_mul,← sum_mul]
  rw [he,he]
  apply sum_congr rfl
  intro m hm
  have hmj : m≤j := by have := mem_range.mp hm; omega
  have hp : (∑ i, x i^m)=∑ i, y i^m := by
    by_cases hz : m=0
    · simp [hz]
    · exact hpower m (by omega) (hmj.trans hjk)
  rw [hp]

lemma halasz_nat_power_translate_iff {ι : Type*} [Fintype ι] {k : ℕ}
    (x y : ι → ℕ) (a : ℕ) :
    (∀ j : ℕ, 1≤j → j≤k → ∑ i, x i^j=∑ i, y i^j) ↔
      (∀ j : ℕ, 1≤j → j≤k → ∑ i, (x i+a)^j=∑ i, (y i+a)^j) := by
  constructor
  · exact fun h => halasz_finite_power_translate x y h a
  · intro h j hj hjk
    have hz : ∀ j : ℕ, 1≤j → j≤k →
        (∑ i, ((x i:ℤ)+a)^j)=∑ i, ((y i:ℤ)+a)^j := by
      intro j hj hjk
      exact_mod_cast h j hj hjk
    have ht := halasz_finite_power_translate _ _ hz (-(a:ℤ)) j hj hjk
    simp only [add_neg_cancel_right] at ht
    exact_mod_cast ht

lemma halasz_power_vector_eq_iff {ι : Type*} [Fintype ι] {k : ℕ}
    (x y : ι → ℕ) :
    (fun j : Fin k => ∑ i, x i^(j.val+1)) = (fun j : Fin k => ∑ i, y i^(j.val+1)) ↔
      ∀ j : ℕ, 1≤j → j≤k → ∑ i, x i^j=∑ i, y i^j := by
  constructor
  · intro h j hj hjk
    have he := congrFun h (⟨j-1,by omega⟩ : Fin k)
    simpa only [Nat.sub_add_cancel hj] using he
  · intro h
    funext j
    exact h (j.val+1) (by omega) (by omega)

lemma halasz_power_vector_translate_iff {ι : Type*} [Fintype ι] {k : ℕ}
    (x y : ι → ℕ) (a : ℕ) :
    (fun j : Fin k => ∑ i, x i^(j.val+1)) = (fun j : Fin k => ∑ i, y i^(j.val+1)) ↔
      (fun j : Fin k => ∑ i, (x i+a)^(j.val+1)) =
        (fun j : Fin k => ∑ i, (y i+a)^(j.val+1)) := by
  rw [halasz_power_vector_eq_iff,halasz_power_vector_eq_iff]
  exact halasz_nat_power_translate_iff x y a

end TwoPointCorrelations

end OAI
end U12_15

section U12_16
namespace OAI

namespace TwoPointCorrelations

open Finset MvPolynomial

lemma halasz_unit_power_sums_esymm {R : Type*} [CommRing R] {s : ℕ}
    (x y : Fin s → R)
    (hu : ∀ j : ℕ, 1≤j → j≤s → IsUnit (j:R))
    (hp : ∀ j : ℕ, 1≤j → j≤s → ∑ i, x i^j=∑ i, y i^j) :
    ∀ k : ℕ, k≤s → eval x (esymm (Fin s) R k)=eval y (esymm (Fin s) R k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hks
    by_cases hk : k=0
    · subst k
      simp
    have he (a : ℕ × ℕ) (ha : a∈(antidiagonal k).filter (fun a => a.1<k)) :
        eval x ((-1: MvPolynomial (Fin s) R)^a.1 * esymm (Fin s) R a.1 * psum (Fin s) R a.2) =
          eval y ((-1: MvPolynomial (Fin s) R)^a.1 * esymm (Fin s) R a.1 * psum (Fin s) R a.2) := by
      obtain ⟨ha,hak⟩ := mem_filter.mp ha
      have hab : a.1+a.2=k := mem_antidiagonal.mp ha
      have hj := hp a.2 (by omega) (by omega)
      have hi := ih a.1 hak (by omega)
      simp only [map_mul,map_pow,map_neg,map_one]
      rw [hi]
      have hs : eval x (psum (Fin s) R a.2)=eval y (psum (Fin s) R a.2) := by
        simpa [psum] using hj
      rw [hs]
    have hsum := sum_congr rfl he
    have hx := congrArg (eval x) (mul_esymm_eq_sum (Fin s) R k)
    have hy := congrArg (eval y) (mul_esymm_eq_sum (Fin s) R k)
    simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum] at hx hy
    apply (hu k (by omega) hks).mul_right_inj.mp
    rw [hx,hy]
    simpa only [map_mul,map_pow,map_neg,map_one] using
      congrArg (fun z : R => (-1:R)^(k+1)*z) hsum

theorem halasz_unit_power_sums_product {R : Type*} [CommRing R] {s : ℕ}
    (x y : Fin s → R)
    (hu : ∀ j : ℕ, 1≤j → j≤s → IsUnit (j:R))
    (hp : ∀ j : ℕ, 1≤j → j≤s → ∑ i, x i^j=∑ i, y i^j) :
    (∏ i, (Polynomial.X-Polynomial.C (x i))) =
      ∏ i, (Polynomial.X-Polynomial.C (y i)) := by
  classical
  let a : Multiset R := univ.val.map x
  let b : Multiset R := univ.val.map y
  have ha : a.card=s := by simp [a]
  have hb : b.card=s := by simp [b]
  have he : ∀ k : ℕ, a.esymm k=b.esymm k := by
    intro k
    by_cases hk : k≤s
    · have hx := aeval_esymm_eq_multiset_esymm (Fin s) R k x
      have hy := aeval_esymm_eq_multiset_esymm (Fin s) R k y
      rw [aeval_eq_eval] at hx hy
      exact hx.symm.trans ((halasz_unit_power_sums_esymm x y hu hp k hk).trans hy)
    · rw [Multiset.esymm_of_card_lt (by omega : a.card<k),
        Multiset.esymm_of_card_lt (by omega : b.card<k)]
  have hprod : (a.map (fun t => Polynomial.X-Polynomial.C t)).prod =
      (b.map (fun t => Polynomial.X-Polynomial.C t)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm,ha,hb]
    apply sum_congr rfl
    intro k _
    rw [he k]
  simpa only [a,b,Multiset.map_map,Function.comp_def,Finset.prod_eq_multiset_prod] using hprod

theorem halasz_prime_power_power_sums_product {p r k : ℕ} [Fact p.Prime]
    (hkp : k<p) (x y : Fin k → ZMod (p^(r+1)))
    (hp : ∀ j : ℕ, 1≤j → j≤k → ∑ i, x i^j=∑ i, y i^j) :
    (∏ i, (Polynomial.X-Polynomial.C (x i))) =
      ∏ i, (Polynomial.X-Polynomial.C (y i)) := by
  apply halasz_unit_power_sums_product x y _ hp
  intro j hj hjk
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega)).mpr
  exact Nat.not_dvd_of_pos_of_lt hj (hjk.trans_lt hkp)

theorem halasz_prime_power_solution_mem {p r k : ℕ} [Fact p.Prime]
    (hkp : k<p) (x y : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => halaszPrimePowerReduction p r (x i)))
    (hp : ∀ j : ℕ, 1≤j → j≤k → ∑ i, x i^j=∑ i, y i^j) (i : Fin k) :
    ∃ j, y i=x j := by
  have hpoly := halasz_prime_power_power_sums_product hkp x y hp
  have he := congrArg (Polynomial.eval (y i)) hpoly
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at he
  have hy : ∏ j, (y i-y j)=0 := prod_eq_zero (mem_univ i) (sub_self _)
  exact halasz_prime_power_split_roots x hx (y i) (he.trans hy)

theorem halasz_prime_power_solution_count {p r k : ℕ} [Fact p.Prime]
    (hkp : k<p) (x : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => halaszPrimePowerReduction p r (x i)))
    (F : Finset (Fin k → ZMod (p^(r+1))))
    (hF : ∀ y∈F, ∀ j : ℕ, 1≤j → j≤k → ∑ i, x i^j=∑ i, y i^j) :
    F.card ≤ k^k := by
  classical
  let S : Finset (ZMod (p^(r+1))) := univ.image x
  have hs : S.card≤k := (card_image_le).trans_eq (card_fin k)
  have hsub : F ⊆ Fintype.piFinset (fun _ : Fin k => S) := by
    intro y hy
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨j,hj⟩ := halasz_prime_power_solution_mem hkp x y hx (hF y hy) i
    exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩
  calc
    F.card ≤ (Fintype.piFinset (fun _ : Fin k => S)).card := card_le_card hsub
    _ = S.card^k := by simp
    _ ≤ k^k := Nat.pow_le_pow_left hs k

end TwoPointCorrelations

end OAI
end U12_16

section U12_17
namespace OAI

namespace TwoPointCorrelations

open scoped BigOperators

theorem additiveCharacter_add (α β : ℝ) (n : ℕ) :
    additiveCharacter (α + β) n = additiveCharacter α n * additiveCharacter β n := by
  unfold additiveCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem stdAddChar_nat_mul (l : ℕ) [NeZero l] (a : ZMod l) (n : ℕ) :
    ZMod.stdAddChar (a * (n : ZMod l)) = additiveCharacter ((a.val : ℝ) / l) n := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul]
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold additiveCharacter
  congr 1
  push_cast
  ring

theorem zmod_indicator_fourier (l : ℕ) [NeZero l] (n b : ZMod l) :
    (if n = b then (1 : ℂ) else 0) =
      (l : ℂ)⁻¹ * ∑ a : ZMod l, ZMod.stdAddChar (a * (n - b)) := by
  classical
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l), ZMod.card]
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne l
  by_cases h : n = b
  · simp [h, hlc]
  · simp [h, sub_ne_zero.mpr h]

theorem progression_fourier_identity (S : Finset ℕ) (v : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (α : ℝ) :
    (∑ n ∈ S, if (n : ZMod l) = b then v n * additiveCharacter α n else 0) =
      (l : ℂ)⁻¹ * ∑ a : ZMod l, ZMod.stdAddChar (-(a * b)) *
        ∑ n ∈ S, v n * additiveCharacter (α + (a.val : ℝ) / l) n := by
  classical
  have hi (n : ℕ) :
      (if (n : ZMod l) = b then v n * additiveCharacter α n else 0) =
        (l : ℂ)⁻¹ * ∑ a : ZMod l,
          ZMod.stdAddChar (-(a * b)) * (v n * additiveCharacter (α + (a.val : ℝ) / l) n) := by
    have h := congrArg (fun z : ℂ => z * (v n * additiveCharacter α n))
      (zmod_indicator_fourier l (n : ZMod l) b)
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [additiveCharacter_add, ← stdAddChar_nat_mul l a n]
    have hm : a * ((n : ZMod l) - b) = -(a * b) + a * n := by ring
    rw [hm, AddChar.map_add_eq_mul]
    ring
  simp_rw [hi]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

theorem norm_progression_fourier_le (S : Finset ℕ) (v : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (α : ℝ) :
    ‖∑ n ∈ S, if (n : ZMod l) = b then v n * additiveCharacter α n else 0‖ ≤
      (l : ℝ)⁻¹ * ∑ a : ZMod l,
        ‖∑ n ∈ S, v n * additiveCharacter (α + (a.val : ℝ) / l) n‖ := by
  rw [progression_fourier_identity, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg l))
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, le_refl]

end TwoPointCorrelations

end OAI
end U12_17
