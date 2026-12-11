import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Thickening
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P012
import Conjectures.Erdos.EpsMrtShortExponential.P019
import Conjectures.Erdos.EpsMrtShortExponential.P021
import Conjectures.Erdos.EpsMrtShortExponential.P025
import Conjectures.Erdos.EpsMrtShortExponential.P033
import Conjectures.Erdos.EpsMrtShortExponential.P035
import Conjectures.Erdos.EpsMrtShortExponential.P037
import Conjectures.Erdos.EpsMrtShortExponential.P038

section U39_0
namespace OAI

namespace J970

section

open scoped BigOperators
namespace ErdosInverseIncidence
open scoped Classical
open scoped Classical

noncomputable def bit {α β : Type*} (R : α → β → Prop) (a : α) (p : β) : ℝ := if R a p then 1 else 0
noncomputable def degree {α β : Type*} (P : Finset β) (R : α → β → Prop) (a : α) : ℕ :=
  (P.filter (R a)).card
noncomputable def multiplicity {α β : Type*} (A : Finset α) (R : α → β → Prop) (p : β) : ℝ :=
  ∑ a ∈ A, bit R a p

theorem bit_nonneg {α β : Type*} (R : α → β → Prop) (a : α) (p : β) : 0 ≤ bit R a p := by
  unfold bit
  split_ifs <;> norm_num

theorem sum_bit {α β : Type*} (P : Finset β) (R : α → β → Prop) (a : α) :
    (∑ p ∈ P,bit R a p) = (degree P R a : ℝ) := by
  exact Finset.sum_boole (R a) P

theorem sum_bit_product {α β : Type*} (P : Finset β) (R : α → β → Prop) (a b : α) :
    (∑ p ∈ P,bit R a p*bit R b p) = ((P.filter (fun p => R a p ∧ R b p)).card : ℝ) := by
  have h (p : β) : bit R a p*bit R b p = if R a p ∧ R b p then (1 : ℝ) else 0 := by
    by_cases ha : R a p <;> by_cases hb : R b p <;> simp [bit,ha,hb]
  simp_rw [h]
  exact Finset.sum_boole _ _

theorem multiplicity_sum {α β : Type*} (A : Finset α) (P : Finset β) (R : α → β → Prop) :
    (∑ p ∈ P,multiplicity A R p) = ∑ a ∈ A,(degree P R a : ℝ) := by
  unfold multiplicity
  rw [Finset.sum_comm]
  simp_rw [sum_bit]

theorem multiplicity_square_sum {α β : Type*} (A : Finset α) (P : Finset β) (R : α → β → Prop) :
    (∑ p ∈ P,(multiplicity A R p)^2) =
      ∑ a ∈ A,∑ b ∈ A,((P.filter (fun p => R a p ∧ R b p)).card : ℝ) := by
  have h (p : β) : (multiplicity A R p)^2 = ∑ a ∈ A,∑ b ∈ A,bit R a p*bit R b p := by
    unfold multiplicity
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp_rw [sum_bit_product]

theorem multiplicity_square_upper {α β : Type*} (A : Finset α) (P : Finset β)
    (R : α → β → Prop) {K : ℝ} (hK : 0 ≤ K)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      ((P.filter (fun p => R a p ∧ R b p)).card : ℝ) ≤ K) :
    (∑ p ∈ P,(multiplicity A R p)^2) ≤ (A.card : ℝ)*(P.card : ℝ)+K*(A.card : ℝ)^2 := by
  rw [multiplicity_square_sum]
  calc
    _ ≤ ∑ a ∈ A,∑ b ∈ A,((if b=a then (P.card : ℝ) else 0)+K) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      by_cases hab : b=a
      · rw [ite_eq_left hab]
        have hc : ((P.filter (fun p => R a p ∧ R b p)).card : ℝ) ≤ P.card := by
          exact_mod_cast Finset.card_filter_le P (fun p => R a p ∧ R b p)
        linarith
      · rw [ite_eq_right hab,zero_add]
        exact hpair a ha b hb (Ne.symm hab)
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul]
      have he : (∑ a ∈ A,if a ∈ A then (P.card : ℝ) else 0) = (A.card : ℝ)*(P.card : ℝ) := by
        simp
      rw [he]
      ring

theorem dense_incidence_card_bound {α β : Type*} (A : Finset α) (P : Finset β)
    (R : α → β → Prop) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hP : 0 < P.card)
    (hdense : ∀ a ∈ A,c*(P.card : ℝ) ≤ (degree P R a : ℝ))
    (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      ((P.filter (fun p => R a p ∧ R b p)).card : ℝ) ≤ K)
    (hlarge : 2*K ≤ c^2*(P.card : ℝ)) : (A.card : ℝ) ≤ 2/c^2 := by
  let M : ℝ := A.card
  let N : ℝ := P.card
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hP
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hlow : M*c*N ≤ ∑ p ∈ P,multiplicity A R p := by
    rw [multiplicity_sum]
    calc
      _ = ∑ _a ∈ A,c*N := by simp [M]; ring
      _ ≤ _ := Finset.sum_le_sum hdense
  have hcs : (∑ p ∈ P,multiplicity A R p)^2 ≤ N*(∑ p ∈ P,(multiplicity A R p)^2) := by
    simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) (multiplicity A R)
  have hup := multiplicity_square_upper A P R hK hpair
  have hchain : (M*c*N)^2 ≤ N*(M*N+K*M^2) :=
    (pow_le_pow_left₀ (by positivity) hlow 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hup hN.le))
  have hmain : M^2*c^2*N ≤ M*N+K*M^2 := by
    have hscaled : (M^2*c^2*N)*N ≤ (M*N+K*M^2)*N := by
      convert hchain using 1 <;> ring
    exact le_of_mul_le_mul_right hscaled hN
  have hKm : 2*K*M^2 ≤ c^2*N*M^2 := mul_le_mul_of_nonneg_right hlarge (sq_nonneg M)
  have hMN : M^2*c^2 ≤ 2*M := by
    have hscaled : (M^2*c^2)*N ≤ (2*M)*N := by nlinarith only [hmain,hKm]
    exact le_of_mul_le_mul_right hscaled hN
  change M ≤ 2/c^2
  by_cases hm : M=0
  · rw [hm]
    positivity
  · have hMp : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hm)
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    have hscaled : (M*c^2)*M ≤ 2*M := by convert hMN using 1; ring
    exact le_of_mul_le_mul_right hscaled hMp

end ErdosInverseIncidence

end

section

namespace ErdosInverseAlignment
open scoped Classical

noncomputable def aligns (a : ℕ → ℤ) (q : ℚ) (p : ℕ) : Prop :=
  (q.den : ZMod p) * (a p : ZMod p) = (q.num : ZMod p)

theorem aligns_iff_modEq (a : ℕ → ℤ) (q : ℚ) (p : ℕ) :
    aligns a q p ↔ Int.ModEq (p : ℤ) ((q.den : ℤ)*a p) q.num := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [aligns,Int.cast_mul,Int.cast_natCast]

theorem aligned_prime_not_dvd_den (a : ℕ → ℤ) (q : ℚ) {p : ℕ}
    (hp : p.Prime) (hq : aligns a q p) : ¬p ∣ q.den := by
  intro hd
  have hd0 : (q.den : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hn0 : (q.num : ZMod p) = 0 := by
    change (q.den : ZMod p)*(a p : ZMod p) = (q.num : ZMod p) at hq
    simpa only [hd0,zero_mul] using hq.symm
  have hn : p ∣ q.num.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn0)
  have hg := Nat.dvd_gcd hn hd
  rw [q.reduced.gcd_eq_one] at hg
  exact hp.not_dvd_one hg

def determinant (q r : ℚ) : ℤ := q.num*(r.den : ℤ)-r.num*(q.den : ℤ)

theorem determinant_ne_zero {q r : ℚ} (hqr : q ≠ r) : determinant q r ≠ 0 := by
  intro h
  apply hqr
  apply Rat.eq_iff_mul_eq_mul.mpr
  exact sub_eq_zero.mp h

theorem common_alignment_dvd (a : ℕ → ℤ) (q r : ℚ) (p : ℕ)
    (hq : aligns a q p) (hr : aligns a r p) : (p : ℤ) ∣ determinant q r := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have he : ((determinant q r : ℤ) : ZMod p) =
      (q.num : ZMod p)*(r.den : ZMod p)-(r.num : ZMod p)*(q.den : ZMod p) := by
    simp only [determinant,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [he,← hq,← hr]
  ring

noncomputable def commonAligners (P : Finset ℕ) (a : ℕ → ℤ) (q r : ℚ) : Finset ℕ :=
  P.filter (fun p => aligns a q p ∧ aligns a r p)

theorem commonAligners_le_divisors (P : Finset ℕ) (a : ℕ → ℤ) {q r : ℚ} (hqr : q ≠ r) :
    (commonAligners P a q r).card ≤ (determinant q r).natAbs.divisors.card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨_,hq,hr⟩ := Finset.mem_filter.mp hp
  apply Nat.mem_divisors.mpr
  exact ⟨Int.natCast_dvd.mp (common_alignment_dvd a q r p hq hr),
    Int.natAbs_ne_zero.mpr (determinant_ne_zero hqr)⟩

theorem determinant_height (q r : ℚ) (HA HD : ℕ)
    (hqa : q.num.natAbs ≤ HA) (hra : r.num.natAbs ≤ HA)
    (hqd : q.den ≤ HD) (hrd : r.den ≤ HD) :
    (determinant q r).natAbs ≤ 2*HA*HD := by
  calc
    _ ≤ (q.num*(r.den : ℤ)).natAbs+(r.num*(q.den : ℤ)).natAbs := Int.natAbs_sub_le _ _
    _ = q.num.natAbs*r.den+r.num.natAbs*q.den := by
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    _ ≤ HA*HD+HA*HD := add_le_add (Nat.mul_le_mul hqa hrd) (Nat.mul_le_mul hra hqd)
    _ = _ := by ring

theorem commonAligners_subpower {eps : ℝ} (heps : 0 < eps) :
    ∃ B : ℝ, 0 < B ∧ ∀ (P : Finset ℕ) (a : ℕ → ℤ) (HA HD : ℕ) (q r : ℚ),
      q ≠ r → q.num.natAbs ≤ HA → r.num.natAbs ≤ HA → q.den ≤ HD → r.den ≤ HD →
      ((commonAligners P a q r).card : ℝ) ≤ B*((2*HA*HD : ℕ) : ℝ)^eps := by
  obtain ⟨B,hB,hdiv⟩ := ErdosDivisorBounds.divisor_subpower heps
  refine ⟨B,hB,?_⟩
  intro P a HA HD q r hqr hqa hra hqd hrd
  have hn : 1 ≤ (determinant q r).natAbs := Nat.one_le_iff_ne_zero.mpr
    (Int.natAbs_ne_zero.mpr (determinant_ne_zero hqr))
  have hh := determinant_height q r HA HD hqa hra hqd hrd
  calc
    _ ≤ ((determinant q r).natAbs.divisors.card : ℝ) := by exact_mod_cast commonAligners_le_divisors P a hqr
    _ ≤ B*((determinant q r).natAbs : ℝ)^eps := hdiv _ hn
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hh) heps.le) hB.le

end ErdosInverseAlignment

end

section

namespace ErdosInverseAlignment
open scoped Classical

noncomputable def heightCandidates (HA HD : ℕ) : Finset ℚ :=
  (((Finset.Icc (-(HA : ℤ)) (HA : ℤ)).product (Finset.Icc 1 HD)).image
    (fun z : ℤ × ℕ => (z.1 : ℚ)/(z.2 : ℚ))).filter
      (fun q => q.num.natAbs ≤ HA ∧ q.den ≤ HD)

theorem mem_heightCandidates (HA HD : ℕ) (q : ℚ) :
    q ∈ heightCandidates HA HD ↔ q.num.natAbs ≤ HA ∧ q.den ≤ HD := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨ha,hd⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_,ha,hd⟩
    apply Finset.mem_image.mpr
    refine ⟨(q.num,q.den),?_,?_⟩
    · apply Finset.mem_product.mpr
      have habs : |q.num| ≤ (HA : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast ha
      exact ⟨Finset.mem_Icc.mpr (abs_le.mp habs),
        Finset.mem_Icc.mpr ⟨q.den_pos,hd⟩⟩
    · exact q.num_div_den

noncomputable def rationalList (P : Finset ℕ) (a : ℕ → ℤ) (HA HD : ℕ) (c : ℝ) : Finset ℚ :=
  (heightCandidates HA HD).filter
    (fun q => c*(P.card : ℝ) ≤ ((P.filter (aligns a q)).card : ℝ))

theorem mem_rationalList (P : Finset ℕ) (a : ℕ → ℤ) (HA HD : ℕ) (c : ℝ) (q : ℚ) :
    q ∈ rationalList P a HA HD c ↔
      q.num.natAbs ≤ HA ∧ q.den ≤ HD ∧
      c*(P.card : ℝ) ≤ ((P.filter (aligns a q)).card : ℝ) := by
  simp only [rationalList,Finset.mem_filter,mem_heightCandidates,and_assoc]

theorem rational_list_card_subpower {eps : ℝ} (heps : 0 < eps) :
    ∃ B : ℝ, 0 < B ∧ ∀ (P : Finset ℕ) (a : ℕ → ℤ) (HA HD : ℕ) (c : ℝ),
      0 < c → 0 < P.card →
      2*(B*((2*HA*HD : ℕ) : ℝ)^eps) ≤ c^2*(P.card : ℝ) →
      ((rationalList P a HA HD c).card : ℝ) ≤ 2/c^2 := by
  obtain ⟨B,hB,hpair⟩ := commonAligners_subpower heps
  refine ⟨B,hB,?_⟩
  intro P a HA HD c hc hP hlarge
  apply ErdosInverseIncidence.dense_incidence_card_bound
    (rationalList P a HA HD c) P (fun q p => aligns a q p)
    hc (show 0 ≤ B*((2*HA*HD : ℕ) : ℝ)^eps by positivity) hP
  · intro q hq
    exact (mem_rationalList P a HA HD c q).mp hq |>.2.2
  · intro q hq r hr hqr
    obtain ⟨hqa,hqd,_⟩ := (mem_rationalList P a HA HD c q).mp hq
    obtain ⟨hra,hrd,_⟩ := (mem_rationalList P a HA HD c r).mp hr
    exact hpair P a HA HD q r hqr hqa hra hqd hrd
  · exact hlarge

end ErdosInverseAlignment

end

section

namespace ErdosRichLine
open ErdosCriticalGeometry

theorem linear_y_coefficient_ne_zero (F : MV ℂ) (hdeg : F.totalDegree = 1)
    (p q : ℤ × ℤ) (hx : p.1 ≠ q.1)
    (hp : MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0)
    (hq : MvPolynomial.eval ![(q.1 : ℂ),(q.2 : ℂ)] F = 0) :
    F.coeff (Finsupp.single 1 1) ≠ 0 := by
  intro ha
  rw [linear_polynomial_eval F hdeg.le,ha,zero_mul,add_zero] at hp hq
  have hprod : F.coeff (Finsupp.single 0 1)*((p.1 : ℂ)-(q.1 : ℂ)) = 0 := by
    linear_combination hp-hq
  have hdx : (p.1 : ℂ)-(q.1 : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx)
  have hb := (mul_eq_zero.mp hprod).resolve_right hdx
  have hc : F.coeff 0 = 0 := by simpa [hb] using hp
  have hF : F = 0 := by rw [linear_polynomial_form F hdeg.le,hc,hb,ha];simp
  rw [hF,MvPolynomial.totalDegree_zero] at hdeg
  contradiction

theorem linear_integer_cross_product (F : MV ℂ) (hdeg : F.totalDegree = 1)
    (p q : ℤ × ℤ) (hx : p.1 ≠ q.1)
    (hp : MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0)
    (hq : MvPolynomial.eval ![(q.1 : ℂ),(q.2 : ℂ)] F = 0)
    (r : ℤ × ℤ) (hr : MvPolynomial.eval ![(r.1 : ℂ),(r.2 : ℂ)] F = 0) :
    (q.1-p.1)*(r.2-p.2) = (q.2-p.2)*(r.1-p.1) := by
  have ha := linear_y_coefficient_ne_zero F hdeg p q hx hp hq
  rw [linear_polynomial_eval F hdeg.le] at hp hq hr
  have he : ((q.1 : ℂ)-(p.1 : ℂ))*((r.2 : ℂ)-(p.2 : ℂ)) =
      ((q.2 : ℂ)-(p.2 : ℂ))*((r.1 : ℂ)-(p.1 : ℂ)) := by
    apply mul_left_cancel₀ ha
    linear_combination ((q.1 : ℂ)-(p.1 : ℂ))*(hr-hp)-
      ((r.1 : ℂ)-(p.1 : ℂ))*(hq-hp)
  exact_mod_cast he

end ErdosRichLine

end

section

namespace ErdosRichLine
open ErdosCriticalGeometry

structure PrimitiveIntegerLine where
  denominator : ℕ
  slope : ℤ
  intercept : ℤ
  denominator_pos : 0 < denominator
  reduced : Nat.Coprime slope.natAbs denominator

def PrimitiveIntegerLine.Contains (l : PrimitiveIntegerLine) (p : ℤ × ℤ) : Prop :=
  (l.denominator : ℤ)*p.2 = l.slope*p.1+l.intercept

theorem primitive_line_from_cross_products (p q : ℤ × ℤ) (hx : p.1 ≠ q.1) :
    ∃ l : PrimitiveIntegerLine, ∀ r : ℤ × ℤ,
      (q.1-p.1)*(r.2-p.2) = (q.2-p.2)*(r.1-p.1) → l.Contains r := by
  let s : ℚ := ((q.2-p.2 : ℤ) : ℚ)/((q.1-p.1 : ℤ) : ℚ)
  let l : PrimitiveIntegerLine :=
    ⟨s.den,s.num,(s.den : ℤ)*p.2-s.num*p.1,s.den_pos,s.reduced⟩
  have hdx : q.1-p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hdxQ : ((q.1-p.1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hdx
  have hdQ : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
  have hratio : (s.num : ℚ)/(s.den : ℚ) = ((q.2-p.2 : ℤ) : ℚ)/((q.1-p.1 : ℤ) : ℚ) :=
    s.num_div_den
  have hmulQ := (div_eq_div_iff hdQ hdxQ).mp hratio
  have hmul : s.num*(q.1-p.1) = (q.2-p.2)*(s.den : ℤ) := by exact_mod_cast hmulQ
  refine ⟨l,?_⟩
  intro r hr
  change (s.den : ℤ)*r.2 = s.num*r.1+((s.den : ℤ)*p.2-s.num*p.1)
  apply mul_left_cancel₀ hdx
  linear_combination (s.den : ℤ)*hr-(r.1-p.1)*hmul

theorem primitive_line_of_polynomial (F : MV ℂ) (hdeg : F.totalDegree = 1)
    (p q : ℤ × ℤ) (hx : p.1 ≠ q.1)
    (hp : MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0)
    (hq : MvPolynomial.eval ![(q.1 : ℂ),(q.2 : ℂ)] F = 0) :
    ∃ l : PrimitiveIntegerLine, ∀ r : ℤ × ℤ,
      MvPolynomial.eval ![(r.1 : ℂ),(r.2 : ℂ)] F = 0 → l.Contains r := by
  obtain ⟨l,hl⟩ := primitive_line_from_cross_products p q hx
  exact ⟨l,fun r hr => hl r (linear_integer_cross_product F hdeg p q hx hp hq r hr)⟩

end ErdosRichLine

end

section

namespace ErdosPrimitiveIntercept
open ErdosRichLine

structure InterceptReduction (l : PrimitiveIntegerLine) where
  rational : ℚ
  factor : ℕ
  factor_pos : 0 < factor
  denominator_eq : l.denominator = factor*rational.den
  intercept_eq : l.intercept = (factor : ℤ)*rational.num

theorem exists_intercept_reduction (l : PrimitiveIntegerLine) : Nonempty (InterceptReduction l) := by
  let g : ℕ := Int.gcd l.intercept (l.denominator : ℤ)
  have hd : (0 : ℤ) < l.denominator := by exact_mod_cast l.denominator_pos
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_right _ (ne_of_gt hd)
  obtain ⟨A,D,hcop,hA,hD⟩ := Int.exists_gcd_one hg
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have hDpos : 0 < D := by nlinarith
  have hDt : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hDpos.le
  have hDn : 0 < D.toNat := by omega
  have hred : Nat.Coprime A.natAbs D.toNat := by
    have hh : Int.gcd A (D.toNat : ℤ) = 1 := by rwa [hDt]
    simpa only [Int.gcd_def,Int.natAbs_natCast,Nat.Coprime] using hh
  let r : ℚ := Rat.mk' A D.toNat hDn.ne' hred
  have hden : l.denominator = g*r.den := by
    change l.denominator = g*D.toNat
    have hh : (l.denominator : ℤ) = (g : ℤ)*(D.toNat : ℤ) := by rw [hDt];nlinarith [hD]
    exact_mod_cast hh
  have hint : l.intercept = (g : ℤ)*r.num := by
    change l.intercept = (g : ℤ)*A
    nlinarith [hA]
  exact ⟨⟨r,g,hg,hden,hint⟩⟩

theorem InterceptReduction.rational_value {l : PrimitiveIntegerLine} (r : InterceptReduction l) :
    r.rational = (l.intercept : ℚ)/(l.denominator : ℚ) := by
  rw [r.intercept_eq,r.denominator_eq,Int.cast_mul,Nat.cast_mul]
  have hg : (r.factor : ℚ) ≠ 0 := by exact_mod_cast r.factor_pos.ne'
  change r.rational = (r.factor : ℚ)*(r.rational.num : ℚ)/((r.factor : ℚ)*(r.rational.den : ℚ))
  rw [mul_div_mul_left _ _ hg]
  exact r.rational.num_div_den.symm

end ErdosPrimitiveIntercept

end

section

namespace ErdosRichLine
open ErdosCriticalGeometry ErdosComplexCurveFactors

theorem exists_rich_primitive_line (P : MV ℂ) (hP : P ≠ 0) (D : ℕ) (hD : P.totalDegree ≤ D)
    (S : ℝ) (hS : 0 ≤ S) (X : Finset (ℤ × ℤ)) (hX : X ⊆ complexSquarePoints P S)
    (hinj : Set.InjOn Prod.fst (X : Set (ℤ × ℤ))) (M : ℝ) (hM : 1 ≤ M)
    (hlarge : 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3))+(D : ℝ)*M < (X.card : ℝ)) :
    ∃ (F : MV ℂ) (l : PrimitiveIntegerLine),
      Irreducible F ∧ F ∣ P ∧ F.totalDegree = 1 ∧
      M < ((X ∩ complexSquarePoints F S).card : ℝ) ∧
      ∀ r ∈ X ∩ complexSquarePoints F S, l.Contains r := by
  classical
  obtain ⟨F,hF,hFP,hdeg,hcount⟩ := exists_rich_linear_factor P hP D hD S hS X hX M
    (le_trans zero_le_one hM) hlarge
  have htwo : 1 < (X ∩ complexSquarePoints F S).card := by exact_mod_cast lt_of_le_of_lt hM hcount
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp htwo
  have hx : p.1 ≠ q.1 := fun he => hpq (hinj (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 he)
  have hpz := ((mem_complexSquarePoints F S p).mp (Finset.mem_inter.mp hp).2).2
  have hqz := ((mem_complexSquarePoints F S q).mp (Finset.mem_inter.mp hq).2).2
  obtain ⟨l,hl⟩ := primitive_line_of_polynomial F hdeg p q hx hpz hqz
  refine ⟨F,l,hF,hFP,hdeg,hcount,?_⟩
  intro r hr
  exact hl r (((mem_complexSquarePoints F S r).mp (Finset.mem_inter.mp hr).2).2)

end ErdosRichLine

end

section

namespace ErdosPrimitiveIntercept
open ErdosRichLine

theorem InterceptReduction.factor_dvd_denominator {l : PrimitiveIntegerLine} (r : InterceptReduction l) :
    r.factor ∣ l.denominator := ⟨r.rational.den,r.denominator_eq⟩

theorem InterceptReduction.factor_dvd_abscissa {l : PrimitiveIntegerLine} (r : InterceptReduction l)
    (p : ℤ × ℤ) (hp : l.Contains p) : (r.factor : ℤ) ∣ p.1 := by
  have hd : (r.factor : ℤ) ∣ (l.denominator : ℤ) := by exact_mod_cast r.factor_dvd_denominator
  have hb : (r.factor : ℤ) ∣ l.intercept := ⟨r.rational.num,r.intercept_eq⟩
  have hax : (r.factor : ℤ) ∣ l.slope*p.1 := by
    have hh := dvd_sub (dvd_mul_of_dvd_left hd p.2) hb
    have he : (l.denominator : ℤ)*p.2-l.intercept = l.slope*p.1 := by
      unfold PrimitiveIntegerLine.Contains at hp
      linarith
    rwa [he] at hh
  have hcop : Nat.Coprime r.factor l.slope.natAbs :=
    l.reduced.symm.of_dvd_left r.factor_dvd_denominator
  have hg : Int.gcd (r.factor : ℤ) l.slope = 1 := by
    simpa only [Int.gcd_def,Int.natAbs_natCast] using hcop.gcd_eq_one
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hax hg

end ErdosPrimitiveIntercept

end

end J970

end OAI
end U39_0

section U39_1
namespace OAI

namespace TwoPointCorrelations

open Complex Set Metric
open scoped Classical

lemma modFive_compact_height_zero_free (T : ℝ) : ∃ r : ℝ, 0 < r ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ s : ℂ,
      1 - r ≤ s.re → |s.im| ≤ T → DirichletCharacter.LFunction χ s ≠ 0 := by
  let K : Set ℂ := (fun t : ℝ => (1 : ℂ) + Complex.I * (t : ℂ)) '' Icc (-T) T
  let U : Set ℂ := ⋂ χ : DirichletCharacter ℂ 5,
    if χ = 1 then univ else {s | DirichletCharacter.LFunction χ s ≠ 0}
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro χ
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true, isOpen_univ]
    · simp only [hχ, ite_false]
      exact isOpen_ne_fun (DirichletCharacter.differentiable_LFunction hχ).continuous
        continuous_const
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    apply mem_iInter.mpr
    intro χ
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true, mem_univ]
    · simp only [hχ, ite_false, mem_ofPred_eq]
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp)
  obtain ⟨r, hr, hrU⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro χ hχ s hs ht
  by_cases hs1 : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs1
  · have hs1' : s.re < 1 := lt_of_not_ge hs1
    have hp : (1 : ℂ) + Complex.I * (s.im : ℂ) ∈ K :=
      ⟨s.im, abs_le.mp ht, rfl⟩
    have hdist : dist s ((1 : ℂ) + Complex.I * (s.im : ℂ)) < r := by
      have heq : s - ((1 : ℂ) + Complex.I * (s.im : ℂ)) = ((s.re - 1 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, heq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hs1')]
      linarith
    have hmem : s ∈ U := hrU (mem_thickening_iff.mpr ⟨_, hp, hdist⟩)
    have h := mem_iInter.mp hmem χ
    simpa only [hχ, ite_false, mem_ofPred_eq] using h

theorem modFive_nonprincipal_zero_free : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ),
      1 - c / Real.log (|t| + 2) ≤ β →
      DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨c, hc, T, hT, hhigh⟩ := modFive_nonprincipal_high_zero_free
  obtain ⟨r, hr, hlow⟩ := modFive_compact_height_zero_free T
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min c (r * Real.log 2), lt_min hc (mul_pos hr hlog2), ?_⟩
  intro χ hχ t β hβ
  have hH : 0 < Real.log (|t| + 2) := modFive_log_height_pos t
  by_cases ht : T ≤ |t|
  · apply hhigh χ hχ t β ht
    have hdiv := div_le_div_of_nonneg_right (min_le_left c (r * Real.log 2)) hH.le
    linarith
  · apply hlow χ hχ ((β : ℂ) + Complex.I * (t : ℂ))
    · have hlog : Real.log 2 ≤ Real.log (|t| + 2) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      have hdiv : min c (r * Real.log 2) / Real.log (|t| + 2) ≤ r := by
        apply (div_le_iff₀ hH).mpr
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hlog hr.le)
      simpa using (show 1 - r ≤ β by linarith)
    · simpa using (le_of_lt (lt_of_not_ge ht))

end TwoPointCorrelations

end OAI
end U39_1

section U39_2
namespace OAI

namespace TwoPointCorrelations

lemma halasz_decay_shift {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) :
    (max 0 (M - K) + 1) * Real.exp (-max 0 (M - K)) ≤
      Real.exp K * ((M + 1) * Real.exp (-M)) := by
  by_cases hMK : M ≤ K
  · rw [max_eq_left (by linarith : M - K ≤ 0)]
    simp only [zero_add, neg_zero, Real.exp_zero, mul_one]
    have he : 1 ≤ Real.exp K * Real.exp (-M) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ M + 1 by linarith)
      (mul_nonneg (Real.exp_nonneg K) (Real.exp_nonneg (-M)))
    nlinarith
  · rw [max_eq_right (by linarith : 0 ≤ M - K)]
    have he : Real.exp (-(M - K)) = Real.exp K * Real.exp (-M) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_right (show M - K + 1 ≤ M + 1 by linarith)
      (mul_nonneg (Real.exp_nonneg K) (Real.exp_nonneg (-M)))
    nlinarith

lemma halasz_log_error_cutoff {n N : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N)
    (hNc : N ≤ n ^ 3) (hllN : 0 ≤ Real.log (Real.log (N : ℝ))) :
    Real.log (Real.log (n : ℝ)) / Real.log n ≤
      3 * (Real.log (Real.log (N : ℝ)) / Real.log N) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlnN : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hn0 (by exact_mod_cast hnN)
  have hln3 : Real.log (N : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have h := Real.log_le_log hN0 (show (N : ℝ) ≤ (n : ℝ) ^ 3 by exact_mod_cast hNc)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  calc
    _ ≤ Real.log (Real.log (N : ℝ)) / Real.log n :=
      div_le_div_of_nonneg_right (Real.log_le_log hln hlnN) hln.le
    _ ≤ 3 * (Real.log (Real.log (N : ℝ)) / Real.log N) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hln hlN).mpr
      nlinarith [mul_le_mul_of_nonneg_left hln3 hllN]

end TwoPointCorrelations

end OAI
end U39_2

section U39_3
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem mrt_common_distance_lower_bound : ∃ K : ℝ, 0≤K ∧
    ∀ N : ℕ, 1≤N → ∀ F : ℕ → ℂ, OneBounded F → ∀ M : ℝ,
      (∀ v : ℝ, |v|≤4*N → M≤squaredDistance F (mrtArchimedeanTwist v) (4*N)) →
      ∀ k∈Icc N (2*N), ∀ v : ℝ, |v|≤2*k →
        max 0 (M-K)≤squaredDistance F (mrtArchimedeanTwist v) (2*k) := by
  obtain ⟨K,hK,hcut⟩ := halasz_distance_cutoff_loss
  refine ⟨K,hK,?_⟩
  intro N hN F hF M hM k hk v hv
  obtain ⟨hNk,hkN⟩ := mem_Icc.mp hk
  have hk1 : 1≤k := hN.trans hNk
  have htwo : 2≤2*k := by omega
  have horder : 2*k≤4*N := by omega
  have hcube : 4*N≤(2*k)^3 := by
    have hs : 2≤(2*k)^2 := by nlinarith
    calc
      4*N ≤ 2*(2*k) := by omega
      _ ≤ (2*k)^2*(2*k) := Nat.mul_le_mul_right (2*k) hs
      _ = (2*k)^3 := by ring
  have hv' : |v|≤4*N := hv.trans (by exact_mod_cast horder)
  have hloss := hcut F hF (2*k) (4*N) htwo horder hcube v
  apply max_le (halasz_distance_nonneg F hF (2*k) v)
  linarith [hM v hv']

theorem mrt_two_endpoint_distance : ∃ K : ℝ, 0≤K ∧
    ∀ N : ℕ, 1≤N → ∀ F : ℕ → ℂ, OneBounded F → ∀ M : ℝ,
      (∀ v : ℝ, |v|≤4*N → M≤squaredDistance F (mrtArchimedeanTwist v) (4*N)) →
      ∀ k∈({N,2*N}:Finset ℕ), ∀ v : ℝ, |v|≤2*k →
        max 0 (M-K)≤squaredDistance F (mrtArchimedeanTwist v) (2*k) := by
  obtain ⟨K,hK,hlower⟩ := mrt_common_distance_lower_bound
  refine ⟨K,hK,?_⟩
  intro N hN F hF M hM k hk v hv
  have hk' : k∈Icc N (2*N) := by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl <;> apply mem_Icc.mpr <;> constructor <;> omega
  exact hlower N hN F hF M hM k hk' v hv

end TwoPointCorrelations

end OAI
end U39_3

section U39_4
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_typical_smooth_series {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    LSeries (halaszSmoothFunction (mrtTypicalCoefficient J P F) N) s =
      ∑' n : Nat.smoothNumbers (N+1), if mrtTypical J P n then LSeries.term F s n else 0 := by
  rw [halasz_smooth_LSeries]
  apply tsum_congr
  intro n
  by_cases hn : mrtTypical J P n
  · simp [LSeries.term,mrtTypicalCoefficient,hn]
  · simp [LSeries.term,mrtTypicalCoefficient,hn]

theorem halasz_typical_smooth_distance_bound : ∃ C : ℝ, 0 < C ∧
    ∀ F : ℕ → ℂ, F 1=1 →
      (∀ m n, 0 < m → 0 < n → F (m*n)=F m*F n) → OneBounded F →
      ∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, ∀ {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, P j ⊆ primesUpTo N) → Set.PairwiseDisjoint (J : Set ι) P →
      ‖LSeries (halaszSmoothFunction (mrtTypicalCoefficient J P F) N)
        (1+(t:ℂ)*Complex.I)‖ ≤
        C*Real.log N*Real.exp (-squaredDistance F (mrtArchimedeanTwist t) N/2) := by
  obtain ⟨C,hC,hbound⟩ := mrt_typical_smooth_distance_bound
  refine ⟨C,hC,?_⟩
  intro F hF1 hF hFb N hN t ι J P hP hdis
  rw [halasz_typical_smooth_series]
  exact hbound F hF1 hF hFb N hN t J P hP hdis

end TwoPointCorrelations

end OAI
end U39_4

section U39_5
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem halasz_moment_sampling {k M : ℕ} (s : ℕ) (S : Finset (Fin k → ℤ))
    (a : Fin M → ℂ) (γ δ : Fin k → ℝ) (ha : ∀ b,‖a b‖≤1)
    (hγ : ∀ j,γ j≠0) (hδ : ∀ j,0≤δ j) (hδquarter : ∀ j,δ j≤1/4)
    (hphase : ∀ m∈S,∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)^2*(∑ m∈S,
      ‖∑ b : Fin M,a b*halaszVinogradovCharacter m
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*s))≤
      (∏ j,2*δ j)*(halaszVinogradovCount s k M:ℝ)*
        ∏ j,min (2*((s*M^(j.val+1):ℕ):ℝ)+1)
          (8*((s*M^(j.val+1):ℕ):ℝ)*δ j+2*((s*M^(j.val+1):ℕ):ℝ)* |γ j| +
            8*δ j/ |γ j| +2) := by
  let F : (Fin s → Fin M) → Fin k → ℤ := halaszVinogradovFrequency k
  let A : (Fin s → Fin M) → ℂ := fun x => ∏ i,a (x i)
  let β : (Fin s → Fin M) → Fin k → AddCircle (1:ℝ) :=
    fun x => halaszScaledFrequency γ (F x)
  have hA (x : Fin s → Fin M) : ‖A x‖≤1 := by
    change ‖∏ i,a (x i)‖≤1
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin s,(1:ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => ha _)
      _ = 1 := by simp
  have hh := halasz_window_sampling (univ : Finset (Fin s → Fin M)) S β A δ
    (fun x _ => hA x) hδ (fun j => (hδquarter j).trans (by norm_num)) hphase
  have hc := halasz_near_pair_count_abs F (fun j => s*M^(j.val+1)) γ δ hγ hδ hδquarter
    (fun x y j => halasz_vinogradov_difference_abs x y j)
  rw [← halasz_fiber_energy_representation,halasz_frequency_energy] at hc
  have hV : 0≤∏ j,2*δ j := prod_nonneg (fun j _ =>
    mul_nonneg (by norm_num) (hδ j))
  have hp := mul_le_mul_of_nonneg_left hc hV
  simp only [univ_product_univ] at hh
  have hs := hh.trans hp
  have he (m : Fin k → ℤ) :
      ‖∑ x : Fin s → Fin M,A x*halaszVinogradovCharacter m (β x)‖^2=
      ‖∑ b : Fin M,a b*halaszVinogradovCharacter m
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*s) := by
    rw [show (∑ x : Fin s → Fin M,A x*halaszVinogradovCharacter m (β x))=
      (∑ b : Fin M,a b*halaszVinogradovCharacter m
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))))^s from
      (halasz_scaled_power s γ a m).symm]
    rw [norm_pow,← pow_mul,Nat.mul_comm s 2]
  simpa only [he,mul_assoc] using hs

end TwoPointCorrelations

end OAI
end U39_5

section U39_6
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_fiber_energy_cover {α ι : Type*} {k : ℕ}
    (F : Finset α) (S : Finset ι) (G : ι → Finset α) (f : α → Fin k → ℤ)
    (hcover : ∀ x∈F, ∀ y∈F, f x=f y → ∃ i∈S, x∈G i ∧ y∈G i) :
    halaszFiberEnergy F f≤∑ i∈S, halaszFiberEnergy (G i) f := by
  let T := fun i => ((G i×ˢG i).filter (fun xy => f xy.1=f xy.2))
  have hsub : ((F×ˢF).filter (fun xy => f xy.1=f xy.2))⊆S.biUnion T := by
    intro xy hxy
    obtain ⟨hxy,hf⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨i,hi,hxi,hyi⟩ := hcover xy.1 hx xy.2 hy hf
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_product.mpr ⟨hxi,hyi⟩,hf⟩⟩
  calc
    halaszFiberEnergy F f = ((F×ˢF).filter (fun xy => f xy.1=f xy.2)).card :=
      (halasz_cross_count_self F f).symm
    _ ≤ (S.biUnion T).card := card_le_card hsub
    _ ≤ ∑ i∈S, (T i).card := card_biUnion_le
    _ = _ := sum_congr rfl (fun i _ => halasz_cross_count_self (G i) f)

noncomputable def halaszResidueGoodTuples {n N ℓ : ℕ}
    (L : Fin ℓ → Fin n) (p : ℕ) : Finset (Fin n → Fin N) :=
  univ.filter (fun x => Function.Injective (fun i => (((x (L i)).val+1:ℕ):ZMod p)))

theorem halasz_distinct_energy_prime_cover {n k N ℓ R r : ℕ} (hR : 0<R)
    (hN : N≤R^r) (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ R≤p)
    (hcard : 2*(ℓ^2*r)<P.card) (L : Fin ℓ → Fin n) :
    halaszFiberEnergy (halaszGoodLongTuples (N := N) L) (halaszVinogradovFrequency k) ≤
      ∑ p∈P, halaszFiberEnergy (halaszResidueGoodTuples (N := N) L p)
        (halaszVinogradovFrequency k) := by
  apply halasz_fiber_energy_cover
  intro x hx y hy _
  have hxI := (mem_filter.mp hx).2
  have hyI := (mem_filter.mp hy).2
  obtain ⟨p,hp,hxp,hyp⟩ := halasz_exists_good_prime hR hN P hP hcard
    (x ∘ L) (y ∘ L) hxI hyI
  exact ⟨p,hp,mem_filter.mpr ⟨mem_univ _,hxp⟩,mem_filter.mpr ⟨mem_univ _,hyp⟩⟩

end TwoPointCorrelations

end OAI
end U39_6

section U39_7
namespace OAI

namespace TwoPointCorrelations

lemma major_arc_prefix_cutoff (B : ℕ → ℂ) (hB : OneBounded B)
    (X H : ℕ) (α U K : ℝ) (hsmall : (X:ℝ)*U ≤ K)
    (hlong : ∀ h : ℕ, 1 ≤ h → h ≤ H → U ≤ (h:ℝ) →
      shortExponentialIntegral B X h α ≤ K) :
    ∀ h : ℕ, 1 ≤ h → h ≤ H → shortExponentialIntegral B X h α ≤ K := by
  intro h hh hhH
  by_cases hu : U ≤ (h:ℝ)
  · exact hlong h hh hhH hu
  · exact (minor_arc_short_integral_trivial B hB X h α).trans
      ((mul_le_mul_of_nonneg_left (le_of_not_ge hu) (Nat.cast_nonneg X)).trans hsmall)

theorem major_arc_perturbation_cutoff (B : ℕ → ℂ) (hB : OneBounded B)
    (X H : ℕ) (hH : 0 < H) (α β U K : ℝ) (hK : 0 ≤ K)
    (hsmall : (X:ℝ)*U ≤ K) (hphase : |β| *(H:ℝ) ≤ 1)
    (hlong : ∀ h : ℕ, 1 ≤ h → h ≤ H → U ≤ (h:ℝ) →
      shortExponentialIntegral B X h α ≤ K) :
    shortExponentialIntegral B X H (α+β) ≤ (1+2*Real.pi)*K := by
  apply (major_arc_integral_perturbation_uniform B X H hH α β K hK
    (major_arc_prefix_cutoff B hB X H α U K hsmall hlong)).trans
  apply mul_le_mul_of_nonneg_right _ hK
  nlinarith [Real.pi_pos]

theorem major_arc_perturbation_cutoff_two (B : ℕ → ℂ) (hB : OneBounded B)
    (X H : ℕ) (hH : 0 < H) (α β U K : ℝ) (hK : 0 ≤ K)
    (hsmall : (X:ℝ)*U ≤ K) (hphase : |β| *(H:ℝ) ≤ 2)
    (hlong : ∀ h : ℕ, 1 ≤ h → h ≤ H → U ≤ (h:ℝ) →
      shortExponentialIntegral B X h α ≤ K) :
    shortExponentialIntegral B X H (α+β) ≤ (1+4*Real.pi)*K := by
  apply (major_arc_integral_perturbation_uniform B X H hH α β K hK
    (major_arc_prefix_cutoff B hB X H α U K hsmall hlong)).trans
  apply mul_le_mul_of_nonneg_right _ hK
  nlinarith [Real.pi_pos]

end TwoPointCorrelations

end OAI
end U39_7

section U39_8
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma mrt_polylog_quotient_logs {X c : ℕ} (hX : 2 ≤ X)
    (hscale : (Real.log (X:ℝ))^2 ≤ (X:ℝ))
    (hc : 0 < c) (hcL : (c:ℝ) ≤ Real.log (X:ℝ)) :
    Real.log (X:ℝ)/2 ≤ Real.log (X/c+1:ℕ) ∧
      Real.log (X/c+1:ℕ) ≤ 2*Real.log (X:ℝ) := by
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hc0 : 0 < (c:ℝ) := by exact_mod_cast hc
  have hcX : (c:ℝ)^2 ≤ X := (pow_le_pow_left₀ hc0.le hcL 2).trans hscale
  have hlogc := Real.log_le_log (pow_pos hc0 2) hcX
  rw [Real.log_pow] at hlogc
  norm_num only [Nat.cast_ofNat] at hlogc
  have hquot : (X:ℝ)/c < (X/c+1:ℕ) := by
    apply (div_lt_iff₀ hc0).mpr
    have hh : (X:ℝ) < (c:ℝ)*(X/c+1:ℕ) := by
      exact_mod_cast Nat.lt_mul_div_succ X hc
    simpa only [mul_comm] using hh
  have hlo := Real.log_le_log (div_pos hX0 hc0) hquot.le
  rw [Real.log_div hX0.ne' hc0.ne'] at hlo
  have hq0 : (0:ℝ) < (X/c+1:ℕ) := by positivity
  have hqX : ((X/c+1:ℕ):ℝ) ≤ (X:ℝ)^2 := by
    have hh : ((X/c+1:ℕ):ℝ) ≤ (X:ℝ)+1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.div_le_self X c) 1
    have hX2 : (2:ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hhi := Real.log_le_log hq0 hqX
  rw [Real.log_pow] at hhi
  norm_num only [Nat.cast_ofNat] at hhi
  exact ⟨by linarith,hhi⟩

theorem mrt_arc_quotient_outer_logs_sharp :
    ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log (X:ℝ) ∧
      ∀ W : ℝ, 1 ≤ W → W ≤ (Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ c : ℕ, 0 < c → (c:ℝ) ≤ W^6 →
        Real.log (X:ℝ)/2 ≤ Real.log (X/c+1:ℕ) ∧
        Real.log (X/c+1:ℕ) ≤ 2*Real.log (X:ℝ) := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show (0:ℝ)<1 by norm_num)
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    hlog.eventually (eventually_ge_atTop (2:ℝ)),eventually_ge_atTop (2:ℕ)]
    with X hsmall hL hX
  dsimp only [id] at hsmall
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (X:ℝ))),
    Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ)≤X),one_mul] at hsmall
  refine ⟨hL,?_⟩
  intro W hW hWX c hc hcW
  have hL0 : 0 < Real.log (X:ℝ) := by linarith
  have hp : W^6 ≤ (Real.log (X:ℝ))^(6/125:ℝ) := by
    calc
      _ ≤ ((Real.log (X:ℝ))^(1/125:ℝ))^6 :=
        pow_le_pow_left₀ (by linarith) hWX 6
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
        norm_num
  have hcL : (c:ℝ) ≤ Real.log (X:ℝ) := by
    apply hcW.trans (hp.trans _)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ Real.log (X:ℝ) by linarith) (show (6/125:ℝ)≤1 by norm_num)
  exact mrt_polylog_quotient_logs hX hsmall hc hcL

end TwoPointCorrelations

end OAI
end U39_8

section U39_9
namespace OAI

namespace TwoPointCorrelations

lemma mrt_div_add_one_lower (n d : ℕ) (hd : 0 < d) :
    (n:ℝ)/d ≤ (n/d+1:ℕ) := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  apply le_of_lt
  apply (div_lt_iff₀ hdr).mpr
  have hh : (n:ℝ) < (d:ℝ)*(n/d+1:ℕ) := by
    exact_mod_cast Nat.lt_mul_div_succ n hd
  simpa only [mul_comm] using hh

lemma mrt_nested_outer_lower (V d b : ℕ) (hd : 0 < d) (hb : 0 < b) :
    (V:ℝ)/(d*b:ℕ) ≤ ((V/d+1)/b+1:ℕ) := by
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  calc
    (V:ℝ)/(d*b:ℕ) = ((V:ℝ)/d)/b := by push_cast; rw [div_div]
    _ ≤ ((V/d+1:ℕ):ℝ)/b :=
      div_le_div_of_nonneg_right (mrt_div_add_one_lower V d hd) hbr.le
    _ ≤ _ := mrt_div_add_one_lower (V/d+1) b hb

lemma mrt_nested_prefix_lower {W H : ℝ} {h k d b : ℕ}
    (hW : 0 < W) (hd : 0 < d) (hb : 0 < b)
    (hh : H/W^2 ≤ (h:ℝ)) (hk : ((h/d+1:ℕ):ℝ)/W^2 ≤ (k:ℝ)) :
    H/(W^4*(d:ℝ)*(b:ℝ)) ≤ (k/b+1:ℕ) := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hfirst : (H/W^2)/(d:ℝ) ≤ (h/d+1:ℕ) :=
    (div_le_div_of_nonneg_right hh hdr.le).trans (mrt_div_add_one_lower h d hd)
  have hsecond : ((H/W^2)/(d:ℝ))/W^2 ≤ (k:ℝ) :=
    (div_le_div_of_nonneg_right hfirst (pow_nonneg hW.le _)).trans hk
  have hthird := (div_le_div_of_nonneg_right hsecond hbr.le).trans
    (mrt_div_add_one_lower k b hb)
  calc
    H/(W^4*(d:ℝ)*(b:ℝ)) = (((H/W^2)/(d:ℝ))/W^2)/(b:ℝ) := by
      simp only [div_div]
      congr 1
      ring
    _ ≤ _ := hthird

lemma mrt_nested_prefix_power_lower {W H : ℝ} {h k d b : ℕ}
    (hW : 0 < W) (hH : 0 ≤ H) (hd : 0 < d) (hb : 0 < b)
    (hdW : (d:ℝ) ≤ W^5) (hbW : (b:ℝ) ≤ W)
    (hh : H/W^2 ≤ (h:ℝ)) (hk : ((h/d+1:ℕ):ℝ)/W^2 ≤ (k:ℝ)) :
    H/W^10 ≤ (k/b+1:ℕ) := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hdb := mrt_arc_combined_divisor hW.le hdW hbW
  have hden : W^4*(d:ℝ)*(b:ℝ) ≤ W^10 := by
    calc
      _ = W^4*((d*b:ℕ):ℝ) := by push_cast; ring
      _ ≤ W^4*W^6 := mul_le_mul_of_nonneg_left hdb (pow_nonneg hW.le _)
      _ = _ := by ring
  exact (div_le_div_of_nonneg_left hH (by positivity) hden).trans
    (mrt_nested_prefix_lower hW hd hb hh hk)

lemma mrt_nested_prefix_large {W H : ℝ} {h k d b : ℕ}
    (hW : 1 ≤ W) (hH : W^250 ≤ H) (hd : 0 < d) (hb : 0 < b)
    (hdW : (d:ℝ) ≤ W^5) (hbW : (b:ℝ) ≤ W)
    (hh : H/W^2 ≤ (h:ℝ)) (hk : ((h/d+1:ℕ):ℝ)/W^2 ≤ (k:ℝ)) :
    W^240 ≤ (k/b+1:ℕ) := by
  have hW0 : 0 < W := by linarith
  have hH0 : 0 ≤ H := (pow_nonneg hW0.le 250).trans hH
  calc
    W^240 = W^250/W^10 := by
      rw [show (250:ℕ)=240+10 by decide,pow_add]
      exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hW0.ne')).symm
    _ ≤ H/W^10 := div_le_div_of_nonneg_right hH (pow_nonneg hW0.le _)
    _ ≤ _ := mrt_nested_prefix_power_lower hW0 hH0 hd hb hdW hbW hh hk

lemma mrt_nested_prefix_prime_ratio {W H Q : ℝ} {h k d b : ℕ}
    (hW : 0 < W) (hH : 0 ≤ H) (hQ : Q ≤ H/W^3)
    (hd : 0 < d) (hb : 0 < b) (hdW : (d:ℝ) ≤ W^5) (hbW : (b:ℝ) ≤ W)
    (hh : H/W^2 ≤ (h:ℝ)) (hk : ((h/d+1:ℕ):ℝ)/W^2 ≤ (k:ℝ)) :
    Q/(k/b+1:ℕ) ≤ W^7 := by
  have hlen := mrt_nested_prefix_power_lower hW hH hd hb hdW hbW hh hk
  have hlen0 : (0:ℝ) < (k/b+1:ℕ) := by positivity
  apply (div_le_iff₀ hlen0).mpr
  calc
    Q ≤ H/W^3 := hQ
    _ = W^7*(H/W^10) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlen (pow_nonneg hW.le _)

lemma mrt_nested_prefix_upper {H h k d b : ℕ}
    (hh : h ≤ H) (hk : k ≤ h/d+1) : k/b+1 ≤ H+2 := by
  have hb := Nat.div_le_self k b
  have hd := Nat.div_le_self h d
  omega

end TwoPointCorrelations

end OAI
end U39_9

section U39_10
namespace OAI

namespace TwoPointCorrelations

open Filter

noncomputable def majorArcParameter (L H M : ℝ) : ℝ :=
  min ((Real.log H)^5) (min (L^(1/125:ℝ)) (Real.exp (M/3)))

lemma major_arc_parameter_bounds {L H M : ℝ} (hL : 1 ≤ L)
    (hH : 1 ≤ Real.log H) (hM : 0 ≤ M) :
    1 ≤ majorArcParameter L H M ∧
      majorArcParameter L H M ≤ (Real.log H)^5 ∧
      majorArcParameter L H M ≤ L^(1/125:ℝ) ∧
      majorArcParameter L H M ≤ Real.exp (M/3) := by
  exact ⟨le_min (one_le_pow₀ hH) (le_min
    (Real.one_le_rpow hL (by norm_num)) (Real.one_le_exp (by positivity))),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

noncomputable def majorArcWorkingError (W : ℝ) : ℝ :=
  (1+Real.log W)*W^(-1/5:ℝ)

lemma major_arc_working_short {H : ℝ} (hH : 1 ≤ Real.log H)
    (hHH : 1 ≤ Real.log (Real.log H)) :
    majorArcWorkingError ((Real.log H)^5) ≤ 6*Real.log (Real.log H)/Real.log H := by
  have hL : 0 < Real.log H := by linarith
  have hp : ((Real.log H)^5)^(-1/5:ℝ) = (Real.log H)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hL.le]
    norm_num [Real.rpow_neg_one]
  unfold majorArcWorkingError
  rw [hp,Real.log_pow]
  rw [mul_inv_le_iff₀ hL]
  field_simp
  norm_num
  linarith

lemma major_arc_working_exponential {M : ℝ} (hM : 0 ≤ M) :
    majorArcWorkingError (Real.exp (M/3)) ≤ 21*Real.exp (-M/20) := by
  have hh := Real.add_one_le_exp (M/60)
  have hcoef : 1+M/3 ≤ 21*Real.exp (M/60) := by
    have he : 1 ≤ Real.exp (M/60) := Real.one_le_exp (by positivity)
    linarith
  unfold majorArcWorkingError
  rw [Real.log_exp,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  calc
    _ ≤ (21*Real.exp (M/60))*Real.exp (M/3*(-1/5)) :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring

lemma major_arc_working_outer :
    ∀ᶠ L : ℝ in atTop,
      majorArcWorkingError (L^(1/125:ℝ)) ≤ L^(-1/700:ℝ) := by
  have hh := (isLittleO_log_rpow_atTop (show (0:ℝ)<3/17500 by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num)
  have hg := (tendsto_rpow_atTop (show (0:ℝ)<3/17500 by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hh,hg,eventually_ge_atTop (1:ℝ)] with L hh hg hL
  have hL0 : 0 < L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hh
  have hp : (L^(1/125:ℝ))^(-1/5:ℝ)=L^(-1/625:ℝ) := by
    rw [← Real.rpow_mul hL0.le]
    norm_num
  unfold majorArcWorkingError
  rw [Real.log_rpow hL0,hp]
  calc
    _ ≤ L^(3/17500:ℝ)*L^(-1/625:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
      nlinarith [Real.log_nonneg hL]
    _ = _ := by rw [← Real.rpow_add hL0]; norm_num

lemma major_arc_working_min {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    majorArcWorkingError (min a b) ≤ majorArcWorkingError a+majorArcWorkingError b := by
  have hfa : 0 ≤ majorArcWorkingError a :=
    mul_nonneg (by linarith [Real.log_nonneg ha]) (Real.rpow_nonneg (by linarith) _)
  have hfb : 0 ≤ majorArcWorkingError b :=
    mul_nonneg (by linarith [Real.log_nonneg hb]) (Real.rpow_nonneg (by linarith) _)
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact le_add_of_nonneg_right hfb
  · rw [min_eq_right hba]
    exact le_add_of_nonneg_left hfa

lemma major_arc_parameter_rate :
    ∀ᶠ L : ℝ in atTop, ∀ H M : ℝ, 1 ≤ Real.log H →
      1 ≤ Real.log (Real.log H) → 0 ≤ M →
      majorArcWorkingError (majorArcParameter L H M) ≤
        6*Real.log (Real.log H)/Real.log H + L^(-1/700:ℝ)+21*Real.exp (-M/20) := by
  filter_upwards [major_arc_working_outer,eventually_ge_atTop (1:ℝ)] with L houter hL
  intro H M hH hHH hM
  have ha : 1 ≤ (Real.log H)^5 := one_le_pow₀ hH
  have hb : 1 ≤ L^(1/125:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hc : 1 ≤ Real.exp (M/3) := Real.one_le_exp (by positivity)
  have hi := major_arc_working_min hb hc
  have hj := major_arc_working_min ha (le_min hb hc)
  change majorArcWorkingError (majorArcParameter L H M) ≤ _ at hj
  linarith [major_arc_working_short hH hHH,major_arc_working_exponential hM]

theorem major_arc_sharp_energy_rate :
    ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, 1 ≤ W → W ≤ L^(1/125:ℝ) →
      Real.sqrt W*(1+Real.log W)*Real.sqrt (Real.log L/L^(1/80:ℝ)) ≤
        101*L^(-1/700:ℝ) := by
  have hs := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [hs,eventually_ge_atTop (1:ℝ)] with L hs hL
  have hL0 : 0 < L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _),one_mul] at hs
  intro W hW hWL
  have hW0 : 0 < W := by linarith
  have hmod : Real.sqrt W*W^(1/100:ℝ) ≤ L^(51/12500:ℝ) := by
    rw [mrt_sqrt_modulus_power hW0]
    calc
      _ ≤ (L^(1/125:ℝ))^(51/100:ℝ) := Real.rpow_le_rpow hW0.le hWL (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hL0.le]; norm_num
  have hratio : Real.log L/L^(1/80:ℝ) ≤ L^(-23/2000:ℝ) := by
    calc
      _ ≤ L^(1/1000:ℝ)/L^(1/80:ℝ) := div_le_div_of_nonneg_right hs (by positivity)
      _ = _ := by rw [← Real.rpow_sub hL0]; norm_num
  have hroot : Real.sqrt (Real.log L/L^(1/80:ℝ)) ≤ L^(-23/4000:ℝ) := by
    calc
      _ ≤ Real.sqrt (L^(-23/2000:ℝ)) := Real.sqrt_le_sqrt hratio
      _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_mul hL0.le]; norm_num
  calc
    _ ≤ Real.sqrt W*(101*W^(1/100:ℝ))*Real.sqrt (Real.log L/L^(1/80:ℝ)) := by
      gcongr
      exact major_arc_log_overhead hW
    _ = 101*((Real.sqrt W*W^(1/100:ℝ))*Real.sqrt (Real.log L/L^(1/80:ℝ))) := by ring
    _ ≤ 101*(L^(51/12500:ℝ)*L^(-23/4000:ℝ)) := by
      gcongr
    _ = 101*L^(-167/100000:ℝ) := by rw [← Real.rpow_add hL0]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)

lemma major_arc_sharp_distance_rate {W M : ℝ} (hW : 1 ≤ W) (hM : 0 ≤ M)
    (hWM : W ≤ Real.exp (M/3)) :
    Real.sqrt W*(1+Real.log W)*Real.exp (-2*M/5) ≤ 101*Real.exp (-M/20) := by
  have hW0 : 0 < W := by linarith
  calc
    _ ≤ Real.sqrt W*(101*W^(1/100:ℝ))*Real.exp (-2*M/5) := by
      gcongr
      exact major_arc_log_overhead hW
    _ = 101*(W^(51/100:ℝ)*Real.exp (-2*M/5)) := by
      rw [← mrt_sqrt_modulus_power hW0]
      ring
    _ ≤ 101*((Real.exp (M/3))^(51/100:ℝ)*Real.exp (-2*M/5)) := by
      gcongr
    _ = 101*Real.exp (-23*M/100) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hM])) (by norm_num)

lemma major_arc_inverse_working_rate {W : ℝ} (hW : 1 ≤ W) :
    Real.sqrt W*(1+Real.log W)*W⁻¹ ≤ majorArcWorkingError W := by
  have hW0 : 0 < W := by linarith
  calc
    _ = (1+Real.log W)*W^(-1/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg_one W]
      calc
        _ = (1+Real.log W)*(W^(1/2:ℝ)*W^(-1:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hW0]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hW (by norm_num))
      (by linarith [Real.log_nonneg hW])

theorem major_arc_weighted_energy_rate :
    ∀ᶠ L : ℝ in atTop, ∀ W M : ℝ, 1 ≤ W → W ≤ L^(1/125:ℝ) →
      0 ≤ M → W ≤ Real.exp (M/3) →
      Real.sqrt W*(1+Real.log W)*
        (Real.exp (-2*M/5)+Real.sqrt (Real.log L/L^(1/80:ℝ))+W⁻¹) ≤
      101*Real.exp (-M/20)+101*L^(-1/700:ℝ)+majorArcWorkingError W := by
  filter_upwards [major_arc_sharp_energy_rate] with L henergy
  intro W M hW hWL hM hWM
  have hm := major_arc_sharp_distance_rate hW hM hWM
  have he := henergy W hW hWL
  have hi := major_arc_inverse_working_rate hW
  calc
    _ = Real.sqrt W*(1+Real.log W)*Real.exp (-2*M/5)+
        Real.sqrt W*(1+Real.log W)*Real.sqrt (Real.log L/L^(1/80:ℝ))+
        Real.sqrt W*(1+Real.log W)*W⁻¹ := by ring
    _ ≤ _ := add_le_add (add_le_add hm he) hi

end TwoPointCorrelations

end OAI
end U39_10

section U39_11
namespace OAI

namespace TwoPointCorrelations

open Finset Filter Asymptotics MeasureTheory
open scoped Classical Topology

lemma mrt_character_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (k n : ℕ) :
    χ ((q*k+n:ℕ):ZMod q)=χ (n:ZMod q) := by
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]

lemma mrt_character_period_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) :
    (∑ n∈range q,χ (n:ZMod q))=0 := by
  have hs := χ.sum_eq_zero_of_ne_one hχ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    calc
      _ = ∑ n : Fin (q+1),χ (n.val:ZMod (q+1)) :=
        (Fin.sum_univ_eq_sum_range (fun n : ℕ => χ (n:ZMod (q+1))) (q+1)).symm
      _ = ∑ n : ZMod (q+1),χ n := by
        apply sum_congr rfl
        intro n _
        exact congrArg χ (ZMod.natCast_zmod_val (n := q+1) n)
      _ = 0 := hs

lemma mrt_character_full_periods {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (k : ℕ) :
    (∑ n∈range (q*k),χ (n:ZMod q))=0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih,zero_add]
    simp_rw [mrt_character_shift]
    exact mrt_character_period_sum χ hχ

lemma mrt_character_prefix_remainder {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    (∑ n∈range N,χ (n:ZMod q))=∑ n∈range (N % q),χ (n:ZMod q) := by
  have hN : N=q*(N/q)+N % q := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm
  conv_lhs => rw [hN,sum_range_add,mrt_character_full_periods χ hχ,zero_add]
  exact sum_congr rfl (fun n _ => mrt_character_shift χ (N/q) n)

theorem mrt_character_prefix_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    ‖∑ n∈range N,χ (n:ZMod q)‖≤(q:ℝ) := by
  rw [mrt_character_prefix_remainder χ hχ]
  calc
    _ ≤ ∑ n∈range (N % q),‖χ (n:ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range (N % q),(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = (N % q:ℕ) := by simp
    _ ≤ (q:ℝ) := by exact_mod_cast (Nat.mod_lt N (NeZero.pos q)).le

lemma mrt_character_Icc_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    (∑ n∈Icc 1 N,χ (n:ZMod q))=∑ n∈range (N+1),χ (n:ZMod q) := by
  have hq : q≠1 := by
    intro hq
    subst q
    apply hχ
    ext n
    have hn : n=(1:ZMod 1) := Subsingleton.elim _ _
    simp [hn]
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
  rw [Nat.range_succ_eq_Icc_zero]
  have hset : Icc 1 N=Ioc 0 N := by ext n; simp; omega
  rw [hset,←add_sum_Ioc_eq_sum_Icc (Nat.zero_le N),Nat.cast_zero,
    MulChar.map_zero χ,zero_add]

theorem mrt_character_Icc_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    ‖∑ n∈Icc 1 N,χ (n:ZMod q)‖≤(q:ℝ) := by
  rw [mrt_character_Icc_eq χ hχ]
  exact mrt_character_prefix_norm χ hχ (N+1)

lemma mrt_character_sum_bigO {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) :
    (fun N : ℕ => ∑ n∈Icc 1 N,χ (n:ZMod q)) =O[atTop]
      (fun N : ℕ => (N:ℝ)^(0:ℝ)) := by
  refine isBigO_iff.mpr ⟨(q:ℝ),Eventually.of_forall (fun N => ?_)⟩
  simpa only [Real.rpow_zero,norm_one,mul_one] using mrt_character_Icc_norm χ hχ N

theorem mrt_character_LFunction_Abel {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) {s : ℂ} (hs : 1<s.re) :
    DirichletCharacter.LFunction χ s =
      s*∫ t in Set.Ioi (1:ℝ),
        (∑ n∈Icc 1 ⌊t⌋₊,χ (n:ZMod q))*(t:ℂ)^(-(s+1)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact LSeries_eq_mul_integral (fun n => χ (n:ZMod q)) (by norm_num : (0:ℝ)≤0)
    (by linarith : (0:ℝ)<s.re) (χ.LSeriesSummable_of_one_lt_re hs)
    (mrt_character_sum_bigO χ hχ)

end TwoPointCorrelations

end OAI
end U39_11

section U39_12
namespace OAI

namespace TwoPointCorrelations

lemma minor_arc_rational_approximation (α : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (r : ℤ) (q : ℕ), 0 < q ∧ q ≤ Q ∧ IsCoprime (q : ℤ) r ∧
      |α - (r : ℝ) / q| ≤ 1 / (((Q : ℝ) + 1) * q) ∧
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  obtain ⟨a, ha, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hq0 : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have happrox : |α - (a.num : ℝ) / a.den| ≤ 1 / (((Q : ℝ) + 1) * a.den) := by
    simpa only [Rat.cast_def] using ha
  refine ⟨a.num, a.den, a.pos, hden, ?_, happrox, ?_⟩
  · apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast] using a.reduced.symm
  · apply happrox.trans
    apply one_div_le_one_div_of_le (sq_pos_of_pos hq0)
    have hden' : (a.den : ℝ) ≤ Q := by exact_mod_cast hden
    nlinarith

end TwoPointCorrelations

end OAI
end U39_12

section U39_13
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma minor_arc_cofactor_cutoff (X H R p k : ℕ) (hR : 0 < R)
    (hRp : R ≤ p) (hk : k < X) :
    (k + H) / p < (X + H) / R + 1 := by
  have h₁ : (k + H) / p ≤ (k + H) / R := Nat.div_le_div_left hRp hR
  have h₂ : (k + H) / R ≤ (X + H) / R := Nat.div_le_div_right (by omega)
  omega

lemma minor_arc_cofactor_cutoff_bound (X H R : ℕ) (hR : 0 < R)
    (hRX : R ≤ X) (hHX : H ≤ X) :
    (((X + H) / R + 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) / R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hHX' : (H : ℝ) ≤ X := by exact_mod_cast hHX
  have hRX' : (R : ℝ) ≤ X := by exact_mod_cast hRX
  have hdiv : (((X + H) / R : ℕ) : ℝ) ≤ ((X : ℝ) + H) / R := by
    simpa only [Nat.cast_add] using (Nat.cast_div_le (m := X + H) (n := R) (α := ℝ))
  push_cast
  calc
    _ ≤ ((X : ℝ) + H) / R + 1 := add_le_add hdiv le_rfl
    _ ≤ 3 * (X : ℝ) / R := by
      apply (le_div_iff₀ hR0).mpr
      rw [add_mul, div_mul_cancel₀ _ hR0.ne', one_mul]
      linarith

lemma minor_arc_origin_factor_bound (X H : ℕ) (hH : 1 ≤ H) :
    (X * (3 * H + 1) ^ 3 : ℕ) ≤ 64 * (X : ℝ) * (H : ℝ) ^ 3 := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hbase : 3 * (H : ℝ) + 1 ≤ 4 * H := by linarith
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * (H : ℝ) + 1) hbase 3
  push_cast
  calc
    _ ≤ (X : ℝ) * (4 * H) ^ 3 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg X)
    _ = _ := by ring

lemma minor_arc_cofactor_total_bound (X H R : ℕ) (hR : 0 < R)
    (hRX : R ≤ X) (hHX : H ≤ X) (hH : 1 ≤ H) :
    ((((X + H) / R + 1 : ℕ) : ℝ) ^ 3 *
        (X * (3 * H + 1) ^ 3 : ℕ) * H * (R : ℝ) ^ 3) ≤
      1728 * (X : ℝ) ^ 4 * (H : ℝ) ^ 4 := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hM := minor_arc_cofactor_cutoff_bound X H R hR hRX hHX
  have hO := minor_arc_origin_factor_bound X H hH
  calc
    ((((X + H) / R + 1 : ℕ) : ℝ) ^ 3 *
        (X * (3 * H + 1) ^ 3 : ℕ) * H * (R : ℝ) ^ 3) ≤
        (3 * (X : ℝ) / R) ^ 3 * (64 * (X : ℝ) * (H : ℝ) ^ 3) * H * (R : ℝ) ^ 3 := by
      gcongr
    _ = _ := by field_simp [hR0]; ring

end TwoPointCorrelations

end OAI
end U39_13

section U39_14
namespace OAI

namespace J970

section

namespace NumberTheoryLean.SievePartition

open scoped BigOperators

variable {α ι : Type*} [DecidableEq α] [LinearOrder ι]

noncomputable def survivors (C : Finset α) (P : Finset ι)
    (bad : ι → α → Prop) : Finset α := by
  classical
  exact C.filter fun x => ∀ p ∈ P, ¬ bad p x

noncomputable def childCell (C : Finset α) (P : Finset ι)
    (bad : ι → α → Prop) (p : ι) : Finset α := by
  classical
  exact C.filter fun x => bad p x ∧ ∀ q ∈ P, q < p → ¬ bad q x

omit [DecidableEq α] [LinearOrder ι] in
@[simp] theorem mem_survivors {C : Finset α} {P : Finset ι}
    {bad : ι → α → Prop} {x : α} :
    x ∈ survivors C P bad ↔ x ∈ C ∧ ∀ p ∈ P, ¬ bad p x := by
  classical
  simp [survivors]

omit [DecidableEq α] in
@[simp] theorem mem_childCell {C : Finset α} {P : Finset ι}
    {bad : ι → α → Prop} {p : ι} {x : α} :
    x ∈ childCell C P bad p ↔
      x ∈ C ∧ bad p x ∧ ∀ q ∈ P, q < p → ¬ bad q x := by
  classical
  simp [childCell]

omit [DecidableEq α] in

theorem exists_childCell {C : Finset α} {P : Finset ι}
    {bad : ι → α → Prop} {x : α}
    (hx : x ∈ C) (hnot : x ∉ survivors C P bad) :
    ∃ p ∈ P, x ∈ childCell C P bad p := by
  classical
  have hbad : ∃ p ∈ P, bad p x := by
    by_contra h
    exact hnot (mem_survivors.mpr ⟨hx, fun p hp hpx => h ⟨p, hp, hpx⟩⟩)
  let B := P.filter fun p => bad p x
  have hB : B.Nonempty := by
    obtain ⟨p, hp, hpx⟩ := hbad
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpx⟩⟩
  let p := B.min' hB
  have hpB : p ∈ B := Finset.min'_mem B hB
  obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hpB
  refine ⟨p, hpP, mem_childCell.mpr ⟨hx, hpx, ?_⟩⟩
  intro q hqP hqp hqx
  have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hqP, hqx⟩
  exact (not_lt_of_ge (Finset.min'_le B q hqB)) hqp

omit [DecidableEq α] in

theorem childCell_disjoint {C : Finset α} {P : Finset ι}
    {bad : ι → α → Prop} {p q : ι}
    (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) :
    Disjoint (childCell C P bad p) (childCell C P bad q) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hxp hxq
  obtain ⟨_, hpx, hpmin⟩ := mem_childCell.mp hxp
  obtain ⟨_, hqx, hqmin⟩ := mem_childCell.mp hxq
  rcases lt_or_gt_of_ne hne with hpq | hqp
  · exact hqmin p hp hpq hpx
  · exact hpmin q hq hqp hqx

theorem biUnion_childCell (C : Finset α) (P : Finset ι)
    (bad : ι → α → Prop) :
    P.biUnion (childCell C P bad) = C \ survivors C P bad := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxC, hpx, _⟩ := mem_childCell.mp hxp
    exact Finset.mem_sdiff.mpr ⟨hxC,
      fun hxs => (mem_survivors.mp hxs).2 p hp hpx⟩
  · intro hx
    obtain ⟨hxC, hxnot⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_biUnion.mpr (exists_childCell hxC hxnot)

theorem sum_card_childCell (C : Finset α) (P : Finset ι)
    (bad : ι → α → Prop) :
    ∑ p ∈ P, (childCell C P bad p).card = (C \ survivors C P bad).card := by
  classical
  rw [← biUnion_childCell C P bad]
  symm
  exact Finset.card_biUnion fun p hp q hq hne => childCell_disjoint hp hq hne

theorem card_survivors_add_sum (C : Finset α) (P : Finset ι)
    (bad : ι → α → Prop) :
    (survivors C P bad).card + ∑ p ∈ P, (childCell C P bad p).card = C.card := by
  rw [sum_card_childCell, Nat.add_comm]
  exact Finset.card_sdiff_add_card_eq_card fun _ hx => (mem_survivors.mp hx).1

theorem card_survivors_eq_sub_sum (C : Finset α) (P : Finset ι)
    (bad : ι → α → Prop) :
    ((survivors C P bad).card : ℤ) =
      (C.card : ℤ) - ∑ p ∈ P, ((childCell C P bad p).card : ℤ) := by
  have h : ((survivors C P bad).card : ℤ) +
      ∑ p ∈ P, ((childCell C P bad p).card : ℤ) = (C.card : ℤ) := by
    exact_mod_cast card_survivors_add_sum C P bad
  linarith

def residueBad (a : ℕ → ℕ) (p n : ℕ) : Prop := n % p = a p % p

instance decidableResidueBad (a : ℕ → ℕ) (p n : ℕ) : Decidable (residueBad a p n) :=
  inferInstanceAs (Decidable (n % p = a p % p))

noncomputable def residueCandidates (Y : ℕ) (H small : Finset ℕ)
    (a : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 Y).filter fun n =>
    (∀ p ∈ H, residueBad a p n) ∧ ∀ q ∈ small, ¬ residueBad a q n

@[simp] theorem mem_residueCandidates {Y : ℕ} {H small : Finset ℕ}
    {a : ℕ → ℕ} {n : ℕ} :
    n ∈ residueCandidates Y H small a ↔
      1 ≤ n ∧ n ≤ Y ∧
        (∀ p ∈ H, residueBad a p n) ∧ ∀ q ∈ small, ¬ residueBad a q n := by
  classical
  simp only [residueCandidates, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem residueCandidates_insert (Y : ℕ) (H small : Finset ℕ)
    (a : ℕ → ℕ) (p : ℕ) :
    residueCandidates Y (insert p H) small a =
      (residueCandidates Y H small a).filter (residueBad a p) := by
  classical
  ext n
  simp only [mem_residueCandidates, Finset.mem_filter, Finset.mem_insert,
    forall_eq_or_imp]
  tauto

theorem residue_childCell_eq (Y : ℕ) (H small P : Finset ℕ)
    (a : ℕ → ℕ) (p : ℕ) :
    childCell (residueCandidates Y H small a) P (residueBad a) p =
      survivors (residueCandidates Y (insert p H) small a)
        (P.filter fun q => q < p) (residueBad a) := by
  classical
  rw [residueCandidates_insert]
  ext n
  simp only [mem_childCell, mem_survivors, Finset.mem_filter]
  constructor
  · rintro ⟨hn, hpn, hleast⟩
    exact ⟨⟨hn, hpn⟩, fun q hq => hleast q hq.1 hq.2⟩
  · rintro ⟨⟨hn, hpn⟩, hleast⟩
    exact ⟨hn, hpn, fun q hq hqp => hleast q ⟨hq, hqp⟩⟩

theorem residue_tree_identity (Y : ℕ) (H small P : Finset ℕ) (a : ℕ → ℕ) :
    ((survivors (residueCandidates Y H small a) P (residueBad a)).card : ℤ) =
      ((residueCandidates Y H small a).card : ℤ) -
        ∑ p ∈ P,
          ((survivors (residueCandidates Y (insert p H) small a)
            (P.filter fun q => q < p) (residueBad a)).card : ℤ) := by
  classical
  simpa only [residue_childCell_eq] using
    card_survivors_eq_sub_sum (residueCandidates Y H small a) P (residueBad a)

end NumberTheoryLean.SievePartition

end

section

namespace NumberTheoryLean.SieveTree

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

structure Data (V : Type*) [DecidableEq V] where
  children : V → Finset V
  retained : V → Finset V
  retained_subset : ∀ v, retained v ⊆ children v
  mass : V → ℤ
  survivors : V → ℤ
  survivors_nonneg : ∀ v, 0 ≤ survivors v
  partition : ∀ v, survivors v = mass v - ∑ w ∈ children v, survivors w
  stopLower : V → Bool

def bounds (D : Data V) : ℕ → V → ℤ × ℤ
  | 0, v => (D.survivors v, D.mass v)
  | n + 1, v =>
      (if D.stopLower v then D.survivors v
       else D.mass v - ∑ w ∈ D.children v, (bounds D n w).2,
       D.mass v - ∑ w ∈ D.retained v, (bounds D n w).1)

theorem survivors_le_mass (D : Data V) (v : V) :
    D.survivors v ≤ D.mass v := by
  have hsum : 0 ≤ ∑ w ∈ D.children v, D.survivors w :=
    Finset.sum_nonneg fun w _ => D.survivors_nonneg w
  have hid := D.partition v
  linarith

theorem bounds_correct (D : Data V) (n : ℕ) (v : V) :
    (bounds D n v).1 ≤ D.survivors v ∧
    D.survivors v ≤ (bounds D n v).2 := by
  induction n generalizing v with
  | zero =>
      exact ⟨le_refl _, survivors_le_mass D v⟩
  | succ n ih =>
      have hAll : (∑ w ∈ D.children v, D.survivors w) ≤
          ∑ w ∈ D.children v, (bounds D n w).2 :=
        Finset.sum_le_sum fun w _ => (ih w).2
      have hKept : (∑ w ∈ D.retained v, (bounds D n w).1) ≤
          ∑ w ∈ D.retained v, D.survivors w :=
        Finset.sum_le_sum fun w _ => (ih w).1
      have hSubset : (∑ w ∈ D.retained v, D.survivors w) ≤
          ∑ w ∈ D.children v, D.survivors w :=
        Finset.sum_le_sum_of_subset_of_nonneg (D.retained_subset v)
          (fun w _ _ => D.survivors_nonneg w)
      have hid := D.partition v
      constructor
      · simp only [bounds]
        split
        · exact le_refl _
        · linarith
      · simp only [bounds]
        linarith

theorem stopped_tree_lower_bound (D : Data V) (depth : ℕ) (root : V) :
    (bounds D depth root).1 ≤ D.survivors root :=
  (bounds_correct D depth root).1

theorem exact_lower_stop (D : Data V) (n : ℕ) (v : V)
    (h : D.stopLower v = true) :
    (bounds D (n + 1) v).1 = D.survivors v := by
  simp [bounds, h]

theorem leaf_mass_eq (D : Data V) (v : V) (h : D.children v = ∅) :
    D.mass v = D.survivors v := by
  simpa [h] using (D.partition v).symm

end NumberTheoryLean.SieveTree

end

section

namespace NumberTheoryLean.ResidueSieveTree

open scoped BigOperators
open SievePartition

abbrev Vertex := Finset ℕ × Finset ℕ

def child (v : Vertex) (p : ℕ) : Vertex :=
  (insert p v.1, v.2.filter fun q => q < p)

def children (v : Vertex) : Finset Vertex := v.2.image (child v)

noncomputable def retained (admissible : Vertex → ℕ → Prop) (v : Vertex) : Finset Vertex := by
  classical
  exact (v.2.filter (admissible v)).image (child v)

theorem retained_subset (admissible : Vertex → ℕ → Prop) (v : Vertex) :
    retained admissible v ⊆ children v := by
  classical
  exact Finset.image_subset_image (Finset.filter_subset _ _)

theorem child_injOn (v : Vertex) : Set.InjOn (child v) (v.2 : Set ℕ) := by
  intro p hp q hq heq
  have hsets := congrArg Prod.snd heq
  change v.2.filter (fun r => r < p) = v.2.filter (fun r => r < q) at hsets
  by_contra hne
  rcases lt_or_gt_of_ne hne with hpq | hqp
  · have hm : p ∈ v.2.filter (fun r => r < q) := Finset.mem_filter.mpr ⟨hp, hpq⟩
    rw [← hsets] at hm
    exact (lt_irrefl p) (Finset.mem_filter.mp hm).2
  · have hm : q ∈ v.2.filter (fun r => r < p) := Finset.mem_filter.mpr ⟨hq, hqp⟩
    rw [hsets] at hm
    exact (lt_irrefl q) (Finset.mem_filter.mp hm).2

theorem child_card_lt (v : Vertex) {p : ℕ} (hp : p ∈ v.2) :
    (child v p).2.card < v.2.card := by
  apply Finset.card_lt_card
  exact Finset.filter_ssubset.mpr ⟨p, hp, lt_irrefl p⟩

noncomputable def mass (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (v : Vertex) : ℤ :=
  (residueCandidates Y v.1 small a).card

noncomputable def survivorCount (Y : ℕ) (small : Finset ℕ)
    (a : ℕ → ℕ) (v : Vertex) : ℤ :=
  (survivors (residueCandidates Y v.1 small a) v.2 (residueBad a)).card

theorem survivorCount_nonneg (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (v : Vertex) :
    0 ≤ survivorCount Y small a v := Int.natCast_nonneg _

theorem partition (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (v : Vertex) :
    survivorCount Y small a v = mass Y small a v -
      ∑ w ∈ children v, survivorCount Y small a w := by
  classical
  rw [children, Finset.sum_image (child_injOn v)]
  exact residue_tree_identity Y v.1 small v.2 a

noncomputable def data (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ)
    (admissible : Vertex → ℕ → Prop) (stop : Vertex → Bool) : SieveTree.Data Vertex where
  children := children
  retained := retained admissible
  retained_subset := retained_subset admissible
  mass := mass Y small a
  survivors := survivorCount Y small a
  survivors_nonneg := survivorCount_nonneg Y small a
  partition := partition Y small a
  stopLower := stop

theorem bounds_correct (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ)
    (admissible : Vertex → ℕ → Prop) (stop : Vertex → Bool) (depth : ℕ) (v : Vertex) :
    (SieveTree.bounds (data Y small a admissible stop) depth v).1 ≤
      survivorCount Y small a v ∧
    survivorCount Y small a v ≤
      (SieveTree.bounds (data Y small a admissible stop) depth v).2 :=
  SieveTree.bounds_correct (data Y small a admissible stop) depth v

theorem stopped_tree_lower_bound (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ)
    (admissible : Vertex → ℕ → Prop) (stop : Vertex → Bool) (depth : ℕ) (v : Vertex) :
    (SieveTree.bounds (data Y small a admissible stop) depth v).1 ≤
      ((survivors (residueCandidates Y v.1 small a) v.2 (residueBad a)).card : ℤ) :=
  (bounds_correct Y small a admissible stop depth v).1

theorem bounds_succ_eq_of_card_le (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ)
    (admissible : Vertex → ℕ → Prop) (stop : Vertex → Bool) (depth : ℕ) (v : Vertex)
    (hdepth : v.2.card ≤ depth) :
    SieveTree.bounds (data Y small a admissible stop) (depth + 1) v =
      SieveTree.bounds (data Y small a admissible stop) depth v := by
  classical
  let D := data Y small a admissible stop
  change SieveTree.bounds D (depth + 1) v = SieveTree.bounds D depth v
  induction depth generalizing v with
  | zero =>
      have hP : v.2 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hdepth)
      have hc : children v = ∅ := by simp [children, hP]
      have hr : retained admissible v = ∅ := by
        apply Finset.subset_empty.mp
        simpa only [hc] using retained_subset admissible v
      have hS : survivorCount Y small a v = mass Y small a v := by
        simpa only [hc, Finset.sum_empty, sub_zero] using partition Y small a v
      simp [SieveTree.bounds, D, data, hc, hr, hS]
  | succ depth ih =>
      have hchild : ∀ w ∈ D.children v,
          SieveTree.bounds D (depth + 1) w = SieveTree.bounds D depth w := by
        intro w hw
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
        apply ih
        have hlt := child_card_lt v hp
        omega
      have hupper : (∑ w ∈ D.children v, (SieveTree.bounds D (depth + 1) w).2) =
          ∑ w ∈ D.children v, (SieveTree.bounds D depth w).2 := by
        apply Finset.sum_congr rfl
        intro w hw
        exact congrArg Prod.snd (hchild w hw)
      have hlower : (∑ w ∈ D.retained v, (SieveTree.bounds D (depth + 1) w).1) =
          ∑ w ∈ D.retained v, (SieveTree.bounds D depth w).1 := by
        apply Finset.sum_congr rfl
        intro w hw
        exact congrArg Prod.fst (hchild w (D.retained_subset v hw))
      conv_lhs => rw [SieveTree.bounds]
      conv_rhs => rw [SieveTree.bounds]
      rw [hupper, hlower]

theorem bounds_stabilize (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ)
    (admissible : Vertex → ℕ → Prop) (stop : Vertex → Bool) (v : Vertex) (extra : ℕ) :
    SieveTree.bounds (data Y small a admissible stop) (v.2.card + extra) v =
      SieveTree.bounds (data Y small a admissible stop) v.2.card v := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
      rw [Nat.add_succ, bounds_succ_eq_of_card_le Y small a admissible stop
        (v.2.card + extra) v (Nat.le_add_right _ _)]
      exact ih

end NumberTheoryLean.ResidueSieveTree

end

section

namespace ErdosInverseCounts
open NumberTheoryLean NumberTheoryLean.SievePartition

noncomputable def modulusCandidates (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  residueCandidates Y m.primeFactors small a

noncomputable def modulusCount (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) : ℤ :=
  (modulusCandidates Y small a m).card

theorem mem_modulusCandidates (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (m n : ℕ) :
    n ∈ modulusCandidates Y small a m ↔ 1 ≤ n ∧ n ≤ Y ∧
      (∀ p ∈ m.primeFactors,n % p = a p % p) ∧ ∀ p ∈ small,n % p ≠ a p % p := by
  exact mem_residueCandidates

theorem modulusCount_eq_mass (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) (P : Finset ℕ) :
    modulusCount Y small a m = ResidueSieveTree.mass Y small a (m.primeFactors,P) := rfl

theorem modulusCount_nonneg (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) :
    0 ≤ modulusCount Y small a m := Int.natCast_nonneg _

theorem modulusCandidates_prime_mul (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ)
    (p m : ℕ) (hp : Nat.Prime p) (hm : m ≠ 0) :
    modulusCandidates Y small a (p*m) = (modulusCandidates Y small a m).filter (residueBad a p) := by
  classical
  unfold modulusCandidates
  rw [Nat.primeFactors_mul hp.ne_zero hm,hp.primeFactors,Finset.singleton_union]
  exact residueCandidates_insert Y m.primeFactors small a p

theorem primeFactors_product (H : Finset ℕ) (hH : ∀ p ∈ H,Nat.Prime p) :
    (∏ p ∈ H,p).primeFactors = H := by
  classical
  revert hH
  induction H using Finset.induction_on with
  | empty => intro _;simp
  | @insert p H hp ih =>
      intro hH
      have hprime := hH p (Finset.mem_insert_self _ _)
      have hrest : ∀ q ∈ H,Nat.Prime q := fun q hq => hH q (Finset.mem_insert_of_mem hq)
      have hprod : (∏ q ∈ H,q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hrest q hq).ne_zero)
      rw [Finset.prod_insert hp,Nat.primeFactors_mul hprime.ne_zero hprod,hprime.primeFactors,
        ih hrest,Finset.singleton_union]

theorem modulusCount_product_eq_mass (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ)
    (H P : Finset ℕ) (hH : ∀ p ∈ H,Nat.Prime p) :
    modulusCount Y small a (∏ p ∈ H,p) = ResidueSieveTree.mass Y small a (H,P) := by
  rw [modulusCount_eq_mass Y small a _ P,primeFactors_product H hH]

end ErdosInverseCounts

end

section

namespace ErdosAlignedProgression
open ErdosInverseAlignment ErdosInverseHits ErdosInverseCounts

theorem aligned_den_coprime_prime (a : ℕ → ℕ) (r : ℚ) (p : ℕ) (hp : p.Prime)
    (ha : aligns (fun s => (a s : ℤ)) r p) : r.den.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (aligned_prime_not_dvd_den _ r hp ha)).symm

theorem aligned_den_coprime (a : ℕ → ℕ) (r : ℚ) (d : ℕ) (hd : Squarefree d)
    (ha : ∀ p ∈ d.primeFactors, aligns (fun s => (a s : ℤ)) r p) : r.den.Coprime d := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact Nat.Coprime.prod_right (fun p hp => aligned_den_coprime_prime a r p
    (Nat.prime_of_mem_primeFactors hp) (ha p hp))

theorem aligned_prime_hit_iff (a : ℕ → ℕ) (r : ℚ) (p t : ℕ) (hp : p.Prime)
    (ha : aligns (fun s => (a s : ℤ)) r p) :
    t % p = a p % p ↔ Int.ModEq (p : ℤ) ((r.den : ℤ)*(t : ℤ)) r.num := by
  let : Fact p.Prime := ⟨hp⟩
  have hD : (r.den : ZMod p) ≠ 0 := by
    intro h
    exact aligned_prime_not_dvd_den _ r hp ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
  change Nat.ModEq p t (a p) ↔ _
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_mul, Int.cast_natCast]
  change (t : ZMod p) = (a p : ZMod p) ↔ (r.den : ZMod p)*(t : ZMod p) = (r.num : ZMod p)
  have ha' : (r.den : ZMod p)*(a p : ZMod p) = (r.num : ZMod p) := by
    simpa only [aligns, Int.cast_natCast] using ha
  constructor
  · intro ht
    rw [ht]
    exact ha'
  · intro ht
    exact mul_left_cancel₀ hD (ht.trans ha'.symm)

theorem squarefree_int_modEq_iff (d : ℕ) (hd : Squarefree d) (x y : ℤ) :
    Int.ModEq (d : ℤ) x y ↔ ∀ p ∈ d.primeFactors, Int.ModEq (p : ℤ) x y := by
  simp only [Int.modEq_iff_dvd, Int.natCast_dvd]
  have h := modEq_prime_product_iff d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (y-x).natAbs 0
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  simpa only [Nat.modEq_zero_iff_dvd] using h

theorem required_hits_iff_parameter (a : ℕ → ℕ) (r : ℚ) (d t : ℕ) (hd : Squarefree d)
    (ha : ∀ p ∈ d.primeFactors, aligns (fun s => (a s : ℤ)) r p) :
    (∀ p ∈ d.primeFactors, t % p = a p % p) ↔
      ∃ m : ℤ, (r.den : ℤ)*(t : ℤ) = r.num+(d : ℤ)*m := by
  have hp : (∀ p ∈ d.primeFactors, t % p = a p % p) ↔
      ∀ p ∈ d.primeFactors, Int.ModEq (p : ℤ) ((r.den : ℤ)*(t : ℤ)) r.num := by
    exact forall_congr' (fun p => forall_congr' (fun h =>
      aligned_prime_hit_iff a r p t (Nat.prime_of_mem_primeFactors h) (ha p h)))
  rw [hp, ← squarefree_int_modEq_iff d hd, Int.modEq_comm, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩

end ErdosAlignedProgression

end

end J970

end OAI
end U39_14

section U39_15
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

lemma modFive_log_height_ge_half (t : ℝ) : 1 / 2 ≤ Real.log (|t| + 2) := by
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact hlog.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))

lemma modFive_physical_zero_height (χ : DirichletCharacter ℂ 5) (t : ℝ)
    {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    |(modFivePhysicalPoint t ρ).im| ≤ |t| + 2 := by
  have hn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
  have hi := (Complex.abs_im_le_norm ρ).trans hn
  have he : (modFivePhysicalPoint t ρ).im = t + (3 / 2 : ℝ) * ρ.im := by
    simp [modFivePhysicalPoint, Complex.mul_im]
  rw [he]
  calc
    _ ≤ |t| + |(3 / 2 : ℝ) * ρ.im| := abs_add_le _ _
    _ = |t| + (3 / 2 : ℝ) * |ρ.im| := by rw [abs_mul]; norm_num
    _ ≤ _ := by linarith

lemma modFive_physical_zero_log_height (χ : DirichletCharacter ℂ 5) (t : ℝ)
    {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    Real.log (|(modFivePhysicalPoint t ρ).im| + 2) ≤ 2 * Real.log (|t| + 2) := by
  calc
    _ ≤ Real.log ((|t| + 2) ^ 2) := by
      apply Real.log_le_log (by positivity)
      have h := modFive_physical_zero_height χ t hρ
      nlinarith [abs_nonneg t, sq_nonneg (|t|)]
    _ = _ := by rw [Real.log_pow]; norm_num

lemma modFive_zero_distance_of_strip {c : ℝ} (hc : 0 < c)
    (hfree : ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ),
      1 - c / Real.log (|t| + 2) ≤ β →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0)
    (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (t σ : ℝ)
    (hσ : 1 - c / (4 * Real.log (|t| + 2)) ≤ σ)
    {ρ : ℂ} (hρ : ρ ∈ modFiveNormalizedZeros χ t) :
    c / (6 * Real.log (|t| + 2)) ≤ ‖modFiveRealDiskPoint σ - ρ‖ := by
  let v := modFivePhysicalPoint t ρ
  have hzero : DirichletCharacter.LFunction χ ((v.re : ℂ) + Complex.I * (v.im : ℂ)) = 0 := by
    have he : (v.re : ℂ) + Complex.I * (v.im : ℂ) = v := by
      apply Complex.ext <;> simp
    rw [he]
    exact modFiveNormalizedZeros_physical_zero χ t hρ
  have hv : v.re < 1 - c / Real.log (|v.im| + 2) := by
    by_contra! h
    exact hfree χ hχ v.im v.re h hzero
  have hH := modFive_log_height_pos t
  have hvH := modFive_log_height_pos v.im
  have hlog := modFive_physical_zero_log_height χ t hρ
  have hinv : c / (2 * Real.log (|t| + 2)) ≤ c / Real.log (|v.im| + 2) :=
    div_le_div_of_nonneg_left hc.le hvH hlog
  have hgap : c / (4 * Real.log (|t| + 2)) ≤ σ - v.re := by
    have he : c / (2 * Real.log (|t| + 2)) = 2 * (c / (4 * Real.log (|t| + 2))) := by ring
    rw [he] at hinv
    linarith
  have hre : (modFiveRealDiskPoint σ - ρ).re = (2 / 3 : ℝ) * (σ - v.re) := by
    dsimp [modFiveRealDiskPoint, v, modFivePhysicalPoint]
    simp only [Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    norm_num
    ring
  calc
    _ = (2 / 3 : ℝ) * (c / (4 * Real.log (|t| + 2))) := by ring
    _ ≤ (2 / 3 : ℝ) * (σ - v.re) := mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ = (modFiveRealDiskPoint σ - ρ).re := hre.symm
    _ ≤ |(modFiveRealDiskPoint σ - ρ).re| := le_abs_self _
    _ ≤ _ := Complex.abs_re_le_norm _

end TwoPointCorrelations

end OAI
end U39_15

section U39_16
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem halasz_double_mean_value (k M₁ M₂ r s : ℕ) (hr : 1≤r) (hs : 1≤s)
    (γ δ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) (hδ : ∀ j,0≤δ j)
    (hδquarter : ∀ j,δ j≤1/4)
    (hphase : ∀ j,2*Real.pi*((r*M₁^(j.val+1):ℕ):ℝ)*δ j≤1) :
    (∏ j,δ j)^2*
      ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
        (halaszVinogradovCount r k M₁:ℝ)*(∏ j,2*δ j)*
          (halaszVinogradovCount s k M₂:ℝ)*
            ∏ j,min (2*((s*M₂^(j.val+1):ℕ):ℝ)+1)
              (8*((s*M₂^(j.val+1):ℕ):ℝ)*δ j+
                2*((s*M₂^(j.val+1):ℕ):ℝ)* |γ j| +8*δ j/ |γ j| +2) := by
  let α : Fin M₂ → Fin k → AddCircle (1:ℝ) := fun b =>
    halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))
  let S := (univ : Finset (Fin r → Fin M₁)).image (halaszVinogradovFrequency k)
  obtain ⟨ε,hε,hd⟩ := halasz_double_holder (univ : Finset (Fin M₂)) k M₁ r s hr hs α
  have hm := halasz_moment_sampling s S ε γ δ (fun b => (hε b).le) hγ hδ hδquarter (by
    intro m hm j
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    have hx : |(halaszVinogradovFrequency k x j:ℝ)|≤((r*M₁^(j.val+1):ℕ):ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast halasz_vinogradov_frequency_nonneg x j)]
      exact_mod_cast halasz_vinogradov_frequency_le x j
    have hpi : 0≤2*Real.pi*δ j := mul_nonneg (by positivity) (hδ j)
    nlinarith [mul_le_mul_of_nonneg_left hx hpi,hphase j])
  let C := (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
    (halaszVinogradovCount r k M₁:ℝ)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hd' :
      ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁ (α b)‖^(2*r*s)≤
        C*∑ m∈S,‖∑ b : Fin M₂,ε b*halaszVinogradovCharacter m (α b)‖^(2*s) := by
    simpa only [card_univ,Fintype.card_fin,C,S] using hd
  calc
    _ ≤ (∏ j,δ j)^2*(C*∑ m∈S,
          ‖∑ b : Fin M₂,ε b*halaszVinogradovCharacter m (α b)‖^(2*s)) :=
      mul_le_mul_of_nonneg_left hd' (sq_nonneg _)
    _ = C*((∏ j,δ j)^2*∑ m∈S,
          ‖∑ b : Fin M₂,ε b*halaszVinogradovCharacter m (α b)‖^(2*s)) := by ring
    _ ≤ C*((∏ j,2*δ j)*(halaszVinogradovCount s k M₂:ℝ)*
          ∏ j,min (2*((s*M₂^(j.val+1):ℕ):ℝ)+1)
            (8*((s*M₂^(j.val+1):ℕ):ℝ)*δ j+
              2*((s*M₂^(j.val+1):ℕ):ℝ)* |γ j| +8*δ j/ |γ j| +2)) :=
      mul_le_mul_of_nonneg_left hm hC
    _ = _ := by dsimp only [C]; ring

end TwoPointCorrelations

end OAI
end U39_16

section U39_17
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_residue_good_product (s k N p : ℕ) :
    halaszFiberEnergy
      (halaszResidueGoodTuples (N := N) (fun i : Fin k => i.castAdd s) p)
      (halaszVinogradovFrequency k) =
    halaszFiberEnergy
      ((univ.filter (fun z : Fin k → Fin N => Function.Injective
        (fun i => (((z i).val+1:ℕ):ZMod p))))×ˢ(univ : Finset (Fin s → Fin N)))
      (fun x j => halaszNatPowerFrequency k x.1 j+halaszNatPowerFrequency k x.2 j) := by
  let Z := (univ : Finset (Fin k → Fin N)).filter (fun z => Function.Injective
    (fun i => (((z i).val+1:ℕ):ZMod p)))
  let F := Z×ˢ(univ : Finset (Fin s → Fin N))
  let e := halaszTupleJoin k s N
  have himage : F.image e =
      halaszResidueGoodTuples (N := N) (fun i : Fin k => i.castAdd s) p := by
    ext x
    constructor
    · rintro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      have hzI := (mem_filter.mp (mem_product.mp hz).1).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simpa only [e,halaszTupleJoin,Equiv.coe_fn_mk,Fin.append_left] using hzI
    · intro hx
      refine mem_image.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
      exact (mem_filter.mp hx).2
  have hf (z : (Fin k → Fin N) × (Fin s → Fin N)) :
      halaszVinogradovFrequency k (e z) =
        (fun j => ((halaszNatPowerFrequency k z.1 j+
          halaszNatPowerFrequency k z.2 j:ℕ):ℤ)) := by
    funext j
    simp only [halaszVinogradovFrequency,e,halaszTupleJoin,Equiv.coe_fn_mk,
      Fin.sum_univ_add,Fin.append_left,Fin.append_right,halaszNatPowerFrequency,
      Nat.cast_add,Nat.cast_sum]
  have he := halasz_fiber_energy_transfer F e e.injective.injOn
    (fun z j => ((halaszNatPowerFrequency k z.1 j+
      halaszNatPowerFrequency k z.2 j:ℕ):ℤ)) (halaszVinogradovFrequency k)
    (fun z _ => hf z)
  rw [halasz_fiber_energy_natCast] at he
  convert he.symm using 1
  congr 1
  convert himage.symm using 1
  ext x
  simp only [mem_image]

theorem halasz_residue_good_moment {s k N p : ℕ} [Fact p.Prime]
    (hs : 0<s) (hk : 0<k) (hkp : k<p) (hNp : N<p^k) :
    halaszFiberEnergy
      (halaszResidueGoodTuples (N := N) (fun i : Fin k => i.castAdd s) p)
      (halaszVinogradovFrequency k) ≤
      p^(2*s)*((k^k*p^(k*(k-1)/2))*(N^k*halaszVinogradovCount s k (N/p+1))) := by
  rw [halasz_residue_good_product]
  have hk1 : k-1+1=k := Nat.sub_add_cancel hk
  have h := halasz_nonsingular_moment (s := s) (M := N) (r := k-1) hs hkp (by omega)
    (by simpa only [hk1] using hNp)
    ((univ : Finset (Fin k → Fin N)).filter (fun z => Function.Injective
      (fun i => (((z i).val+1:ℕ):ZMod p))))
    (fun z hz => (mem_filter.mp hz).2)
  simpa only [hk1] using h

end TwoPointCorrelations

end OAI
end U39_17

section U39_18
namespace OAI

namespace TwoPointCorrelations

lemma major_arc_boundary_rate {W q V H K : ℝ}
    (hW : 1 ≤ W) (hq : 1 ≤ q) (hqW : q ≤ W)
    (hK : (2*K+1)/V ≤ (W^4)⁻¹) (hH : W^3 ≤ H) :
    2*Real.sqrt q*(1+Real.log q)*q*((2*K+1)/V)+Real.sqrt q*q/H ≤ 3/W := by
  have hW0 : 0 < W := by linarith
  have hq0 : 0 < q := by linarith
  have hH0 : 0 < H := (pow_pos hW0 3).trans_le hH
  have hroot : Real.sqrt q ≤ W :=
    (Real.sqrt_le_self_iff.mpr (Or.inr hq)).trans hqW
  have hlog : 1+Real.log q ≤ W := by
    linarith [Real.log_le_sub_one_of_pos hq0]
  have hlog0 : 0 ≤ 1+Real.log q := by linarith [Real.log_nonneg hq]
  have hfirst : 2*Real.sqrt q*(1+Real.log q)*q*((2*K+1)/V) ≤ 2/W := by
    calc
      _ ≤ 2*Real.sqrt q*(1+Real.log q)*q*(W^4)⁻¹ :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ 2*W*W*W*(W^4)⁻¹ := by gcongr
      _ = _ := by field_simp
  have hsecond : Real.sqrt q*q/H ≤ 1/W := by
    apply (div_le_iff₀ hH0).mpr
    calc
      _ ≤ W*W := mul_le_mul hroot hqW hq0.le hW0.le
      _ ≤ (1/W)*H := by
        rw [div_mul_eq_mul_div,one_mul]
        apply (le_div_iff₀ hW0).mpr
        simpa only [pow_succ,pow_two,pow_zero,one_mul] using hH
  calc
    _ ≤ 2/W+1/W := add_le_add hfirst hsecond
    _ = _ := by ring

lemma major_arc_global_normalized {I C R W q V H K : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hW : 1 ≤ W) (hq : 1 ≤ q) (hqW : q ≤ W)
    (hV : 0 < V) (hK : (2*K+1)/V ≤ (W^4)⁻¹) (hH : W^3 ≤ H)
    (hi : I ≤ Real.sqrt q*((1+Real.log q)*
      (4*C*V*H*R+2*q*(2*K+1)*H)+q*V)) :
    I ≤ V*H*(4*C*(Real.sqrt W*(1+Real.log W))*R+3/W) := by
  have hW0 : 0 < W := by linarith
  have hH0 : 0 < H := (pow_pos hW0 3).trans_le hH
  have hq0 : 0 < q := by linarith
  have hweight : Real.sqrt q*(1+Real.log q) ≤ Real.sqrt W*(1+Real.log W) := by
    apply mul_le_mul (Real.sqrt_le_sqrt hqW)
      (by linarith [Real.log_le_log hq0 hqW])
      (by linarith [Real.log_nonneg hq]) (Real.sqrt_nonneg W)
  have hmain := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hweight (show 0 ≤ 4*C by positivity)) hR
  have herr := major_arc_boundary_rate hW hq hqW hK hH
  calc
    I ≤ Real.sqrt q*((1+Real.log q)*(4*C*V*H*R+2*q*(2*K+1)*H)+q*V) := hi
    _ = V*H*(4*C*(Real.sqrt q*(1+Real.log q))*R+
        (2*Real.sqrt q*(1+Real.log q)*q*((2*K+1)/V)+Real.sqrt q*q/H)) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hmain herr) (mul_nonneg hV.le hH0.le)

end TwoPointCorrelations

end OAI
end U39_18

section U39_19
namespace OAI

namespace TwoPointCorrelations

open Filter

noncomputable def majorArcWorkingLength (H : ℕ) (W : ℝ) : ℕ :=
  mrtWorkingLength H (W^(2/5:ℝ))

lemma major_arc_working_root {W : ℝ} (hW : 0 ≤ W) :
    Real.sqrt (W^(2/5:ℝ))=W^(1/5:ℝ) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hW]
  norm_num

lemma major_arc_working_length_le (H : ℕ) (W : ℝ) :
    majorArcWorkingLength H W ≤ H := mrt_working_length_upper

lemma major_arc_working_length_loglog {H : ℕ} {W : ℝ}
    (hW : 0 < W) (hH : (1:ℝ) < majorArcWorkingLength H W) :
    Real.log (Real.log (majorArcWorkingLength H W:ℝ)) ≤ (1/5:ℝ)*Real.log W := by
  have hh := mrt_working_length_loglog (Real.rpow_pos_of_pos hW (2/5)) hH
  rw [Real.log_rpow hW] at hh
  dsimp only [majorArcWorkingLength]
  linarith

lemma major_arc_working_length_exp_upper (H : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (majorArcWorkingLength H W:ℝ) ≤ Real.exp (W^(1/5:ℝ)) := by
  simpa only [majorArcWorkingLength,major_arc_working_root hW] using
    mrt_working_length_exp_upper H (W^(2/5:ℝ))

theorem major_arc_working_length_power (a : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ H : ℕ, 0 < H → 1 ≤ Real.log (H:ℝ) →
      W ≤ Real.log (H:ℝ)^5 → W^a ≤ (majorArcWorkingLength H W:ℝ) := by
  have ht : Tendsto (fun W:ℝ => W^(2/5:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually (mrt_working_cap_power (5*a)),
    mrt_working_original_power a,eventually_ge_atTop (1:ℝ)] with W hcap horiginal hW
  intro H hH hlog hWH
  have hW0 : 0 < W := by linarith
  have hc : W^a ≤ (mrtWorkingCap (W^(2/5:ℝ)):ℝ) := by
    apply le_trans _ hcap
    rw [← Real.rpow_mul_natCast hW0.le (2/5:ℝ) (5*a)]
    rw [show (2/5:ℝ)*(5*a:ℕ)=(2:ℝ)*a by push_cast; ring]
    rw [Real.rpow_mul_natCast hW0.le,Real.rpow_two]
    exact pow_le_pow_left₀ hW0.le (by nlinarith) a
  unfold majorArcWorkingLength mrtWorkingLength
  split_ifs
  · exact horiginal H (by exact_mod_cast hH) hlog hWH
  · exact hc

theorem major_arc_working_length_remainder :
    ∀ᶠ W : ℝ in atTop, ∀ H : ℕ,
      majorArcWorkingLength H W=H ∨
        (majorArcWorkingLength H W:ℝ)/H ≤ W^(-1/4:ℝ) := by
  have ht := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/5 by norm_num)).bound
    (show (0:ℝ)<2 by norm_num)
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with W ht hW
  simp only [Real.norm_eq_abs] at ht
  rw [abs_of_nonneg (Real.rpow_nonneg hW.le _)] at ht
  have hlog : Real.log W ≤ 2*W^(1/5:ℝ) := (le_abs_self _).trans ht
  intro H
  unfold majorArcWorkingLength mrtWorkingLength
  rw [major_arc_working_root hW.le]
  split_ifs with h
  · exact Or.inl rfl
  · right
    have hH : Real.exp (W^(1/5:ℝ)) ≤ (H:ℝ) := le_of_not_ge h
    have hH0 : (0:ℝ) < H := (Real.exp_pos _).trans_le hH
    calc
      _ ≤ Real.exp (W^(1/5:ℝ)/2)/(H:ℝ) := by
        apply div_le_div_of_nonneg_right _ hH0.le
        simpa only [major_arc_working_root hW.le] using mrt_working_cap_upper (W^(2/5:ℝ))
      _ ≤ Real.exp (W^(1/5:ℝ)/2)/Real.exp (W^(1/5:ℝ)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hH
      _ = Real.exp (-W^(1/5:ℝ)/2) := by rw [← Real.exp_sub]; congr 1; ring
      _ ≤ _ := by
        rw [Real.rpow_def_of_pos hW (-1/4:ℝ)]
        apply Real.exp_le_exp.mpr
        nlinarith

theorem major_arc_working_cap_log :
    ∀ᶠ W : ℝ in atTop, W^(1/5:ℝ)/4 ≤
      Real.log (mrtWorkingCap (W^(2/5:ℝ)):ℝ) := by
  have ht : Tendsto (fun W:ℝ => W^(2/5:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually mrt_working_cap_log,eventually_ge_atTop (0:ℝ)] with W hcap hW
  simpa only [major_arc_working_root hW] using hcap

end TwoPointCorrelations

end OAI
end U39_19

section U39_20
namespace OAI

namespace TwoPointCorrelations

lemma mrt_allowed_short_log {H : ℕ} (hH : 10 ≤ H) :
    1 ≤ Real.log (H:ℝ) := by
  have hHr : (10:ℝ) ≤ H := by exact_mod_cast hH
  have hh := Real.log_le_log (Real.exp_pos 1)
    (show Real.exp 1 ≤ (H:ℝ) by linarith [Real.exp_one_lt_three])
  simpa only [Real.log_exp] using hh

lemma mrt_large_parameter_logs {L M : ℝ} {H : ℕ} (hH : 10≤H)
    (hlarge : Real.exp 5 ≤ majorArcParameter L H M) :
    1 ≤ Real.log (H:ℝ) ∧ 1 ≤ Real.log (Real.log (H:ℝ)) := by
  have hLH := mrt_allowed_short_log hH
  have hp : (Real.exp 1)^5 ≤ (Real.log (H:ℝ))^5 := by
    calc
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ majorArcParameter L H M := hlarge
      _ ≤ _ := min_le_left _ _
  have he : Real.exp 1 ≤ Real.log (H:ℝ) :=
    (pow_le_pow_iff_left₀ (Real.exp_pos 1).le (by linarith) (by decide : 5≠0)).mp hp
  refine ⟨hLH,?_⟩
  have hh := Real.log_le_log (Real.exp_pos 1) he
  simpa only [Real.log_exp] using hh

lemma mrt_short_error_nonneg {X H : ℕ} (hH : 10 ≤ H) (hHX : H ≤ X) :
    0 ≤ mrtShortError X H := by
  have hLH := mrt_allowed_short_log hH
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  unfold mrtShortError
  exact add_nonneg
    (div_nonneg (Real.log_nonneg hLH) (by linarith))
    (Real.rpow_nonneg (Real.log_nonneg hX1) _)

lemma mrt_small_arc_parameter {X H : ℕ} {B M : ℝ}
    (hB : 2 ≤ B) (hH : 10 ≤ H) (hHX : H ≤ X)
    (hsmall : majorArcParameter (Real.log (X:ℝ)) H M ≤ B) :
    (H:ℝ) ≤ Real.exp (B^(125:ℕ)) ∨ Real.exp (M/3) ≤ B := by
  have hLH := mrt_allowed_short_log hH
  have hLX := mrt_allowed_short_log (hH.trans hHX)
  have hHp : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
  have hB1 : 1 ≤ B := by linarith
  have hconvert (hlog : Real.log (H:ℝ) ≤ B^(125:ℕ)) :
      (H:ℝ) ≤ Real.exp (B^(125:ℕ)) := by
    calc
      _ = Real.exp (Real.log (H:ℝ)) := (Real.exp_log hHp).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  simp only [majorArcParameter,min_le_iff] at hsmall
  rcases hsmall with hh | hx | hm
  · left
    apply hconvert
    exact (le_self_pow₀ hLH (by decide : 5 ≠ 0)).trans
      (hh.trans (le_self_pow₀ hB1 (by decide : 125 ≠ 0)))
  · left
    have hp : Real.log (X:ℝ) ≤ B^(125:ℕ) := by
      calc
        _ = ((Real.log (X:ℝ))^(1/125:ℝ))^(125:ℕ) := by
          rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0≤Real.log (X:ℝ))]
          norm_num
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hx 125
    apply hconvert
    exact (Real.log_le_log hHp (by exact_mod_cast hHX)).trans hp
  · exact Or.inr hm

lemma mrt_small_exponential_parameter {B M : ℝ} (hB : 2 ≤ B)
    (hM : Real.exp (M/3) ≤ B) :
    1 ≤ B*Real.exp (-M/20) := by
  have hB0 : 0<B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hm := Real.log_le_log (Real.exp_pos (M/3)) hM
  rw [Real.log_exp] at hm
  have he : Real.exp (-Real.log B) ≤ Real.exp (-M/20) :=
    Real.exp_le_exp.mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_left he hB0.le
  rw [Real.exp_neg,Real.exp_log hB0,mul_inv_cancel₀ hB0.ne'] at hh
  exact hh

theorem mrt_short_trivial_absorption (B₀ : ℝ) (X₀ : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ X H : ℕ, 10≤H → H≤X → ∀ M : ℝ,
      (majorArcParameter (Real.log (X:ℝ)) H M ≤ B₀ ∨ X≤X₀) →
      1 ≤ C*(Real.exp (-M/20)+mrtShortError X H) := by
  let B := max 2 B₀
  let Z := max 10 (max (Real.exp (B^(125:ℕ))) (X₀:ℝ))
  let K := Real.log Z/Real.log (Real.log (10:ℝ))
  have hB : 2≤B := le_max_left _ _
  have hZ : 10≤Z := le_max_left _ _
  have hK : 0≤K := div_nonneg
    (Real.log_nonneg (by linarith)) halasz_loglog_ten_pos.le
  refine ⟨K+B+1,by positivity,?_⟩
  intro X H hH hHX M hcase
  have hδ := mrt_short_error_nonneg hH hHX
  have hR : 0 ≤ Real.exp (-M/20)+mrtShortError X H := by positivity
  have hbound (hHZ : (H:ℝ)≤Z) :
      1 ≤ (K+B+1)*(Real.exp (-M/20)+mrtShortError X H) := by
    have hh := halasz_bounded_length_ratio hZ hH hHZ
    have hr : Real.log (Real.log (H:ℝ))/Real.log H ≤
        Real.exp (-M/20)+mrtShortError X H := by
      unfold mrtShortError
      linarith [Real.exp_pos (-M/20),
        Real.rpow_nonneg (Real.log_nonneg
          (show (1:ℝ)≤X by exact_mod_cast (show 1≤X by omega))) (-1/700:ℝ)]
    calc
      _ ≤ K*(Real.log (Real.log (H:ℝ))/Real.log H) := hh
      _ ≤ K*(Real.exp (-M/20)+mrtShortError X H) := mul_le_mul_of_nonneg_left hr hK
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR
  rcases hcase with hsmall | hX
  · rcases mrt_small_arc_parameter hB hH hHX
      (hsmall.trans (le_max_right _ _)) with hlength | hexp
    · apply hbound
      exact hlength.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hh := mrt_small_exponential_parameter hB hexp
      calc
        _ ≤ B*Real.exp (-M/20) := hh
        _ ≤ B*(Real.exp (-M/20)+mrtShortError X H) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR
  · apply hbound
    have hHXr : (H:ℝ)≤X₀ := by exact_mod_cast hHX.trans hX
    exact hHXr.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem mrt_short_trivial_cases (B₀ : ℝ) (X₀ : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ X H : ℕ, 10≤H → H≤X →
      ∀ F : ℕ → ℂ, OneBounded F → ∀ M : ℝ,
      (majorArcParameter (Real.log (X:ℝ)) H M ≤ B₀ ∨ X≤X₀) →
      ∀ α : ℝ, shortExponentialIntegral F X H α ≤
        C*(H:ℝ)*X*(Real.exp (-M/20)+mrtShortError X H) := by
  obtain ⟨C,hC,hbound⟩ := mrt_short_trivial_absorption B₀ X₀
  refine ⟨C,hC,?_⟩
  intro X H hH hHX F hF M hcase α
  have hh := mul_le_mul_of_nonneg_left (hbound X H hH hHX M hcase)
    (show 0≤(X:ℝ)*H by positivity)
  calc
    _ ≤ (X:ℝ)*H := minor_arc_short_integral_trivial F hF X H α
    _ ≤ _ := by convert hh using 1 <;> ring

end TwoPointCorrelations

end OAI
end U39_20

section U39_21
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

variable {q : ℕ} [NeZero q]

noncomputable def mrtCharacterSummatory (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod q)

noncomputable def mrtCharacterAbelKernel (χ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  mrtCharacterSummatory χ t * (t : ℂ) ^ (-(s + 1))

noncomputable def mrtCharacterAbelIntegral (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), mrtCharacterAbelKernel χ s t

omit [NeZero q] in
lemma mrtCharacterSummatory_measurable (χ : DirichletCharacter ℂ q) :
    Measurable (mrtCharacterSummatory χ) := by
  exact (measurable_from_nat (f := fun N => ∑ n ∈ Icc 1 N, χ (n : ZMod q))).comp
    Nat.measurable_floor

lemma mrtCharacterSummatory_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖mrtCharacterSummatory χ t‖ ≤ (q : ℝ) :=
  mrt_character_Icc_norm χ hχ ⌊t⌋₊

omit [NeZero q] in
lemma mrtCharacterAbelKernel_measurable (χ : DirichletCharacter ℂ q) (s : ℂ) :
    AEStronglyMeasurable (mrtCharacterAbelKernel χ s) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
  exact (mrtCharacterSummatory_measurable χ).aestronglyMeasurable.mul
    (hpow.aestronglyMeasurable measurableSet_Ioi)

lemma mrtCharacterAbelKernel_norm_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖mrtCharacterAbelKernel χ s t‖ ≤ (q : ℝ) * t ^ (-(s.re + 1)) := by
  rw [mrtCharacterAbelKernel, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.neg_re,
    Complex.add_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right (mrtCharacterSummatory_norm χ hχ t)
    (Real.rpow_nonneg (zero_lt_one.trans ht).le _)

theorem mrtCharacterAbelKernel_integrable (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (mrtCharacterAbelKernel χ s) (Set.Ioi (1 : ℝ)) := by
  have hmajor : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one).const_mul (q : ℝ)
  refine hmajor.mono' (mrtCharacterAbelKernel_measurable χ s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mrtCharacterAbelKernel_norm_le χ hχ s ht

lemma mrtCharacterAbelKernel_integral_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi (1 : ℝ), mrtCharacterAbelKernel χ s t‖ ≤ (q : ℝ) / s.re := by
  have hexp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), (q : ℝ) * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (q : ℝ))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mrtCharacterAbelKernel_norm_le χ hχ s ht
    _ = (q : ℝ) / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
      field_simp [ne_of_gt hs]
      ring

theorem mrtCharacterAbelIntegral_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖mrtCharacterAbelIntegral χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [mrtCharacterAbelIntegral, norm_mul]
  calc
    _ ≤ ‖s‖ * ((q : ℝ) / s.re) :=
      mul_le_mul_of_nonneg_left (mrtCharacterAbelKernel_integral_norm χ hχ hs) (norm_nonneg s)
    _ = _ := by ring

theorem mrtCharacterAbelIntegral_eq_LFunction (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    mrtCharacterAbelIntegral χ s = DirichletCharacter.LFunction χ s :=
  (mrt_character_LFunction_Abel χ hχ hs).symm

end TwoPointCorrelations

end OAI
end U39_21
