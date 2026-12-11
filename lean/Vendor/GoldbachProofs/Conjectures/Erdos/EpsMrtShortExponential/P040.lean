import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P020
import Conjectures.Erdos.EpsMrtShortExponential.P032
import Conjectures.Erdos.EpsMrtShortExponential.P038
import Conjectures.Erdos.EpsMrtShortExponential.P039

section U40_0
namespace OAI

namespace TwoPointCorrelations

open Finset ArithmeticFunction
open scoped Classical ComplexOrder

lemma mrt_character_zeta_coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ.zetaMul n = ∑ d ∈ n.divisors, χ (d : ZMod q) := by
  rw [DirichletCharacter.zetaMul, coe_zeta_mul_apply]
  apply sum_congr rfl
  intro d hd
  simp only [toArithmeticFunction, coe_mk,
    (Nat.pos_of_mem_divisors hd).ne', ↓reduceIte]

lemma mrt_quadratic_prime_square_coefficient {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (1 : ℂ) ≤ χ.zetaMul (p ^ (2 * k)) := by
  rw [mrt_character_zeta_coefficient, Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow, map_pow]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
  · simp [h]
  · simp only [h, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  · simp [h, neg_one_geom_sum]

theorem mrt_quadratic_square_coefficient {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (n : ℕ) (hn : n ≠ 0) :
    (1 : ℂ) ≤ χ.zetaMul (n ^ 2) := by
  have hall : ∀ n : ℕ, n ≠ 0 → (1 : ℂ) ≤ χ.zetaMul (n ^ 2) := by
    apply Nat.recOnPrimeCoprime
    · simp
    · intro p k hp _
      rw [← pow_mul, Nat.mul_comm k 2]
      exact mrt_quadratic_prime_square_coefficient χ hχ hp k
    · intro a b _ _ hab ha hb hne
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hne
      rw [mul_pow, χ.isMultiplicative_zetaMul.map_mul_of_coprime (hab.pow 2 2)]
      exact one_le_mul_of_one_le_of_one_le (ha ha0) (hb hb0)
  exact hall n hn

lemma mrt_quadratic_coefficient_im {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (n : ℕ) :
    (χ.zetaMul n).im = 0 :=
  (Complex.nonneg_iff.mp (DirichletCharacter.zetaMul_nonneg hχ n)).2.symm

lemma mrt_quadratic_coefficient_re_nonneg {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (n : ℕ) :
    0 ≤ (χ.zetaMul n).re :=
  (Complex.nonneg_iff.mp (DirichletCharacter.zetaMul_nonneg hχ n)).1

lemma mrt_quadratic_square_coefficient_re {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (n : ℕ) (hn : n ≠ 0) :
    1 ≤ (χ.zetaMul (n ^ 2)).re :=
  (Complex.le_def.mp (mrt_quadratic_square_coefficient χ hχ n hn)).1

lemma mrt_character_zeta_coefficient_norm {q : ℕ}
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ.zetaMul n‖ ≤ n := by
  rw [mrt_character_zeta_coefficient]
  calc
    _ ≤ ∑ d ∈ n.divisors, ‖χ (d : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := sum_le_sum (fun d _ => χ.norm_le_one _)
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n

end TwoPointCorrelations

end OAI
end U40_0

section U40_1
namespace OAI

namespace TwoPointCorrelations

open Finset Filter Set
open scoped Classical Topology

noncomputable def mrtQuadraticRemainder (u : ℝ) : ℝ :=
  u⁻¹ - (Real.exp u - 1)⁻¹

lemma mrt_quadratic_remainder_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ mrtQuadraticRemainder u := by
  have he : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  exact sub_nonneg.mpr (by simpa only [one_div] using one_div_le_one_div_of_le hu he)

lemma mrt_quadratic_remainder_le_inv {u : ℝ} (hu : 0 < u) :
    mrtQuadraticRemainder u ≤ u⁻¹ := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  exact sub_le_self _ (inv_nonneg.mpr he.le)

lemma mrt_quadratic_remainder_le_one {u : ℝ} (hu : 0 < u) :
    mrtQuadraticRemainder u ≤ 1 := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  have hprod : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  rw [hprod] at hm
  unfold mrtQuadraticRemainder
  rw [inv_eq_one_div, inv_eq_one_div]
  apply (sub_le_iff_le_add).mpr
  have hh : 1 + 1 / (Real.exp u - 1) = Real.exp u / (Real.exp u - 1) := by
    field_simp
    ring
  rw [hh]
  apply (div_le_div_iff₀ hu he).mpr
  nlinarith

lemma mrt_quadratic_exponential_square {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 * Real.exp u ≤ (Real.exp u - 1) ^ 2 := by
  let E := Real.exp (u / 2)
  have hE : 0 < E := Real.exp_pos _
  have hs := mul_le_mul_of_nonneg_right
    (Real.self_le_sinh_iff.mpr (show 0 ≤ u / 2 by positivity)) hE.le
  have he2 : E ^ 2 = Real.exp u := by
    dsimp only [E]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hei : Real.exp (-(u / 2)) * E = 1 := by
    dsimp only [E]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.sinh_eq] at hs
  have hlin : u * E ≤ Real.exp u - 1 := by
    dsimp only [E] at hs
    change Real.exp (u / 2) ^ 2 = _ at he2
    change Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 at hei
    dsimp only [E]
    nlinarith only [hs, he2, hei]
  have hsq := (sq_le_sq₀ (mul_nonneg hu hE.le)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu))).mpr hlin
  rwa [mul_pow, he2] at hsq

lemma mrt_quadratic_remainder_hasDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt mrtQuadraticRemainder
      (Real.exp u / (Real.exp u - 1) ^ 2 - 1 / u ^ 2) u := by
  have he : Real.exp u - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))
  have hh : HasDerivAt mrtQuadraticRemainder
      (-1 / u ^ 2 - -Real.exp u / (Real.exp u - 1) ^ 2) u :=
    ((hasDerivAt_id u).inv hu.ne').sub
    (((Real.hasDerivAt_exp u).sub_const 1).inv he)
  convert hh using 1
  ring

lemma mrt_quadratic_remainder_deriv_nonpos {u : ℝ} (hu : 0 < u) :
    Real.exp u / (Real.exp u - 1) ^ 2 - 1 / u ^ 2 ≤ 0 := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  apply sub_nonpos.mpr
  apply (div_le_div_iff₀ (sq_pos_of_pos he) (sq_pos_of_pos hu)).mpr
  simpa only [mul_one, one_mul, mul_comm] using mrt_quadratic_exponential_square hu.le

lemma mrt_quadratic_remainder_antitone : AntitoneOn mrtQuadraticRemainder (Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
  · exact fun u hu => (mrt_quadratic_remainder_hasDeriv hu).continuousAt.continuousWithinAt
  · intro u hu
    exact (mrt_quadratic_remainder_hasDeriv (by simpa using hu)).hasDerivWithinAt
  · intro u hu
    exact mrt_quadratic_remainder_deriv_nonpos (by simpa using hu)

lemma mrt_quadratic_remainder_tendsto : Tendsto mrtQuadraticRemainder atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact mrt_quadratic_remainder_nonneg hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact mrt_quadratic_remainder_le_inv hu

lemma mrt_antitone_weighted_prefix (a : ℕ → ℂ) (b : ℕ → ℝ) {Q : ℝ}
    (hQ : 0 ≤ Q) (hA : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ Q)
    (hb : ∀ n, 0 ≤ b n) (hanti : Antitone b) (N : ℕ) :
    ‖∑ i ∈ range N, (b i : ℂ) * a i‖ ≤ Q * b 0 := by
  cases N with
  | zero => simpa using mul_nonneg hQ (hb 0)
  | succ N =>
    have he : (∑ i ∈ range (N + 1), (b i : ℂ) * a i) =
        (b N : ℂ) * (∑ i ∈ range (N + 1), a i) -
          ∑ i ∈ range N, ((b (i + 1) - b i : ℝ) : ℂ) * (∑ j ∈ range (i + 1), a j) := by
      simpa only [Nat.add_sub_cancel, Complex.real_smul] using
        (sum_range_by_parts b a (N + 1))
    rw [he]
    calc
      _ ≤ ‖(b N : ℂ) * (∑ i ∈ range (N + 1), a i)‖ +
          ‖∑ i ∈ range N, ((b (i + 1) - b i : ℝ) : ℂ) * (∑ j ∈ range (i + 1), a j)‖ :=
        norm_sub_le _ _
      _ ≤ b N * Q + ∑ i ∈ range N, (b i - b (i + 1)) * Q := by
        apply add_le_add
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb N)]
          exact mul_le_mul_of_nonneg_left (hA (N + 1)) (hb N)
        · apply (norm_sum_le _ _).trans
          apply sum_le_sum
          intro i _
          have hi : b (i + 1) ≤ b i := hanti (Nat.le_succ i)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi)]
          have hh := mul_le_mul_of_nonneg_left (hA (i + 1)) (sub_nonneg.mpr hi)
          simpa only [neg_sub] using hh
      _ = Q * b 0 := by rw [← sum_mul, sum_range_sub']; ring

lemma mrt_quadratic_remainder_weighted_prefix (a : ℕ → ℂ) {Q t : ℝ}
    (hQ : 0 ≤ Q) (ht : 0 < t) (hA : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ Q) (N : ℕ) :
    ‖∑ i ∈ range N, (mrtQuadraticRemainder (t * (i + 1 : ℕ)) : ℂ) * a i‖ ≤ Q := by
  let b : ℕ → ℝ := fun i => mrtQuadraticRemainder (t * (i + 1 : ℕ))
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    exact mrt_quadratic_remainder_nonneg (mul_pos ht (by positivity))
  have hanti : Antitone b := by
    intro i j hij
    have hi0 : (0 : ℝ) < (i + 1 : ℕ) := by positivity
    have hj0 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hijR : ((i + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.add_le_add_right hij 1
    apply mrt_quadratic_remainder_antitone (mul_pos ht hi0) (mul_pos ht hj0)
    exact mul_le_mul_of_nonneg_left hijR ht.le
  exact (mrt_antitone_weighted_prefix a b hQ hA hb hanti N).trans
    (mul_le_of_le_one_right hQ (by simpa only [b, Nat.cast_zero, Nat.cast_add,
      Nat.cast_one, zero_add, mul_one] using
      mrt_quadratic_remainder_le_one ht))

end TwoPointCorrelations

end OAI
end U40_1

section U40_2
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

theorem minor_arc_dyadic_bilinear_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ (P : Finset ℕ) (X H : ℕ), 1 ≤ H → H ≤ X → R ≤ X →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ R ≤ p ∧ p ≤ 2 * R) →
      ∀ (a c : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      ∀ W : ℝ, 1 ≤ W → W ≤ (R : ℝ) → (R : ℝ) ≤ (H : ℝ) / W →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q → W ≤ (q : ℝ) → (q : ℝ) ≤ (H : ℝ) / W →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ k ∈ range X, ‖minorArcBilinearWindow P ((X + H) / R + 1) H 1 a c α k‖) ^ 4 ≤
        C * (X : ℝ) ^ 4 * (H : ℝ) ^ 4 * (1 + Real.log (2 * (H : ℝ))) /
          (W * Real.log (R : ℝ) ^ 4) := by
  obtain ⟨C, hC, hbound⟩ := minor_arc_bilinear_sieve
  refine ⟨1728 * C, by positivity, ?_⟩
  have hb : ∀ᶠ R : ℕ in atTop, _ :=
    tendsto_natCast_atTop_atTop.eventually hbound
  filter_upwards [hb, eventually_ge_atTop 2] with R hbound hR
  intro P X H hH hHX hRX hP a c ha hc W hW hWR hRH r q hq hWq hqH α hcop happ
  have hR0 : 0 < R := by omega
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (R : ℝ) ≤ p ∧ p ≤ 2 * R := by
    intro p hp
    exact ⟨(hP p hp).1, (hP p hp).2.1, by exact_mod_cast (hP p hp).2.2.1,
      (hP p hp).2.2.2⟩
  have hbil := hbound P (2 * R) X ((X + H) / R + 1) H 1 (by norm_num) hp
    (by simp) a c (fun m _ => ha m) hc W hW hWR hRH
    r q hq hWq hqH α hcop happ
  have hlog : 0 ≤ 1 + Real.log (2 * (H : ℝ)) := by
    have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hh : 1 ≤ 2 * (H : ℝ) := by linarith
    linarith [Real.log_nonneg hh]
  have hK : 0 ≤ (1 + Real.log (2 * (H : ℝ))) / (W * Real.log (R : ℝ) ^ 4) :=
    div_nonneg hlog (mul_nonneg (by linarith) (by positivity))
  have hcore := mul_le_mul_of_nonneg_left
    (minor_arc_cofactor_total_bound X H R hR0 hRX hHX hH) hC.le
  have hfinal := mul_le_mul_of_nonneg_right hcore hK
  apply hbil.trans
  convert hfinal using 1 <;> ring

end TwoPointCorrelations

end OAI
end U40_2

section U40_3
namespace OAI

namespace J970

section

namespace NumberTheoryLean.LargePrimeDeletion

open scoped BigOperators

def cutoffPrimes (z : ℕ) : Finset ℕ :=
  (Finset.range (z + 1)).filter Nat.Prime

@[simp] theorem mem_cutoffPrimes {p z : ℕ} :
    p ∈ cutoffPrimes z ↔ p.Prime ∧ p ≤ z := by
  simp only [cutoffPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]

def largePrimeFactors (n z : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => z < p

@[simp] theorem mem_largePrimeFactors {n z p : ℕ} :
    p ∈ largePrimeFactors n z ↔ p ∈ n.primeFactors ∧ z < p := by
  simp [largePrimeFactors]

noncomputable def deletionCell (C : Finset ℕ) (a : ℤ) (q : ℕ) : Finset ℕ := by
  classical
  exact C.filter fun i => (q : ℤ) ∣ a + i

@[simp] theorem mem_deletionCell {C : Finset ℕ} {a : ℤ} {q i : ℕ} :
    i ∈ deletionCell C a q ↔ i ∈ C ∧ (q : ℤ) ∣ a + i := by
  classical
  simp [deletionCell]

def divisibilityResidue (a : ℤ) (q : ℕ) : ℕ := ((-a) % q).toNat

theorem divisibility_iff_modEq (a : ℤ) {q : ℕ} (hq : 0 < q) (i : ℕ) :
    (q : ℤ) ∣ a + i ↔ Nat.ModEq q i (divisibilityResidue a q) := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hr : ((divisibilityResidue a q : ℕ) : ℤ) = (-a) % q := by
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hqz))
  rw [← Int.natCast_modEq_iff, hr, Int.ModEq, Int.emod_emod, ← Int.ModEq,
    Int.modEq_iff_dvd]
  have heq : -a - (i : ℤ) = -(a + i) := by ring
  rw [heq, Int.dvd_neg]

theorem card_deletionCell_range (Y : ℕ) (a : ℤ) {q : ℕ} (hq : 0 < q) :
    (deletionCell (Finset.range Y) a q).card =
      Y / q + if divisibilityResidue a q % q < Y % q then 1 else 0 := by
  classical
  unfold deletionCell
  simp_rw [divisibility_iff_modEq a hq]
  rw [← Nat.count_eq_card_filter_range]
  exact Nat.count_modEq_card Y hq (divisibilityResidue a q)

theorem card_deletionCell_le_div_add_one {Y : ℕ} (a : ℤ)
    (C : Finset ℕ) (hC : C ⊆ Finset.range Y) {q : ℕ} (hq : 0 < q) :
    (deletionCell C a q).card ≤ Y / q + 1 := by
  classical
  have hsub : deletionCell C a q ⊆ deletionCell (Finset.range Y) a q := by
    intro i hi
    obtain ⟨hiC, hdiv⟩ := mem_deletionCell.mp hi
    exact mem_deletionCell.mpr ⟨hC hiC, hdiv⟩
  have hcount := Finset.card_le_card hsub
  rw [card_deletionCell_range Y a hq] at hcount
  split_ifs at hcount <;> omega

theorem card_deletionCell_le_real_div_add_one {Y : ℕ} (a : ℤ)
    (C : Finset ℕ) (hC : C ⊆ Finset.range Y) {q : ℕ} (hq : 0 < q) :
    ((deletionCell C a q).card : ℝ) ≤ (Y : ℝ) / q + 1 := by
  calc
    ((deletionCell C a q).card : ℝ) ≤ ((Y / q + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_deletionCell_le_div_add_one a C hC hq
    _ ≤ (Y : ℝ) / q + 1 := by
      push_cast
      exact add_le_add (show ((Y / q : ℕ) : ℝ) ≤ (Y : ℝ) / q from Nat.cast_div_le) le_rfl

noncomputable def cutoffSurvivors (Y z : ℕ) (residue : ℕ → ℕ) : Finset ℕ :=
  SievePartition.survivors (Finset.range Y) (cutoffPrimes z)
    (SievePartition.residueBad residue)

@[simp] theorem mem_cutoffSurvivors {Y z i : ℕ} {residue : ℕ → ℕ} :
    i ∈ cutoffSurvivors Y z residue ↔
      i < Y ∧ ∀ p, p.Prime → p ≤ z → i % p ≠ residue p % p := by
  classical
  simp only [cutoffSurvivors, SievePartition.mem_survivors, Finset.mem_range,
    mem_cutoffPrimes, SievePartition.residueBad]
  tauto

def CompatibleSmallResidues (n z : ℕ) (a : ℤ) (residue : ℕ → ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ≤ z → residue p % p = divisibilityResidue a p % p

theorem divisibilityResidues_compatible (n z : ℕ) (a : ℤ) :
    CompatibleSmallResidues n z a (divisibilityResidue a) := by
  intro p _ _
  rfl

theorem cutoffSurvivors_avoid_small {Y n z : ℕ} {a : ℤ} {residue : ℕ → ℕ}
    (hcompat : CompatibleSmallResidues n z a residue) :
    ∀ i ∈ cutoffSurvivors Y z residue, ∀ p ∈ n.primeFactors,
      p ≤ z → ¬ (p : ℤ) ∣ a + i := by
  intro i hi p hp hpz hdiv
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have hres := (divisibility_iff_modEq a hprime.pos i).mp hdiv
  have hav := (mem_cutoffSurvivors.mp hi).2 p hprime hpz
  apply hav
  rw [hcompat p hp hpz]
  exact hres

noncomputable def coprimeOffsets (Y n : ℕ) (a : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range Y).filter fun i => (a + i).natAbs.Coprime n

@[simp] theorem mem_coprimeOffsets {Y n i : ℕ} {a : ℤ} :
    i ∈ coprimeOffsets Y n a ↔ i < Y ∧ (a + i).natAbs.Coprime n := by
  classical
  simp [coprimeOffsets]

theorem coprime_iff_avoid_primeFactors {n : ℕ} (hn : 0 < n) (x : ℤ) :
    x.natAbs.Coprime n ↔ ∀ p ∈ n.primeFactors, ¬ (p : ℤ) ∣ x := by
  constructor
  · intro hc p hp hpx
    obtain ⟨hprime, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    have hpx' : p ∣ x.natAbs := Int.natCast_dvd.mp hpx
    exact hprime.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd hpx' hpn)
  · intro hav
    apply Nat.coprime_of_dvd
    intro p hp hpx hpn
    exact hav p (Nat.mem_primeFactors.mpr ⟨hp, hpn, ne_of_gt hn⟩)
      (Int.natCast_dvd.mpr hpx)

theorem candidate_subset_coprime_union_deletions
    {Y n z : ℕ} (hn : 0 < n) (a : ℤ) (C : Finset ℕ)
    (hC : C ⊆ Finset.range Y)
    (hsmall : ∀ i ∈ C, ∀ p ∈ n.primeFactors, p ≤ z → ¬ (p : ℤ) ∣ a + i) :
    C ⊆ coprimeOffsets Y n a ∪
      (largePrimeFactors n z).biUnion (deletionCell C a) := by
  classical
  intro i hi
  by_cases hcop : (a + i).natAbs.Coprime n
  · exact Finset.mem_union_left _ (mem_coprimeOffsets.mpr
      ⟨Finset.mem_range.mp (hC hi), hcop⟩)
  · have hbad : ∃ p ∈ n.primeFactors, (p : ℤ) ∣ a + i := by
      by_contra h
      apply hcop
      rw [coprime_iff_avoid_primeFactors hn]
      intro p hp hpi
      exact h ⟨p, hp, hpi⟩
    obtain ⟨p, hp, hpi⟩ := hbad
    have hlarge : z < p := lt_of_not_ge (fun hpz => hsmall i hi p hp hpz hpi)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p, mem_largePrimeFactors.mpr ⟨hp, hlarge⟩, mem_deletionCell.mpr ⟨hi, hpi⟩⟩)

theorem card_le_coprime_add_large_deletions
    {Y n z : ℕ} (hn : 0 < n) (a : ℤ) (C : Finset ℕ)
    (hC : C ⊆ Finset.range Y)
    (hsmall : ∀ i ∈ C, ∀ p ∈ n.primeFactors, p ≤ z → ¬ (p : ℤ) ∣ a + i) :
    C.card ≤ (coprimeOffsets Y n a).card +
      ∑ q ∈ largePrimeFactors n z, (deletionCell C a q).card := by
  classical
  calc
    C.card ≤ (coprimeOffsets Y n a ∪
        (largePrimeFactors n z).biUnion (deletionCell C a)).card :=
      Finset.card_le_card (candidate_subset_coprime_union_deletions hn a C hC hsmall)
    _ ≤ (coprimeOffsets Y n a).card +
        ((largePrimeFactors n z).biUnion (deletionCell C a)).card := Finset.card_union_le _ _
    _ ≤ (coprimeOffsets Y n a).card +
        ∑ q ∈ largePrimeFactors n z, (deletionCell C a q).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _

theorem exists_coprime_of_survivor_budget
    {Y n z k : ℕ} (hn : 0 < n) (hcard : n.primeFactors.card ≤ k)
    (a : ℤ) (C : Finset ℕ) (hC : C ⊆ Finset.range Y)
    (hsmall : ∀ i ∈ C, ∀ p ∈ n.primeFactors, p ≤ z → ¬ (p : ℤ) ∣ a + i)
    {R : ℝ} (hR : 0 ≤ R)
    (hupper : ∀ q ∈ largePrimeFactors n z, ((deletionCell C a q).card : ℝ) ≤ R)
    (hbudget : (k : ℝ) * R < C.card) :
    ∃ i : ℕ, i < Y ∧ (a + i).natAbs.Coprime n := by
  classical
  have hlargecard : (largePrimeFactors n z).card ≤ k :=
    (Finset.card_filter_le _ _).trans hcard
  have hsum : (∑ q ∈ largePrimeFactors n z, ((deletionCell C a q).card : ℝ)) ≤
      (k : ℝ) * R := by
    calc
      _ ≤ ∑ _q ∈ largePrimeFactors n z, R := Finset.sum_le_sum hupper
      _ = ((largePrimeFactors n z).card : ℝ) * R := by simp
      _ ≤ (k : ℝ) * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hlargecard) hR
  have hcountR : (C.card : ℝ) ≤ ((coprimeOffsets Y n a).card : ℝ) +
      ∑ q ∈ largePrimeFactors n z, ((deletionCell C a q).card : ℝ) := by
    exact_mod_cast card_le_coprime_add_large_deletions hn a C hC hsmall
  have hpos : 0 < (coprimeOffsets Y n a).card := by
    have hposR : (0 : ℝ) < (coprimeOffsets Y n a).card := by linarith
    exact_mod_cast hposR
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i, mem_coprimeOffsets.mp hi⟩

theorem large_deletionCell_le_cutoff {Y z : ℕ} (a : ℤ)
    (C : Finset ℕ) (hC : C ⊆ Finset.range Y) {q : ℕ} (hqz : z < q) :
    ((deletionCell C a q).card : ℝ) ≤ (Y : ℝ) / (z + 1) + 1 := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le z) hqz
  have hzq : (z : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hqz
  have hz : (0 : ℝ) < (z : ℝ) + 1 := by positivity
  calc
    ((deletionCell C a q).card : ℝ) ≤ (Y : ℝ) / q + 1 :=
      card_deletionCell_le_real_div_add_one a C hC hq
    _ ≤ (Y : ℝ) / (z + 1) + 1 := by
      exact add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg Y) hz hzq) le_rfl

theorem sum_large_deletions_le_elementary {Y n z k : ℕ}
    (hcard : n.primeFactors.card ≤ k) (a : ℤ)
    (C : Finset ℕ) (hC : C ⊆ Finset.range Y) :
    (∑ q ∈ largePrimeFactors n z, ((deletionCell C a q).card : ℝ)) ≤
      (k : ℝ) * ((Y : ℝ) / (z + 1) + 1) := by
  have hlargecard : (largePrimeFactors n z).card ≤ k :=
    (Finset.card_filter_le _ _).trans hcard
  calc
    _ ≤ ∑ _q ∈ largePrimeFactors n z, ((Y : ℝ) / (z + 1) + 1) := by
      apply Finset.sum_le_sum
      intro q hq
      exact large_deletionCell_le_cutoff a C hC (mem_largePrimeFactors.mp hq).2
    _ = ((largePrimeFactors n z).card : ℝ) * ((Y : ℝ) / (z + 1) + 1) := by simp [mul_add]
    _ ≤ (k : ℝ) * ((Y : ℝ) / (z + 1) + 1) := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hlargecard)
      positivity

theorem exists_coprime_of_cutoff_estimates
    {Y n z k : ℕ} (hn : 0 < n) (hcard : n.primeFactors.card ≤ k)
    (a : ℤ) (residue : ℕ → ℕ)
    (hcompat : CompatibleSmallResidues n z a residue)
    {S R : ℝ} (hR : 0 ≤ R)
    (hlower : S ≤ (cutoffSurvivors Y z residue).card)
    (hupper : ∀ q ∈ largePrimeFactors n z,
      ((deletionCell (cutoffSurvivors Y z residue) a q).card : ℝ) ≤ R)
    (hbudget : (k : ℝ) * R < S) :
    ∃ i : ℕ, i < Y ∧ (a + i).natAbs.Coprime n := by
  apply exists_coprime_of_survivor_budget hn hcard a (cutoffSurvivors Y z residue)
  · intro i hi
    exact Finset.mem_range.mpr (mem_cutoffSurvivors.mp hi).1
  · exact cutoffSurvivors_avoid_small hcompat
  · exact hR
  · exact hupper
  · exact hbudget.trans_le hlower

theorem isJacobsthalBound_of_cutoff_estimates
    (Y z k : ℕ) {S R : ℝ} (hR : 0 ≤ R)
    (hlower : ∀ residue : ℕ → ℕ, S ≤ (cutoffSurvivors Y z residue).card)
    (hupper : ∀ (residue : ℕ → ℕ) (a : ℤ) (q : ℕ), q.Prime → z < q →
      ((deletionCell (cutoffSurvivors Y z residue) a q).card : ℝ) ≤ R)
    (hbudget : (k : ℝ) * R < S) :
    Targets.IsJacobsthalBound k Y := by
  intro n hn hcard a
  apply exists_coprime_of_cutoff_estimates hn hcard a (divisibilityResidue a)
    (divisibilityResidues_compatible n z a) hR (hlower _)
  · intro q hq
    obtain ⟨hqn, hqz⟩ := mem_largePrimeFactors.mp hq
    exact hupper _ a q (Nat.mem_primeFactors.mp hqn).1 hqz
  · exact hbudget

end NumberTheoryLean.LargePrimeDeletion

end

end J970

end OAI
end U40_3

section U40_4
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

theorem modFive_logderiv_strip_bound : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t σ : ℝ),
      1 - c / Real.log (|t| + 2) ≤ σ → σ ≤ 2 →
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
          C * Real.log (|t| + 2) ^ 2 := by
  obtain ⟨c0, hc0, hfree0⟩ := modFive_nonprincipal_zero_free
  let c := min c0 (1 / 4)
  have hc : 0 < c := lt_min hc0 (by norm_num)
  have hcsmall : c ≤ 1 / 4 := min_le_right _ _
  have hfree : ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ),
      1 - c / Real.log (|t| + 2) ≤ β →
      DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    intro χ hχ t β hβ
    apply hfree0 χ hχ t β
    have hd := div_le_div_of_nonneg_right (min_le_left c0 (1 / 4))
      (modFive_log_height_pos t).le
    linarith
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let A := Real.log (16 * modFiveInverseConstant) / Real.log 2 + 1
  have hA : 0 < A := by
    have hK : 1 ≤ modFiveInverseConstant := by
      unfold modFiveInverseConstant
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
    have hlog : 0 ≤ Real.log (16 * modFiveInverseConstant) := Real.log_nonneg (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [A]
    positivity
  let C := A * (2 * modFiveLogDerivativeConstant + 6 * P / c)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hA (add_pos (mul_pos (by norm_num) modFiveLogDerivativeConstant_pos)
      (div_pos (mul_pos (by norm_num) hP) hc))
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro χ hχ t σ hσ hσ2
  let H := Real.log (|t| + 2)
  have hH : 0 < H := modFive_log_height_pos t
  have hHhalf : 1 / 2 ≤ H := modFive_log_height_ge_half t
  have hσ' : 1 - c / (4 * H) ≤ σ := by
    have he : (c / 4) / H = c / (4 * H) := by ring
    change 1 - (c / 4) / H ≤ σ at hσ
    rwa [he] at hσ
  have hsmall : c / (4 * H) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * H)).mpr
    nlinarith
  have hσlow : 7 / 8 ≤ σ := by linarith
  have hne : DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    apply hfree χ hχ t σ
    have hi : c / (4 * H) ≤ c / H :=
      div_le_div_of_nonneg_left hc.le hH (by linarith)
    linarith
  refine ⟨hne, ?_⟩
  let z := modFiveRealDiskPoint σ
  have hz : ‖z‖ ≤ 3 / 4 := by
    rw [show z = modFiveRealDiskPoint σ from rfl, modFiveRealDiskPoint,
      Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  have hp : DirichletCharacter.LFunction χ (modFivePhysicalPoint t z) ≠ 0 := by
    rwa [modFivePhysicalPoint_real]
  have hn : modFiveNormalizedLFunction χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have hd : ∀ ρ ∈ modFiveNormalizedZeros χ t, c / (6 * H) ≤ ‖z - ρ‖ := by
    intro ρ hρ
    exact modFive_zero_distance_of_strip hc hfree χ hχ t σ hσ' hρ
  have he := modFive_normalized_logderiv_norm χ hχ t hz hn
    (show 0 < c / (6 * H) by positivity) hd
  have hcoef : 0 ≤ modFiveLogDerivativeConstant + P / (c / (6 * H)) := by
    exact add_nonneg modFiveLogDerivativeConstant_pos.le (div_nonneg hP.le (by positivity))
  have hlog := mul_le_mul_of_nonneg_left (modFive_log_disk_growth t) hcoef
  have htotal := he.trans hlog
  have hrecip : P / (c / (6 * H)) = (6 * P / c) * H := by
    field_simp
  change _ ≤ (modFiveLogDerivativeConstant + P / (c / (6 * H))) * (A * H) at htotal
  rw [hrecip] at htotal
  have hlinear : H ≤ 2 * H ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlinear
    (mul_nonneg hA.le modFiveLogDerivativeConstant_pos.le)
  have htotal' : ‖deriv (modFiveNormalizedLFunction χ t) z /
      modFiveNormalizedLFunction χ t z‖ ≤ C * H ^ 2 := by
    dsimp [C]
    nlinarith only [htotal, hmul]
  rw [modFiveNormalized_logderiv_eq χ hχ t z hp, norm_mul, modFivePhysicalPoint_real] at htotal'
  norm_num at htotal'
  apply (le_mul_of_one_le_left (norm_nonneg _)
    (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans
  simpa only [norm_div] using htotal'

end TwoPointCorrelations

end OAI
end U40_4

section U40_5
namespace OAI

namespace TwoPointCorrelations

open Finset

noncomputable def halaszDoubleWindow {k : ℕ} (r M : ℕ) (j : Fin k) : ℝ :=
  1/(16*(r:ℝ)*(M:ℝ)^(j.val+1))

lemma halasz_double_window_pos {k r M : ℕ} (hr : 1≤r) (hM : 1≤M) (j : Fin k) :
    0<halaszDoubleWindow r M j := by
  have hrR : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hMR : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  unfold halaszDoubleWindow
  positivity

lemma halasz_double_window_small {k r M : ℕ} (hr : 1≤r) (hM : 1≤M) (j : Fin k) :
    halaszDoubleWindow r M j≤1/4 := by
  have hrR : 1≤(r:ℝ) := by exact_mod_cast hr
  have hMR : 1≤(M:ℝ) := by exact_mod_cast hM
  have hp : 1≤(M:ℝ)^(j.val+1) := one_le_pow₀ hMR
  have hd : 16≤16*(r:ℝ)*(M:ℝ)^(j.val+1) := by nlinarith
  unfold halaszDoubleWindow
  apply (div_le_iff₀ (by linarith : 0<16*(r:ℝ)*(M:ℝ)^(j.val+1))).mpr
  linarith

lemma halasz_double_window_phase {k r M : ℕ} (hr : 1≤r) (hM : 1≤M) (j : Fin k) :
    2*Real.pi*((r*M^(j.val+1):ℕ):ℝ)*halaszDoubleWindow r M j≤1 := by
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have he : 2*Real.pi*((r*M^(j.val+1):ℕ):ℝ)*halaszDoubleWindow r M j=Real.pi/8 := by
    unfold halaszDoubleWindow
    push_cast
    field_simp [hr0,hM0]
    ring
  rw [he]
  linarith [Real.pi_lt_four]

lemma halasz_double_window_product {k r M : ℕ} (hr : 1≤r) (hM : 1≤M) :
    (∏ j : Fin k,halaszDoubleWindow r M j)*
      ((16*(r:ℝ))^k*(M:ℝ)^(∑ j : Fin k, (j.val+1)))=1 := by
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have he (j : Fin k) : halaszDoubleWindow r M j*(16*(r:ℝ)*(M:ℝ)^(j.val+1))=1 := by
    unfold halaszDoubleWindow
    exact one_div_mul_cancel (mul_ne_zero (mul_ne_zero (by norm_num) hr0) (pow_ne_zero _ hM0))
  calc
    _ = (∏ j : Fin k,halaszDoubleWindow r M j)*
        (∏ j : Fin k,16*(r:ℝ)*(M:ℝ)^(j.val+1)) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
    _ = ∏ j : Fin k,halaszDoubleWindow r M j*(16*(r:ℝ)*(M:ℝ)^(j.val+1)) :=
      (prod_mul_distrib).symm
    _ = 1 := by simp only [he,prod_const_one]

end TwoPointCorrelations

end OAI
end U40_5

section U40_6
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_distinct_moment_total {s k m N ℓ : ℕ} (hs : 0<s) (hk : 2≤k)
    (hm : m=s+k) (L : Fin ℓ → Fin m) (hL : Function.Injective L)
    (hN : (4*(ℓ:ℝ)^2)^2<(N:ℝ)) :
    halaszVinogradovCount m k N ≤
      2*halaszFiberEnergy (halaszGoodLongTuples (N := N) L) (halaszVinogradovFrequency k) := by
  obtain ⟨n,hn⟩ : ∃ n, m=n+2 := ⟨m-2,by omega⟩
  have hnk : n+2=s+k := hn.symm.trans hm
  clear hm
  subst m
  exact halasz_distinct_moment hs hk hnk L hL hN

theorem halasz_vinogradov_prime_sum {s k N R : ℕ} (hs : 0<s) (hk : 2≤k)
    (hsize : (4*(k:ℝ)^2)^2<(N:ℝ)) (hkR : k<R) (hNR : N<R^k)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ R≤p)
    (hcard : 2*(k^2*k)<P.card) :
    halaszVinogradovCount (k+s) k N ≤
      2*∑ p∈P, p^(2*s)*((k^k*p^(k*(k-1)/2))*
        (N^k*halaszVinogradovCount s k (N/p+1))) := by
  let L : Fin k → Fin (k+s) := fun i => i.castAdd s
  have hL : Function.Injective L := Fin.castAdd_injective k s
  have hD := halasz_distinct_moment_total hs hk (Nat.add_comm k s) L hL hsize
  have hC := halasz_distinct_energy_prime_cover (k := k) (N := N)
    (by omega : 0<R) hNR.le P hP hcard L
  apply hD.trans
  apply Nat.mul_le_mul_left 2
  apply hC.trans
  apply sum_le_sum
  intro p hp
  have : Fact p.Prime := ⟨(hP p hp).1⟩
  have hNp : N<p^k := hNR.trans_le (Nat.pow_le_pow_left (hP p hp).2 k)
  exact halasz_residue_good_moment hs (by omega) (lt_of_lt_of_le hkR (hP p hp).2) hNp

end TwoPointCorrelations

end OAI
end U40_6

section U40_7
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma major_arc_inverse_parameter_error {W : ℝ} (hW : 1 ≤ W) :
    W⁻¹ ≤ majorArcWorkingError W ∧ W^(-5/4:ℝ) ≤ majorArcWorkingError W := by
  have hW0 : 0 < W := by linarith
  have hi : W⁻¹ ≤ majorArcWorkingError W := by
    calc
      _ = W^(-1:ℝ) := (Real.rpow_neg_one W).symm
      _ ≤ W^(-1/5:ℝ) := Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hW0.le _)
        (by linarith [Real.log_nonneg hW])
  refine ⟨hi,?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hW (show (-5/4:ℝ) ≤ -1 by norm_num)).trans
    (by simpa only [Real.rpow_neg_one] using hi)

theorem major_arc_corrected_published_rate (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ H M : ℝ, 1 ≤ Real.log H →
      1 ≤ Real.log (Real.log H) → 0 ≤ M →
      let W := majorArcParameter L H M
      mrtCorrectionBound*(4*(1+4*Real.pi)*(4*C*(Real.sqrt W*(1+Real.log W))*
        (Real.exp (-2*M/5)+Real.sqrt (Real.log L/L^(1/80:ℝ))+W⁻¹)+3/W)+
        5*W^(-5/4:ℝ)) ≤
      (2500*mrtCorrectionBound*(C+1)*(1+4*Real.pi))*
        (Real.exp (-M/20)+Real.log (Real.log H)/Real.log H+L^(-1/700:ℝ)) := by
  filter_upwards [major_arc_weighted_energy_rate,major_arc_parameter_rate,
    eventually_ge_atTop (1:ℝ)] with L henergy hparameter hL
  intro H M hH hHH hM
  dsimp only
  let W := majorArcParameter L H M
  let E := Real.exp (-M/20)+Real.log (Real.log H)/Real.log H+L^(-1/700:ℝ)
  obtain ⟨hW,hWH,hWL,hWM⟩ := major_arc_parameter_bounds hL hH hM
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hk : majorArcWorkingError W ≤ 21*E := by
    have hh := hparameter H M hH hHH hM
    have he := Real.exp_pos (-M/20)
    have hl : 0 ≤ L^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    have hshort : 0 ≤ Real.log (Real.log H)/Real.log H := by positivity
    rw [mul_div_assoc] at hh
    dsimp only [E,W]
    linarith
  have he : Real.sqrt W*(1+Real.log W)*
      (Real.exp (-2*M/5)+Real.sqrt (Real.log L/L^(1/80:ℝ))+W⁻¹) ≤ 122*E := by
    have hh := henergy W M hW hWL hM hWM
    have hexp := Real.exp_pos (-M/20)
    have hl : 0 ≤ L^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    have hshort : 0 ≤ Real.log (Real.log H)/Real.log H := by positivity
    dsimp only [E] at *
    linarith
  obtain ⟨hinv,hpow⟩ := major_arc_inverse_parameter_error hW
  have hi : 1/W ≤ 21*E := by simpa only [one_div] using hinv.trans hk
  have hp : W^(-5/4:ℝ) ≤ 21*E := hpow.trans hk
  have hb : 0 < mrtCorrectionBound := Real.exp_pos _
  have ht : 0 < 1+4*Real.pi := by positivity
  calc
    _ ≤ mrtCorrectionBound*(4*(1+4*Real.pi)*(4*C*(122*E)+3*(21*E))+5*(21*E)) := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*C by positivity)
      have hm' : 4*C*(Real.sqrt W*(1+Real.log W))*
          (Real.exp (-2*M/5)+Real.sqrt (Real.log L/L^(1/80:ℝ))+W⁻¹) ≤ 4*C*(122*E) := by
        simpa only [mul_assoc] using hm
      have hmain := mul_le_mul_of_nonneg_left
        (add_le_add hm' (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤3)))
        (show 0 ≤ 4*(1+4*Real.pi) by positivity)
      have htail := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤5)
      have hs := add_le_add hmain htail
      convert hs using 1
      ring
    _ ≤ _ := by
      have hc : (4*(1+4*Real.pi)*(4*C*122+3*21)+5*21) ≤
          2500*(C+1)*(1+4*Real.pi) := by nlinarith [Real.pi_pos]
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hE) hb.le
      convert hm using 1 <;> ring

lemma major_arc_rate_volume {A C B x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : C*A ≤ B) : C*x*y*A ≤ B*x*y := by
  calc
    _ = (C*A)*x*y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx) hy

end TwoPointCorrelations

end OAI
end U40_7

section U40_8
namespace OAI

namespace TwoPointCorrelations

open Filter

theorem mrt_working_length_add_two_below_sqrt :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℝ, 1 ≤ W →
      W ≤ (Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ H : ℕ, majorArcWorkingLength H W+2 ≤ ⌈Real.sqrt (X:ℝ)⌉₊ := by
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<624/625 by norm_num)).eventually
    (eventually_ge_atTop (4:ℝ))
  filter_upwards [hlog.eventually hp,hlog.eventually (eventually_ge_atTop (4:ℝ)),
    eventually_ge_atTop (2:ℕ)] with X hp hL hX
  change 4 ≤ (Real.log (X:ℝ))^(624/625:ℝ) at hp
  intro W hW hWX H
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hL0 : 0 < Real.log (X:ℝ) := by linarith
  have hpow : (Real.log (X:ℝ))^(1/625:ℝ) ≤ Real.log (X:ℝ)/4 := by
    have he : (Real.log (X:ℝ))^(1/625:ℝ)*
        (Real.log (X:ℝ))^(624/625:ℝ)=Real.log (X:ℝ) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have hh := mul_le_mul_of_nonneg_left hp
      (Real.rpow_nonneg hL0.le (1/625))
    rw [he] at hh
    linarith
  have hroot : W^(1/5:ℝ) ≤ Real.log (X:ℝ)/4 := by
    calc
      _ ≤ ((Real.log (X:ℝ))^(1/125:ℝ))^(1/5:ℝ) :=
        Real.rpow_le_rpow (by linarith) hWX (by norm_num)
      _ = (Real.log (X:ℝ))^(1/625:ℝ) := by
        rw [← Real.rpow_mul hL0.le]
        norm_num
      _ ≤ _ := hpow
  have hsize : (majorArcWorkingLength H W:ℝ) ≤ Real.exp (Real.log (X:ℝ)/4) :=
    (major_arc_working_length_exp_upper H (by linarith)).trans (Real.exp_le_exp.mpr hroot)
  have he : (Real.exp (Real.log (X:ℝ)/4))^2=Real.sqrt (X:ℝ) := by
    rw [pow_two,← Real.exp_add,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hX0]
    congr 1
    ring
  have htwo : 2 ≤ Real.exp (Real.log (X:ℝ)/4) := by
    linarith [Real.add_one_le_exp (Real.log (X:ℝ)/4)]
  have hsum : (majorArcWorkingLength H W:ℝ)+2 ≤ Real.sqrt (X:ℝ) := by
    nlinarith
  have hh := hsum.trans (Nat.le_ceil (Real.sqrt (X:ℝ)))
  exact_mod_cast hh

theorem mrt_working_length_below_sqrt :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℝ, 1 ≤ W →
      W ≤ (Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ H : ℕ, majorArcWorkingLength H W+1 ≤ ⌈Real.sqrt (X:ℝ)⌉₊ := by
  filter_upwards [mrt_working_length_add_two_below_sqrt] with X hX
  intro W hW hWX H
  exact (show majorArcWorkingLength H W+1 ≤ majorArcWorkingLength H W+2 by omega).trans
    (hX W hW hWX H)

theorem mrt_working_quotient_boundary :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℝ, 1 ≤ W →
      W ≤ (Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ W^5 →
      ((2*⌈Real.sqrt (X:ℝ)⌉₊+1:ℕ):ℝ)/(X/d+1:ℕ) ≤ (W^4)⁻¹ := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
    (show (0:ℝ)<1/5 by norm_num)
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (2:ℕ)]
    with X hb hL hX
  intro W hW hWX d hd hdW
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hL0 : 0 < Real.log (X:ℝ) := by linarith
  have hW0 : 0 < W := by linarith
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hX0.le _)] at hb
  have hfive : 5*Real.log (X:ℝ) ≤ Real.sqrt (X:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    linarith
  have hs1 : 1 ≤ Real.sqrt (X:ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤X by omega))
  have hceil : (⌈Real.sqrt (X:ℝ)⌉₊:ℝ) ≤ 2*Real.sqrt (X:ℝ) := by
    have hh := Nat.ceil_lt_add_one (Real.sqrt_nonneg (X:ℝ))
    linarith
  have hnum : ((2*⌈Real.sqrt (X:ℝ)⌉₊+1:ℕ):ℝ) ≤ 5*Real.sqrt (X:ℝ) := by
    push_cast
    linarith
  have hW9 : W^9 ≤ Real.log (X:ℝ) := by
    calc
      _ ≤ ((Real.log (X:ℝ))^(1/125:ℝ))^9 :=
        pow_le_pow_left₀ hW0.le hWX 9
      _ = (Real.log (X:ℝ))^(9/125:ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
        norm_num
      _ ≤ _ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          hL (show (9/125:ℝ)≤1 by norm_num)
  have hd4 : (d:ℝ)*W^4 ≤ Real.log (X:ℝ) := by
    calc
      _ ≤ W^5*W^4 := mul_le_mul_of_nonneg_right hdW (pow_nonneg hW0.le _)
      _ = W^9 := by ring
      _ ≤ _ := hW9
  have hprod : ((2*⌈Real.sqrt (X:ℝ)⌉₊+1:ℕ):ℝ)*W^4*(d:ℝ) ≤ X := by
    calc
      _ ≤ (5*Real.sqrt (X:ℝ))*W^4*(d:ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnum (pow_nonneg hW0.le _)) hd0.le
      _ = (5*Real.sqrt (X:ℝ))*((d:ℝ)*W^4) := by ring
      _ ≤ (5*Real.sqrt (X:ℝ))*Real.log (X:ℝ) :=
        mul_le_mul_of_nonneg_left hd4 (by positivity)
      _ ≤ (Real.sqrt (X:ℝ))^2 := by nlinarith [Real.sqrt_nonneg (X:ℝ)]
      _ = _ := Real.sq_sqrt hX0.le
  have hquot : (X:ℝ)/d < (X/d+1:ℕ) := by
    apply (div_lt_iff₀ hd0).mpr
    have hh : (X:ℝ) < (d:ℝ)*(X/d+1:ℕ) := by
      exact_mod_cast Nat.lt_mul_div_succ X hd
    simpa only [mul_comm] using hh
  have hmul : ((2*⌈Real.sqrt (X:ℝ)⌉₊+1:ℕ):ℝ)*W^4 ≤ (X/d+1:ℕ) :=
    ((le_div_iff₀ hd0).mpr hprod).trans hquot.le
  have hden : (0:ℝ) < (X/d+1:ℕ) := by positivity
  calc
    _ ≤ (((X/d+1:ℕ):ℝ)/W^4)/(X/d+1:ℕ) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos hW0 4)).mpr hmul) hden.le
    _ = _ := by field_simp [hden.ne',hW0.ne']

end TwoPointCorrelations

end OAI
end U40_8

section U40_9
namespace OAI

namespace TwoPointCorrelations

open Filter MeasureTheory Asymptotics
open scoped BigOperators Classical Topology

variable {q : ℕ} [NeZero q]

noncomputable def mrtCharacterAbelInput (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (mrtCharacterSummatory χ)

omit [NeZero q] in
lemma mrtCharacterAbelInput_measurable (χ : DirichletCharacter ℂ q) :
    Measurable (mrtCharacterAbelInput χ) :=
  (mrtCharacterSummatory_measurable χ).indicator measurableSet_Ioi

lemma mrtCharacterAbelInput_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖mrtCharacterAbelInput χ t‖ ≤ (q : ℝ) := by
  by_cases ht : 1 < t
  · simpa only [mrtCharacterAbelInput, Set.mem_Ioi, Set.indicator_apply, ite_eq_left ht] using
      mrtCharacterSummatory_norm χ hχ t
  · simp only [mrtCharacterAbelInput, Set.mem_Ioi, Set.indicator_apply, ite_eq_right ht, norm_zero]
    exact Nat.cast_nonneg q

lemma mrtCharacterAbelInput_locallyIntegrable (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    LocallyIntegrableOn (mrtCharacterAbelInput χ) (Set.Ioi (0 : ℝ)) := by
  refine (locallyIntegrableOn_const (s := Set.Ioi (0 : ℝ)) (q : ℝ)).mono
    (mrtCharacterAbelInput_measurable χ).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using mrtCharacterAbelInput_norm χ hχ t

lemma mrtCharacterAbelInput_bigO_atTop (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    mrtCharacterAbelInput χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound (q : ℝ) (Eventually.of_forall fun t => ?_)
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using mrtCharacterAbelInput_norm χ hχ t

omit [NeZero q] in
lemma mrtCharacterAbelInput_bigO_zero (χ : DirichletCharacter ℂ q) (b : ℝ) :
    mrtCharacterAbelInput χ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  have hnot : t ∉ Set.Ioi (1 : ℝ) := by change ¬1 < t; linarith
  simp only [mrtCharacterAbelInput, Set.indicator_of_notMem hnot, norm_zero, zero_mul, le_refl]

omit [NeZero q] in
lemma mrtCharacterAbelIntegral_eq_mellin (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mrtCharacterAbelIntegral χ s = s * mellin (mrtCharacterAbelInput χ) (-s) := by
  unfold mrtCharacterAbelIntegral mellin
  congr 1
  have heq : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • mrtCharacterAbelInput χ t) =
      (Set.Ioi (1 : ℝ)).indicator (mrtCharacterAbelKernel χ s) := by
    funext t
    by_cases ht : 1 < t
    · simp only [mrtCharacterAbelInput, Set.indicator_apply, Set.mem_Ioi, ite_eq_left ht,
        smul_eq_mul, mrtCharacterAbelKernel]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · have hn : t ∉ Set.Ioi (1 : ℝ) := ht
      simp only [mrtCharacterAbelInput, Set.indicator_of_notMem hn, smul_zero]
  rw [heq, setIntegral_indicator measurableSet_Ioi]
  rw [Set.inter_eq_right.mpr (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) from
    fun t ht => lt_trans (show (0 : ℝ) < 1 from zero_lt_one) ht)]

theorem mrtCharacterAbelIntegral_differentiableAt (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (mrtCharacterAbelIntegral χ) s := by
  have hm : DifferentiableAt ℂ (mellin (mrtCharacterAbelInput χ)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      (mrtCharacterAbelInput_locallyIntegrable χ hχ) (mrtCharacterAbelInput_bigO_atTop χ hχ)
      (b := -s.re - 1)
    · simpa only [Complex.neg_re] using neg_neg_of_pos hs
    · exact mrtCharacterAbelInput_bigO_zero χ _
    · simp only [Complex.neg_re]
      linarith
  have heq : mrtCharacterAbelIntegral χ = fun z => z * mellin (mrtCharacterAbelInput χ) (-z) :=
    funext (mrtCharacterAbelIntegral_eq_mellin χ)
  rw [heq]
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

theorem mrtCharacterAbelIntegral_eq_LFunction_of_pos (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    mrtCharacterAbelIntegral χ s = DirichletCharacter.LFunction χ s := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
  have hG : AnalyticOnNhd ℂ (mrtCharacterAbelIntegral χ) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (mrtCharacterAbelIntegral_differentiableAt χ hχ hz).differentiableWithinAt
  have heq : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] mrtCharacterAbelIntegral χ := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact (mrtCharacterAbelIntegral_eq_LFunction χ hχ hz).symm
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) heq hs).symm

theorem mrt_character_LFunction_norm_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [← mrtCharacterAbelIntegral_eq_LFunction_of_pos χ hχ hs]
  exact mrtCharacterAbelIntegral_norm χ hχ hs

theorem mrt_character_LFunction_norm_halfPlane (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (2 * q : ℝ) * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  calc
    _ ≤ (q : ℝ) * ‖s‖ / s.re := mrt_character_LFunction_norm_le χ hχ hs0
    _ ≤ (q : ℝ) * ‖s‖ / (1/2) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg q) (norm_nonneg s))
        (by norm_num) hs
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U40_9

section U40_10
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical Topology

lemma mrt_character_lambert_pair_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ+ × ℕ+ => χ (p.1 : ZMod q) * (r : ℂ) ^ (p.1 * p.2 : ℕ)) := by
  have hr : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hs : Summable (fun p : ℕ+ × ℕ+ => r ^ (p.1 * p.2 : ℕ)) := by
    simpa only [pow_zero, one_mul] using summable_prod_mul_pow (𝕜 := ℝ) 0 hr
  apply hs.of_norm_bounded
  intro p
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  exact mul_le_of_le_one_left (pow_nonneg hr0 _) (χ.norm_le_one _)

lemma mrt_character_lambert_inner {q : ℕ} (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ+) :
    (∑' m : ℕ+, χ (d : ZMod q) * (r : ℂ) ^ (d * m : ℕ)) =
      χ (d : ZMod q) * (r : ℂ) ^ (d : ℕ) / (1 - (r : ℂ) ^ (d : ℕ)) := by
  have hr : ‖(r : ℂ) ^ (d : ℕ)‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact pow_lt_one₀ hr0 hr1 d.pos.ne'
  have hi : (∑' m : ℕ+, (r : ℂ) ^ (d * m : ℕ)) =
      (r : ℂ) ^ (d : ℕ) / (1 - (r : ℂ) ^ (d : ℕ)) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun m => (r : ℂ) ^ ((d : ℕ) * m))]
    simp_rw [Nat.mul_succ, pow_add, pow_mul]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hr]
    ring
  rw [tsum_mul_left, hi]
  ring

lemma mrt_character_lambert_fiber {q : ℕ} (χ : DirichletCharacter ℂ q)
    (r : ℝ) (n : ℕ+) :
    (∑ p : Nat.divisorsAntidiagonal (n : ℕ),
      χ (p.val.1 : ZMod q) * (r : ℂ) ^ (p.val.1 * p.val.2)) =
      χ.zetaMul n * (r : ℂ) ^ (n : ℕ) := by
  rw [mrt_character_zeta_coefficient, sum_mul]
  simp only [Finset.univ_eq_attach]
  rw [(n : ℕ).divisorsAntidiagonal.sum_attach
    (fun p => χ (p.1 : ZMod q) * (r : ℂ) ^ (p.1 * p.2))]
  rw [Nat.sum_divisorsAntidiagonal
    (fun d m => χ (d : ZMod q) * (r : ℂ) ^ (d * m))]
  apply sum_congr rfl
  intro d hd
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

theorem mrt_character_lambert {q : ℕ} (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ+, χ.zetaMul n * (r : ℂ) ^ (n : ℕ)) =
      ∑' d : ℕ+, χ (d : ZMod q) * (r : ℂ) ^ (d : ℕ) /
        (1 - (r : ℂ) ^ (d : ℕ)) := by
  let g : ℕ+ × ℕ+ → ℂ := fun p =>
    χ (p.1 : ZMod q) * (r : ℂ) ^ (p.1 * p.2 : ℕ)
  have hg : Summable g := mrt_character_lambert_pair_summable χ hr0 hr1
  have hsig := (sigmaAntidiagonalEquivProd.summable_iff).mpr hg
  calc
    _ = ∑' n : ℕ+, ∑' p : Nat.divisorsAntidiagonal (n : ℕ),
        χ (p.val.1 : ZMod q) * (r : ℂ) ^ (p.val.1 * p.val.2) := by
      apply tsum_congr
      intro n
      rw [tsum_fintype, mrt_character_lambert_fiber]
    _ = ∑' p : ℕ+ × ℕ+, g p := by
      change (∑' n : ℕ+, ∑' p : Nat.divisorsAntidiagonal (n : ℕ),
        (g ∘ sigmaAntidiagonalEquivProd) ⟨n, p⟩) = _
      rw [← hsig.tsum_sigma]
      exact sigmaAntidiagonalEquivProd.tsum_eq g
    _ = ∑' d : ℕ+, ∑' m : ℕ+, χ (d : ZMod q) * (r : ℂ) ^ (d * m : ℕ) :=
      hg.tsum_prod
    _ = _ := tsum_congr (mrt_character_lambert_inner χ hr0 hr1)

theorem mrt_character_thermal_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => χ.zetaMul n * (Real.exp (-t * n) : ℂ)) := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul 1 ht
  apply hs.of_norm_bounded
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _), pow_one]
  exact mul_le_mul_of_nonneg_right (mrt_character_zeta_coefficient_norm χ n)
    (Real.exp_nonneg _)

end TwoPointCorrelations

end OAI
end U40_10

section U40_11
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

lemma minor_arc_log_fourth_root (D S X H R : ℝ) (hD : 0 ≤ D) (hX : 0 ≤ X)
    (hH : 0 < H) (hlogH : 1 ≤ Real.log H) (hlogR : 0 < Real.log R)
    (hbound : S ^ 4 ≤ D * X ^ 4 * H ^ 4 * (1 + Real.log (2 * H)) /
      (Real.log H ^ 5 * Real.log R ^ 4)) :
    S ≤ (3 * D + 1) * X * H / (Real.log H * Real.log R) := by
  have hL : 0 < Real.log H := by linarith
  have hlog : 1 + Real.log (2 * H) ≤ 3 * Real.log H := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hH.ne']
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hK : 1 ≤ 3 * D + 1 := by linarith
  have hKpow : 3 * D ≤ (3 * D + 1) ^ 4 := by
    have hp := pow_le_pow_right₀ hK (by omega : 1 ≤ 4)
    simp only [pow_one] at hp
    linarith
  have hs : S ^ 4 ≤ 3 * D * (X * H / (Real.log H * Real.log R)) ^ 4 := by
    calc
      _ ≤ D * X ^ 4 * H ^ 4 * (1 + Real.log (2 * H)) /
          (Real.log H ^ 5 * Real.log R ^ 4) := hbound
      _ ≤ D * X ^ 4 * H ^ 4 * (3 * Real.log H) /
          (Real.log H ^ 5 * Real.log R ^ 4) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by field_simp [hL.ne', hlogR.ne']
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity)
  calc
    S ^ 4 ≤ 3 * D * (X * H / (Real.log H * Real.log R)) ^ 4 := hs
    _ ≤ (3 * D + 1) ^ 4 * (X * H / (Real.log H * Real.log R)) ^ 4 :=
      mul_le_mul_of_nonneg_right hKpow (by positivity)
    _ = _ := by ring

theorem minor_arc_dyadic_log_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ (P : Finset ℕ) (X H : ℕ), 1 ≤ H → H ≤ X → R ≤ X →
      1 ≤ Real.log (H : ℝ) →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ R ≤ p ∧ p ≤ 2 * R) →
      ∀ (a c : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      (Real.log (H : ℝ)) ^ 5 ≤ (R : ℝ) →
      (R : ℝ) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 5 →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q →
      (Real.log (H : ℝ)) ^ 5 ≤ (q : ℝ) →
      (q : ℝ) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 5 →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ k ∈ range X, ‖minorArcBilinearWindow P ((X + H) / R + 1) H 1 a c α k‖) ≤
        C * (X : ℝ) * H / (Real.log (H : ℝ) * Real.log (R : ℝ)) := by
  obtain ⟨D, hD, hbound⟩ := minor_arc_dyadic_bilinear_sieve
  refine ⟨3 * D + 1, by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 2] with R hbound hR
  intro P X H hH hHX hRX hlogH hP a c ha hc hWR hRH r q hq hWq hqH α hcop happ
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hlogR : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hW : 1 ≤ (Real.log (H : ℝ)) ^ 5 := one_le_pow₀ hlogH
  have hh := hbound P X H hH hHX hRX hP a c ha hc
    ((Real.log (H : ℝ)) ^ 5) hW hWR hRH r q hq hWq hqH α hcop happ
  exact minor_arc_log_fourth_root D _ X H R hD.le (Nat.cast_nonneg X) hH0 hlogH hlogR hh

end TwoPointCorrelations

end OAI
end U40_11

section U40_12
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

lemma minor_arc_parameter_fourth_root (D S X H R W : ℝ)
    (hD : 0 ≤ D) (hX : 0 ≤ X) (hH : 0 < H)
    (hlogH : 1 ≤ Real.log H) (hlogR : 0 < Real.log R) (hW : 0 < W)
    (hbound : S^4 ≤ D*X^4*H^4*(1+Real.log (2*H))/(W*Real.log R^4)) :
    S ≤ (3*D+1)*X*H*(Real.log H/W)^(1/4:ℝ)/Real.log R := by
  have hlog : 1+Real.log (2*H) ≤ 3*Real.log H := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hH.ne']
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hK : 1 ≤ 3*D+1 := by linarith
  have hKpow : 3*D ≤ (3*D+1)^4 := by
    have hh := pow_le_pow_right₀ hK (by omega : 1 ≤ 4)
    simp only [pow_one] at hh
    linarith
  have hroot : ((Real.log H/W)^(1/4:ℝ))^4=Real.log H/W := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ Real.log H/W)]
    norm_num
  have hs : S^4 ≤ 3*D*(X*H*(Real.log H/W)^(1/4:ℝ)/Real.log R)^4 := by
    calc
      _ ≤ D*X^4*H^4*(1+Real.log (2*H))/(W*Real.log R^4) := hbound
      _ ≤ D*X^4*H^4*(3*Real.log H)/(W*Real.log R^4) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
      _ = _ := by
        rw [div_pow,mul_pow,mul_pow,hroot]
        field_simp
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ 3*D*(X*H*(Real.log H/W)^(1/4:ℝ)/Real.log R)^4 := hs
    _ ≤ (3*D+1)^4*(X*H*(Real.log H/W)^(1/4:ℝ)/Real.log R)^4 :=
      mul_le_mul_of_nonneg_right hKpow (by positivity)
    _ = _ := by ring

theorem minor_arc_dyadic_parameter_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ (P : Finset ℕ) (X H : ℕ), 1 ≤ H → H ≤ X → R ≤ X →
      1 ≤ Real.log (H:ℝ) →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ R ≤ p ∧ p ≤ 2*R) →
      ∀ (a c : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      ∀ W : ℝ, 1 ≤ W → W ≤ (R:ℝ) → (R:ℝ) ≤ (H:ℝ)/W →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q → W ≤ (q:ℝ) → (q:ℝ) ≤ (H:ℝ)/W →
      ∀ α : ℝ, IsCoprime (q:ℤ) r → |α-(r:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 →
      (∑ k ∈ range X, ‖minorArcBilinearWindow P ((X+H)/R+1) H 1 a c α k‖) ≤
        C*(X:ℝ)*H*(Real.log (H:ℝ)/W)^(1/4:ℝ)/Real.log (R:ℝ) := by
  obtain ⟨D,hD,hbound⟩ := minor_arc_dyadic_bilinear_sieve
  refine ⟨3*D+1,by positivity,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 2] with R hbound hR
  intro P X H hH hHX hRX hlogH hP a c ha hc W hW hWR hRH r q hq hWq hqH α hcop happ
  have hH0 : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hlogR : 0 < Real.log (R:ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  exact minor_arc_parameter_fourth_root D _ X H R W hD.le (Nat.cast_nonneg X)
    hH0 hlogH hlogR (by linarith)
    (hbound P X H hH hHX hRX hP a c ha hc W hW hWR hRH r q hq hWq hqH α hcop happ)

end TwoPointCorrelations

end OAI
end U40_12

section U40_13
namespace OAI

namespace J970

section

namespace NumberTheoryLean.IntervalBoundingSieve

open scoped BigOperators

noncomputable def reciprocalDensity : ArithmeticFunction ℝ where
  toFun := fun d => (d : ℝ)⁻¹
  map_zero' := by simp

@[simp] theorem reciprocalDensity_apply (d : ℕ) :
    reciprocalDensity d = (d : ℝ)⁻¹ := rfl

theorem reciprocalDensity_multiplicative : reciprocalDensity.IsMultiplicative := by
  refine ⟨by simp, ?_⟩
  intro m n _
  simp only [reciprocalDensity_apply, Nat.cast_mul, mul_inv_rev, mul_comm]

noncomputable def intervalSieve (A J P : ℕ) (hP : Squarefree P) : BoundingSieve where
  support := (Finset.range J).image fun i => A + i
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ => 1
  weights_nonneg := by intro n; norm_num
  totalMass := J
  nu := reciprocalDensity
  nu_mult := reciprocalDensity_multiplicative
  nu_pos_of_prime := by
    intro p hp _
    change 0 < (p : ℝ)⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _
    change (p : ℝ)⁻¹ < 1
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)

theorem interval_multSum (A J P : ℕ) (hP : Squarefree P) (d : ℕ) :
    @BoundingSieve.multSum (intervalSieve A J P hP) d =
      ((LargePrimeDeletion.deletionCell (Finset.range J) (A : ℤ) d).card : ℝ) := by
  classical
  change (∑ n ∈ (Finset.range J).image (fun i => A + i),
    if d ∣ n then (1 : ℝ) else 0) = _
  rw [Finset.sum_image]
  · simp only [LargePrimeDeletion.deletionCell, ← Nat.cast_add,
      Int.natCast_dvd_natCast, Finset.sum_boole]
  · intro i _ j _ hij
    exact Nat.add_left_cancel hij

theorem interval_siftedSum (A J P : ℕ) (hP : Squarefree P) :
    @BoundingSieve.siftedSum (intervalSieve A J P hP) =
      ((LargePrimeDeletion.coprimeOffsets J P (A : ℤ)).card : ℝ) := by
  classical
  change (∑ n ∈ (Finset.range J).image (fun i => A + i),
    if P.Coprime n then (1 : ℝ) else 0) = _
  rw [Finset.sum_image]
  · simp only [LargePrimeDeletion.coprimeOffsets, ← Nat.cast_add,
      Int.natAbs_natCast, Nat.coprime_comm, Finset.sum_boole]
  · intro i _ j _ hij
    exact Nat.add_left_cancel hij

theorem interval_rem_abs_le_one (A J P : ℕ) (hP : Squarefree P)
    {d : ℕ} (hd : 0 < d) :
    |@BoundingSieve.rem (intervalSieve A J P hP) d| ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlow : ((J / d : ℕ) : ℝ) ≤ (J : ℝ) / d := Nat.cast_div_le
  have hmod : ((J % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt J hd
  have heq : (J : ℝ) = ((J / d : ℕ) : ℝ) * d + (J % d : ℕ) := by
    exact_mod_cast (show J = J / d * d + J % d by simpa [Nat.mul_comm] using (Nat.div_add_mod J d).symm)
  have hupp : (J : ℝ) / d < ((J / d : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hdR).mpr
    nlinarith
  have hcount := LargePrimeDeletion.card_deletionCell_range J (A : ℤ) hd
  change |@BoundingSieve.multSum (intervalSieve A J P hP) d -
    reciprocalDensity d * (J : ℝ)| ≤ 1
  rw [interval_multSum, reciprocalDensity_apply, inv_mul_eq_div]
  rw [hcount]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem coprime_count_le_upperMoebius (A J P : ℕ) (hP : Squarefree P)
    (muPlus : ℕ → ℝ) (hmu : BoundingSieve.IsUpperMoebius muPlus) :
    ((LargePrimeDeletion.coprimeOffsets J P (A : ℤ)).card : ℝ) ≤
      (J : ℝ) * (∑ d ∈ P.divisors, muPlus d / d) +
        ∑ d ∈ P.divisors, |muPlus d| := by
  have hs := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := intervalSieve A J P hP) muPlus hmu
  rw [interval_siftedSum] at hs
  have hmain : @BoundingSieve.mainSum (intervalSieve A J P hP) muPlus = ∑ d ∈ P.divisors, muPlus d / d := by
    change (∑ d ∈ P.divisors, muPlus d * reciprocalDensity d) = _
    simp only [reciprocalDensity_apply, div_eq_mul_inv]
  have herr : @BoundingSieve.errSum (intervalSieve A J P hP) muPlus ≤ ∑ d ∈ P.divisors, |muPlus d| := by
    change (∑ d ∈ P.divisors, |muPlus d| *
      |@BoundingSieve.rem (intervalSieve A J P hP) d|) ≤ _
    apply Finset.sum_le_sum
    intro d hd
    have hdpos := Nat.pos_of_mem_divisors hd
    calc
      _ ≤ |muPlus d| * 1 := mul_le_mul_of_nonneg_left
        (interval_rem_abs_le_one A J P hP hdpos) (abs_nonneg _)
      _ = _ := mul_one _
  rw [hmain] at hs
  exact hs.trans (add_le_add le_rfl herr)

theorem exists_residue_translation (P : ℕ) (residue : ℕ → ℕ) :
    ∃ A : ℕ, ∀ p ∈ P.primeFactors, ∀ i : ℕ,
      p ∣ A + i ↔ i % p = residue p % p := by
  classical
  have hnz : ∀ p ∈ P.primeFactors, (id p : ℕ) ≠ 0 := by
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpair : Set.Pairwise (P.primeFactors : Set ℕ)
      (fun p q => Nat.Coprime (id p) (id q)) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  let t := Nat.chineseRemainderOfFinset (fun p => p - residue p % p) id
    P.primeFactors hnz hpair
  refine ⟨t.val, ?_⟩
  intro p hp i
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  have hsum : Nat.ModEq p (t.val + residue p) 0 := by
    have ht := (t.property p hp).add (Nat.mod_modEq (residue p) p).symm
    have ht' : Nat.ModEq p (t.val + residue p) p := by
      simpa only [id_eq, Nat.sub_add_cancel (Nat.mod_lt (residue p) hp0).le] using ht
    exact ht'.trans (dvd_refl p).modEq_zero_nat
  constructor
  · intro hdiv
    exact Nat.ModEq.add_left_cancel' t.val (hdiv.modEq_zero_nat.trans hsum.symm)
  · intro hres
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_left t.val hres).trans hsum)

noncomputable def residueAvoidingOffsets (J P : ℕ) (residue : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range J).filter fun i => ∀ p ∈ P.primeFactors,
    i % p ≠ residue p % p

theorem exists_residue_count_translation (J P : ℕ) (hP : 0 < P)
    (residue : ℕ → ℕ) :
    ∃ A : ℕ, residueAvoidingOffsets J P residue =
      LargePrimeDeletion.coprimeOffsets J P (A : ℤ) := by
  classical
  obtain ⟨A, hA⟩ := exists_residue_translation P residue
  refine ⟨A, ?_⟩
  ext i
  simp only [residueAvoidingOffsets, Finset.mem_filter, Finset.mem_range,
    LargePrimeDeletion.mem_coprimeOffsets,
    LargePrimeDeletion.coprime_iff_avoid_primeFactors hP, ← Nat.cast_add,
    Int.natCast_dvd_natCast]
  exact and_congr_right fun _ => forall₂_congr fun p hp => not_congr (hA p hp i).symm

theorem residue_count_le_upperMoebius (J P : ℕ) (hP : Squarefree P)
    (residue : ℕ → ℕ) (muPlus : ℕ → ℝ)
    (hmu : BoundingSieve.IsUpperMoebius muPlus) :
    ((residueAvoidingOffsets J P residue).card : ℝ) ≤
      (J : ℝ) * (∑ d ∈ P.divisors, muPlus d / d) +
        ∑ d ∈ P.divisors, |muPlus d| := by
  obtain ⟨A, hA⟩ := exists_residue_count_translation J P (Nat.pos_of_ne_zero hP.ne_zero) residue
  rw [hA]
  exact coprime_count_le_upperMoebius A J P hP muPlus hmu

theorem squarefree_primeSet_product (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      have hpprime : p.Prime := hs p (Finset.mem_insert_self p s)
      have hsprime : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp]
      apply Nat.squarefree_mul_iff.mpr
      refine ⟨?_, hpprime.squarefree, ih hsprime⟩
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpprime (hsprime q hq)).mpr (by
        intro heq
        exact hp (heq ▸ hq))

def cutoffProduct (z : ℕ) : ℕ := ∏ p ∈ LargePrimeDeletion.cutoffPrimes z, p

theorem cutoffProduct_squarefree (z : ℕ) : Squarefree (cutoffProduct z) := by
  apply squarefree_primeSet_product
  intro p hp
  exact (LargePrimeDeletion.mem_cutoffPrimes.mp hp).1

@[simp] theorem cutoffProduct_primeFactors (z : ℕ) :
    (cutoffProduct z).primeFactors = LargePrimeDeletion.cutoffPrimes z := by
  apply Nat.primeFactors_prod
  intro p hp
  exact (LargePrimeDeletion.mem_cutoffPrimes.mp hp).1

theorem cutoffSurvivors_card_le_upperMoebius (J z : ℕ) (residue : ℕ → ℕ)
    (muPlus : ℕ → ℝ) (hmu : BoundingSieve.IsUpperMoebius muPlus) :
    ((LargePrimeDeletion.cutoffSurvivors J z residue).card : ℝ) ≤
      (J : ℝ) * (∑ d ∈ (cutoffProduct z).divisors, muPlus d / d) +
        ∑ d ∈ (cutoffProduct z).divisors, |muPlus d| := by
  have hsets : LargePrimeDeletion.cutoffSurvivors J z residue =
      residueAvoidingOffsets J (cutoffProduct z) residue := by
    classical
    ext i
    simp only [LargePrimeDeletion.mem_cutoffSurvivors, residueAvoidingOffsets,
      Finset.mem_filter, Finset.mem_range, cutoffProduct_primeFactors,
      LargePrimeDeletion.mem_cutoffPrimes]
    tauto
  rw [hsets]
  exact residue_count_le_upperMoebius J (cutoffProduct z) (cutoffProduct_squarefree z)
    residue muPlus hmu

end NumberTheoryLean.IntervalBoundingSieve

end

end J970

end OAI
end U40_13

section U40_14
namespace OAI

namespace TwoPointCorrelations

open Complex Set

theorem modFive_logderiv_rectangles : ∃ a C : ℝ,
    0 < a ∧ a ≤ 1 / 4 ∧ 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ T : ℝ, 2 ≤ T →
      ∀ s : ℂ, 1 - a / Real.log (T + 2) ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
        DirichletCharacter.LFunction χ s ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
          C * Real.log (T + 2) ^ 2 := by
  obtain ⟨c, C, hc, hC, hbound⟩ := modFive_logderiv_strip_bound
  let a := min c (1 / 4)
  have ha : 0 < a := lt_min hc (by norm_num)
  have hac : a ≤ c := min_le_left _ _
  refine ⟨a, C, ha, min_le_right _ _, hC, ?_⟩
  intro χ hχ T hT s hs hs2 ht
  have hH : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hh := modFive_log_height_pos s.im
  have hlog : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hdiv : a / Real.log (T + 2) ≤ c / Real.log (|s.im| + 2) :=
    (div_le_div_of_nonneg_left ha.le hh hlog).trans
      (div_le_div_of_nonneg_right hac hh.le)
  have hs' : 1 - c / Real.log (|s.im| + 2) ≤ s.re := by linarith
  have he : (s.re : ℂ) + Complex.I * (s.im : ℂ) = s := by
    apply Complex.ext <;> simp
  have hb := hbound χ hχ s.im s.re hs' hs2
  rw [he] at hb
  refine ⟨hb.1, hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hlog 2) hC.le

lemma modFive_logderiv_differentiableAt (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) {s : ℂ} (hs : DirichletCharacter.LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (fun z =>
      -deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z) s := by
  have hf := DirichletCharacter.differentiable_LFunction hχ
  exact ((hf.analyticAt s).deriv.differentiableAt.neg).div (hf s) hs

set_option maxHeartbeats 1600000 in
lemma modFive_perron_integrand_differentiableAt (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs : DirichletCharacter.LFunction χ s ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    DifferentiableAt ℂ (fun z =>
      (-deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z) *
        modFivePerronKernel x z) s := by
  apply (modFive_logderiv_differentiableAt χ hχ hs).mul
  unfold modFivePerronKernel
  apply DifferentiableAt.div
  · exact differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  · fun_prop
  · exact mul_ne_zero hs0 hs1

end TwoPointCorrelations

end OAI
end U40_14

section U40_15
namespace OAI

namespace TwoPointCorrelations

open Finset

noncomputable def halaszDoubleWeight {k : ℕ} (r s M₁ M₂ : ℕ)
    (γ : Fin k → ℝ) (j : Fin k) : ℝ :=
  min (2*((s*M₂^(j.val+1):ℕ):ℝ)+1)
    (8*((s*M₂^(j.val+1):ℕ):ℝ)*halaszDoubleWindow r M₁ j+
      2*((s*M₂^(j.val+1):ℕ):ℝ)* |γ j| +8*halaszDoubleWindow r M₁ j/ |γ j| +2)

theorem halasz_double_specialized (k M₁ M₂ r s : ℕ) (hr : 1≤r) (hs : 1≤s)
    (hM₁ : 1≤M₁) (γ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) :
    ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
      (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      (32*(r:ℝ))^k*(M₁:ℝ)^(∑ j : Fin k, (j.val+1))*
        (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
          (halaszVinogradovCount r k M₁:ℝ)*(halaszVinogradovCount s k M₂:ℝ)*
            ∏ j,halaszDoubleWeight r s M₁ M₂ γ j := by
  let δ : Fin k → ℝ := halaszDoubleWindow r M₁
  let P := ∏ j,δ j
  let Q := (16*(r:ℝ))^k*(M₁:ℝ)^(∑ j : Fin k, (j.val+1))
  let C := (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
    (halaszVinogradovCount r k M₁:ℝ)
  let U := (halaszVinogradovCount s k M₂:ℝ)*∏ j,halaszDoubleWeight r s M₁ M₂ γ j
  have hP : 0<P := prod_pos (fun j _ => halasz_double_window_pos hr hM₁ j)
  have hPQ : P*Q=1 := halasz_double_window_product hr hM₁
  have hQ : 0≤Q := by
    dsimp only [Q]
    positivity
  have htwo : (∏ j : Fin k,2*δ j)=(2:ℝ)^k*P := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have hd := halasz_double_mean_value k M₁ M₂ r s hr hs γ δ hγ
    (fun j => (halasz_double_window_pos hr hM₁ j).le)
    (fun j => halasz_double_window_small hr hM₁ j)
    (fun j => halasz_double_window_phase hr hM₁ j)
  have hscaled : P^2*
      ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      C*((2:ℝ)^k*P)*U := by
    convert hd using 1
    dsimp only [C,U,halaszDoubleWeight]
    rw [htwo]
    ring
  have hcancel : P*
      ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      C*(2:ℝ)^k*U := by
    apply (mul_le_mul_iff_right₀ hP).mp
    convert hscaled using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_left hcancel hQ
  have hpw : (16*(r:ℝ))^k*(2:ℝ)^k=(32*(r:ℝ))^k := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    _ = Q*(P*‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s)) := by
      rw [← mul_assoc,mul_comm Q P,hPQ,one_mul]
    _ ≤ Q*(C*(2:ℝ)^k*U) := hmul
    _ = ((16*(r:ℝ))^k*(2:ℝ)^k)*(M₁:ℝ)^(∑ j : Fin k, (j.val+1))*C*U := by
      dsimp only [Q]
      ring
    _ = _ := by rw [hpw]; dsimp only [C,U]; ring

end TwoPointCorrelations

end OAI
end U40_15

section U40_16
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem halasz_vinogradov_count_mono (s k : ℕ) {N M : ℕ} (hNM : N≤M) :
    halaszVinogradovCount s k N≤halaszVinogradovCount s k M := by
  let e : (Fin s → Fin N) → (Fin s → Fin M) := fun x i => (x i).castLE hNM
  have he : Function.Injective e := by
    intro x y h
    funext i
    exact Fin.castLE_injective hNM (congrFun h i)
  have hf (x : Fin s → Fin N) :
      halaszNatPowerFrequency k (e x)=halaszNatPowerFrequency k x := rfl
  have hm := halasz_fiber_energy_mono
    (subset_univ ((univ : Finset (Fin s → Fin N)).image e)) (halaszNatPowerFrequency k)
  rw [halasz_nat_power_energy] at hm
  have ht := halasz_fiber_energy_transfer (univ : Finset (Fin s → Fin N)) e he.injOn
    (halaszNatPowerFrequency k) (halaszNatPowerFrequency k) (fun x _ => hf x)
  rw [halasz_nat_power_energy] at ht
  apply ht.trans_le
  convert hm using 1
  congr 1
  ext x
  simp only [mem_image]

theorem halasz_vinogradov_prime_recurrence {s k N R B : ℕ} (hs : 0<s) (hk : 2≤k)
    (hsize : (4*(k:ℝ)^2)^2<(N:ℝ)) (hkR : k<R) (hNR : N<R^k)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ R≤p ∧ p≤B)
    (hcard : 2*(k^2*k)<P.card) :
    halaszVinogradovCount (k+s) k N ≤
      2*P.card*(B^(2*s)*((k^k*B^(k*(k-1)/2))*
        (N^k*halaszVinogradovCount s k (N/R+1)))) := by
  have h := halasz_vinogradov_prime_sum hs hk hsize hkR hNR P
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hcard
  have hb : ∀ p∈P, p^(2*s)*((k^k*p^(k*(k-1)/2))*
      (N^k*halaszVinogradovCount s k (N/p+1))) ≤
      B^(2*s)*((k^k*B^(k*(k-1)/2))*(N^k*halaszVinogradovCount s k (N/R+1))) := by
    intro p hp
    have hpB := (hP p hp).2.2
    have hdiv : N/p+1≤N/R+1 := Nat.add_le_add_right
      (Nat.div_le_div_left (hP p hp).2.1 (by omega : 0<R)) 1
    have hcount := halasz_vinogradov_count_mono s k hdiv
    gcongr
  apply h.trans
  have hsum := sum_le_sum hb
  simp only [sum_const,nsmul_eq_mul] at hsum
  calc
    _ ≤ 2*(P.card*(B^(2*s)*((k^k*B^(k*(k-1)/2))*
      (N^k*halaszVinogradovCount s k (N/R+1))))) := Nat.mul_le_mul_left 2 hsum
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U40_16

section U40_17
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma major_arc_correction_outer {X V K : ℕ} {W : ℝ}
    (hXV : X ≤ V) (hVX : V+1 ≤ 2*X)
    (hboundary : ∀ d : ℕ, 0 < d → d ≤ mrtCorrectionCutoff W →
      (2*(K:ℝ)+1)/(X/d+1:ℕ) ≤ (W^4)⁻¹) :
    ∀ d : ℕ, 0 < d → d ≤ mrtCorrectionCutoff W →
      V/d+1 ≤ 2*X ∧ (2*(K:ℝ)+1)/(V/d+1:ℕ) ≤ (W^4)⁻¹ := by
  intro d hd hdD
  refine ⟨(Nat.add_le_add_right (Nat.div_le_self V d) 1).trans hVX,?_⟩
  apply le_trans _ (hboundary d hd hdD)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right hXV) 1

lemma major_arc_correction_window_data {H h K V q : ℕ} {W Q : ℝ}
    (hW : 2 ≤ W) (hH : W^252 ≤ (H:ℝ))
    (hh : (H:ℝ)/W^2 ≤ h) (hhH : h ≤ H) (hhV : h ≤ V)
    (hHK : H+2 ≤ K) (hQ : Q ≤ (H:ℝ)/W^3) (hq : 0 < q) (hqW : (q:ℝ) ≤ W) :
    W^250 ≤ (h:ℝ) ∧
    ∀ d : ℕ, 0 < d → d ≤ mrtCorrectionCutoff W →
      q ≤ V/d+1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ h/d+1 →
        ((h/d+1:ℕ):ℝ)/W^2 ≤ k → ∀ b ∈ q.divisors,
          4 ≤ k/b+1 ∧ k/b+1 ≤ K ∧ W ≤ (k/b+1:ℕ) ∧ Q/(k/b+1:ℕ) ≤ W^7 := by
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hH0 : 0 ≤ (H:ℝ) := Nat.cast_nonneg H
  have hbase : W^250 ≤ (H:ℝ) :=
    (pow_le_pow_right₀ hW1 (by norm_num : (250:ℕ)≤252)).trans hH
  have hlarge : W^250 ≤ (h:ℝ) := by
    apply le_trans _ hh
    apply (le_div_iff₀ (pow_pos hW0 2)).mpr
    simpa only [←pow_add] using hH
  refine ⟨hlarge,?_⟩
  intro d hd hdD
  have hdW : (d:ℝ) ≤ W^5 :=
    (show (d:ℝ) ≤ mrtCorrectionCutoff W by exact_mod_cast hdD).trans
      (mrt_correction_cutoff_bounds hW).2.2
  have hqV : q ≤ V/d+1 := by
    have hlen := mrt_correction_quotient_power hW1 hbase hd hdW hh
    have hsmall : (q:ℝ) ≤ W^243 := hqW.trans (le_self_pow₀ hW1 (by decide))
    have hqhd : q ≤ h/d+1 := by exact_mod_cast hsmall.trans hlen
    exact hqhd.trans (Nat.add_le_add_right (Nat.div_le_div_right hhV) 1)
  refine ⟨hqV,?_⟩
  intro k _ hkh hkl b hb
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 hq
  have hbW : (b:ℝ) ≤ W :=
    (show (b:ℝ) ≤ q by exact_mod_cast Nat.le_of_dvd hq (Nat.mem_divisors.mp hb).1).trans hqW
  have hlen := mrt_nested_prefix_large hW1 hbase hd hb0 hdW hbW hh hkl
  have hWlen : W ≤ (k/b+1:ℕ) := (le_self_pow₀ hW1 (by decide : (240:ℕ)≠0)).trans hlen
  have hfour : 4 ≤ (k/b+1:ℕ) := by
    have hfourpow : (4:ℝ) ≤ W^240 := by
      have hs : (4:ℝ) ≤ W^2 := by nlinarith only [hW]
      exact hs.trans (pow_le_pow_right₀ hW1 (by norm_num : (2:ℕ)≤240))
    exact_mod_cast hfourpow.trans hlen
  exact ⟨hfour,(mrt_nested_prefix_upper hhH hkh).trans hHK,hWlen,
    mrt_nested_prefix_prime_ratio hW0 hH0 hQ hd hb0 hdW hbW hh hkl⟩

end TwoPointCorrelations

end OAI
end U40_17

section U40_18
namespace OAI

namespace TwoPointCorrelations

open Complex ArithmeticFunction
open scoped BigOperators Classical  ArithmeticFunction.Moebius

variable {q : ℕ} [NeZero q]

noncomputable def mrtCharacterInverseConstant : ℝ :=
  1 + ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖

lemma mrtCharacterInverseConstant_pos : 0 < mrtCharacterInverseConstant := by
  unfold mrtCharacterInverseConstant
  have : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
    tsum_nonneg fun _ => norm_nonneg _
  linarith

omit [NeZero q] in
lemma mrtCharacter_twisted_moebius_norm (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q) * ((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |μ n| ≤ 1 from abs_moebius_le_one)
  exact (mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

omit [NeZero q] in
lemma mrtCharacter_inverse_series_norm_le (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) :
    ‖LSeries (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s‖ ≤
      mrtCharacterInverseConstant := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have hm := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hσ)
  have hbase : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖) :=
    (LSeriesSummable_one_iff.mpr (by norm_num : 1 < (2 : ℂ).re)).norm
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hm.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ := by
      apply Summable.tsum_le_tsum (fun n => ?_) hm.norm hbase
      simp only [LSeries.norm_term_eq, hs, Complex.re_ofNat, Pi.one_apply, norm_one]
      split_ifs with hn
      · rfl
      · exact div_le_div_of_nonneg_right (mrtCharacter_twisted_moebius_norm χ n)
          (Real.rpow_nonneg n.cast_nonneg _)
    _ ≤ mrtCharacterInverseConstant := by unfold mrtCharacterInverseConstant; linarith

theorem mrtCharacter_LFunction_inv_norm (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ mrtCharacterInverseConstant := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have heq := DirichletCharacter.LSeries.mul_mu_eq_one χ hσ
  have hn := χ.LSeries_ne_zero_of_one_lt_re hσ
  have hi : (LSeries (fun n => χ (n : ZMod q)) s)⁻¹ =
      LSeries (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s := by
    apply (mul_left_cancel₀ hn)
    simpa only [mul_inv_cancel₀ hn, Pi.mul_def] using heq.symm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hσ, hi]
  exact mrtCharacter_inverse_series_norm_le χ hs

noncomputable def mrtCharacterNormalizedLFunction (χ : DirichletCharacter ℂ q) (t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) /
    DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ))

lemma mrtCharacterNormalizedLFunction_zero (χ : DirichletCharacter ℂ q) (t : ℝ) :
    mrtCharacterNormalizedLFunction χ t 0 = 1 := by
  simp only [mrtCharacterNormalizedLFunction, mul_zero, add_zero]
  exact div_self (χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
    intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num))

lemma mrtCharacterNormalizedLFunction_differentiable (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (mrtCharacterNormalizedLFunction χ t) := by
  unfold mrtCharacterNormalizedLFunction
  have ha : Differentiable ℂ (fun z : ℂ => (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) := by
    fun_prop
  exact ((DirichletCharacter.differentiable_LFunction hχ).comp ha).div_const _

lemma mrtCharacterNormalizedLFunction_norm (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖mrtCharacterNormalizedLFunction χ t z‖ ≤
      (2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4) := by
  have hC : 0 ≤ mrtCharacterInverseConstant := mrtCharacterInverseConstant_pos.le
  let s : ℂ := (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z
  have hr : -(1 : ℝ) ≤ z.re := by
    have h := (abs_re_le_norm z).trans hz
    exact (abs_le.mp h).1
  have hs : (1 / 2 : ℝ) ≤ s.re := by
    norm_num [s, Complex.mul_re]
    linarith
  have hsbound : ‖s‖ ≤ |t| + 4 := by
    calc
      ‖s‖ ≤ ‖(2 : ℂ) + Complex.I * (t : ℂ)‖ + ‖(3 / 2 : ℂ) * z‖ := norm_add_le _ _
      _ ≤ (‖(2 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖) + ‖(3 / 2 : ℂ) * z‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = 2 + |t| + (3 / 2 : ℝ) * ‖z‖ := by
        norm_num [norm_mul]
      _ ≤ |t| + 4 := by linarith
  have hn := mrt_character_LFunction_norm_halfPlane χ hχ hs
  have hi := mrtCharacter_LFunction_inv_norm χ (s := (2 : ℂ) + Complex.I * (t : ℂ))
    (by simp)
  unfold mrtCharacterNormalizedLFunction
  rw [div_eq_mul_inv, norm_mul]
  calc
    _ ≤ ((2 * q : ℝ) * ‖s‖) * mrtCharacterInverseConstant :=
      mul_le_mul hn hi (norm_nonneg _) (by positivity)
    _ = ((2 * q : ℝ) * mrtCharacterInverseConstant) * ‖s‖ := by ring
    _ ≤ ((2 * q : ℝ) * mrtCharacterInverseConstant) * (|t| + 4) :=
      mul_le_mul_of_nonneg_left hsbound (by positivity)

end TwoPointCorrelations

end OAI
end U40_18

section U40_19
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory Asymptotics
open scoped Classical Topology

variable {q : ℕ} [NeZero q]

lemma mrt_character_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ (0 : ZMod q) = 0 := by
  have hq : q ≠ 1 := by
    intro hq
    subst q
    apply hχ
    ext n
    have hn : n = (1 : ZMod 1) := Subsingleton.elim _ _
    simp [hn]
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
  exact MulChar.map_zero χ

lemma mrt_character_Icc_zero_eq (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (N : ℕ) :
    (∑ n ∈ Icc 0 N, χ (n : ZMod q)) = ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
  rw [← insert_Icc_add_one_left_eq_Icc N.zero_le, sum_insert (by simp),
    Nat.cast_zero, mrt_character_zero χ hχ, zero_add, zero_add]

theorem mrt_character_harmonic_tendsto (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, χ (n : ZMod q) / (n : ℂ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1)) := by
  let c : ℕ → ℂ := fun n => χ (n : ZMod q)
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-1 : ℂ)
  have hc : c 0 = 0 := by simpa only [c, Nat.cast_zero] using mrt_character_zero χ hχ
  have hsum (N : ℕ) : (∑ n ∈ Icc 0 N, c n) = ∑ n ∈ Icc 1 N, χ (n : ZMod q) :=
    mrt_character_Icc_zero_eq χ hχ N
  have hdiff (t : ℝ) (ht : t ∈ Set.Ici (1 : ℝ)) : DifferentiableAt ℝ f t :=
    differentiableAt_id.ofReal_cpow_const (-1 : ℂ) (zero_lt_one.trans_le ht).ne'
  have hint : LocallyIntegrableOn (deriv f) (Set.Ici (1 : ℝ)) :=
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one (by norm_num : (-1 : ℂ).re < 0))).locallyIntegrableOn
  have hlim : Tendsto (fun N : ℕ => f N * ∑ n ∈ Icc 0 N, c n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun N : ℕ => (q : ℝ) * (N : ℝ)⁻¹)
    · intro N
      dsimp only [f]
      rw [norm_mul, hsum, Complex.cpow_neg_one, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
      calc
        _ ≤ (N : ℝ)⁻¹ * q := mul_le_mul_of_nonneg_left
          (mrt_character_Icc_norm χ hχ N) (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = _ := mul_comm _ _
    · simpa using Tendsto.const_mul (q : ℝ)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hO : (fun N : ℕ => ∑ n ∈ Icc 0 N, c n) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (0 : ℝ)) := by
    simpa only [hsum] using mrt_character_sum_bigO χ hχ
  have hderiv : (fun t : ℝ => deriv f t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n) =O[atTop]
      (fun t : ℝ => t ^ (-2 : ℝ)) := by
    refine IsBigO.mul_atTop_rpow_of_isBigO_rpow (-2) 0 (-2) ?_ ?_ (by norm_num)
    · have hh := isBigO_deriv_ofReal_cpow_const_atTop (-1 : ℂ)
      norm_num only [Complex.neg_re, Complex.one_re] at hh
      simpa only [f] using! hh
    · simpa only [Real.rpow_zero, Function.comp_apply] using!
        hO.comp_tendsto tendsto_nat_floor_atTop
  have ht := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ c hc hdiff hint hlim hderiv
    (integrableAtFilter_rpow_atTop_iff.mpr (by norm_num : (-2 : ℝ) < -1))
  have he : (0 : ℂ) - ∫ t in Set.Ioi (1 : ℝ), deriv f t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n =
      DirichletCharacter.LFunction χ 1 := by
    rw [zero_sub, ← integral_neg,
      ← mrtCharacterAbelIntegral_eq_LFunction_of_pos χ hχ (by norm_num : 0 < (1 : ℂ).re)]
    simp only [mrtCharacterAbelIntegral, one_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change -(deriv f t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n) = mrtCharacterAbelKernel χ 1 t
    rw [show deriv f t = (-1 : ℂ) * (t : ℂ) ^ (-2 : ℂ) by
      have hh := Complex.deriv_ofReal_cpow_const (-1 : ℂ)
        (zero_lt_one.trans ht).ne'
      norm_num only at hh
      exact hh, hsum]
    simp only [mrtCharacterAbelKernel, mrtCharacterSummatory]
    norm_num
    ring
  rw [he] at ht
  convert ht using 1
  funext N
  have hz : (f 0) * c 0 = 0 := by rw [hc, mul_zero]
  rw [← insert_Icc_add_one_left_eq_Icc N.zero_le, sum_insert (by simp), Nat.cast_zero, hz, zero_add,
    zero_add]
  apply sum_congr rfl
  intro n _
  simp [f, c, Complex.cpow_neg_one, div_eq_mul_inv, mul_comm]

end TwoPointCorrelations

end OAI
end U40_19

section U40_20
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem minor_arc_bilinear_log_saving :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ,
      ∀ (P J : Finset ℕ) (X H N : ℕ), 1 ≤ H → H ≤ X →
      1 ≤ Real.log (H : ℝ) → J ⊆ Icc 1 N →
      (∀ p ∈ P, Nat.log 2 p ∈ J) → (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (∀ j ∈ J, R₀ ≤ 2 ^ j ∧ 2 ^ j ≤ X) →
      (∀ j ∈ J, (Real.log (H : ℝ)) ^ 5 ≤ (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 5) →
      ∀ (a c : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q →
      (Real.log (H : ℝ)) ^ 5 ≤ (q : ℝ) →
      (q : ℝ) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 5 →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ k ∈ range X, ‖minorArcBilinearWindow P (X + H + 1) H 1 a c α k‖) ≤
        C * (X : ℝ) * H * (1 + Real.log (N : ℝ)) / Real.log (H : ℝ) := by
  obtain ⟨D, hD, hbound⟩ := minor_arc_dyadic_log_saving
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hbound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨D / Real.log 2, div_pos hD hlog2, R₀, ?_⟩
  intro P J X H N hH hHX hlogH hJN hPJ hP hR hgeom a c ha hc r q hq hWq hqH α hcop happ
  let M : ℕ → ℕ := fun j => (X + H) / 2 ^ j + 1
  have hcut : ∀ k ∈ range X, ∀ p ∈ P, (k + H) / (1 * p) < X + H + 1 := by
    intro k hk p _
    have hkX := mem_range.mp hk
    have hd := Nat.div_le_self (k + H) (1 * p)
    omega
  have hcuts : ∀ j ∈ J, ∀ k ∈ range X, ∀ p ∈ minorArcDyadicPrimes P j,
      (k + H) / (1 * p) < M j := by
    intro j hj k hk p hp
    simp only [one_mul]
    exact minor_arc_cofactor_cutoff X H (2 ^ j) p k (by positivity)
      (minor_arc_dyadic_primes_bounds P j p hp (hP p (mem_filter.mp hp).1).1.pos).1
      (mem_range.mp hk)
  let K : ℝ := D * (X : ℝ) * H / Real.log (H : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hblock : ∀ j ∈ J,
      (∑ k ∈ range X, ‖minorArcBilinearWindow (minorArcDyadicPrimes P j) (M j) H 1 a c α k‖) ≤
        K / Real.log ((2 : ℝ) ^ j) := by
    intro j hj
    have hprime : ∀ p ∈ minorArcDyadicPrimes P j,
        p.Prime ∧ p ≠ 2 ∧ 2 ^ j ≤ p ∧ p ≤ 2 * 2 ^ j := by
      intro p hp
      have hpP := (mem_filter.mp hp).1
      exact ⟨(hP p hpP).1, (hP p hpP).2,
        minor_arc_dyadic_primes_bounds P j p hp (hP p hpP).1.pos⟩
    have hh := hR₀ (2 ^ j) (hR j hj).1 (minorArcDyadicPrimes P j) X H
      hH hHX (hR j hj).2 hlogH hprime a c ha
      (fun p hp => hc p (mem_filter.mp hp).1)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hgeom j hj).1)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hgeom j hj).2)
      r q hq hWq hqH α hcop happ
    dsimp [M, K]
    convert hh using 1
    push_cast
    ring
  calc
    _ ≤ ∑ j ∈ J, ∑ k ∈ range X,
        ‖minorArcBilinearWindow (minorArcDyadicPrimes P j) (M j) H 1 a c α k‖ :=
      minor_arc_bilinear_dyadic_sum_le J P hPJ X (X + H + 1) H 1 M hcut hcuts a c α
    _ ≤ K * (1 + Real.log (N : ℝ)) / Real.log 2 :=
      minor_arc_weighted_dyadic_log_sum J N hJN K hK _ hblock
    _ = _ := by dsimp [K]; ring

end TwoPointCorrelations

end OAI
end U40_20

section U40_21
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem minor_arc_bilinear_parameter_saving :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ,
      ∀ (P J : Finset ℕ) (X H N : ℕ), 1 ≤ H → H ≤ X →
      1 ≤ Real.log (H : ℝ) → J ⊆ Icc 1 N →
      (∀ p ∈ P, Nat.log 2 p ∈ J) → (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (∀ j ∈ J, R₀ ≤ 2 ^ j ∧ 2 ^ j ≤ X) →
      ∀ W : ℝ, 1 ≤ W →
      (∀ j ∈ J, W ≤ (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j ≤ (H : ℝ) / W) →
      ∀ (a c : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q →
      W ≤ (q : ℝ) →
      (q : ℝ) ≤ (H : ℝ) / W →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ k ∈ range X, ‖minorArcBilinearWindow P (X + H + 1) H 1 a c α k‖) ≤
        C * (X : ℝ) * H * (1 + Real.log (N : ℝ)) * (Real.log (H : ℝ)/W)^(1/4:ℝ) := by
  obtain ⟨D, hD, hbound⟩ := minor_arc_dyadic_parameter_saving
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hbound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨D / Real.log 2, div_pos hD hlog2, R₀, ?_⟩
  intro P J X H N hH hHX hlogH hJN hPJ hP hR W hW hgeom a c ha hc r q hq hWq hqH α hcop happ
  let M : ℕ → ℕ := fun j => (X + H) / 2 ^ j + 1
  have hcut : ∀ k ∈ range X, ∀ p ∈ P, (k + H) / (1 * p) < X + H + 1 := by
    intro k hk p _
    have hkX := mem_range.mp hk
    have hd := Nat.div_le_self (k + H) (1 * p)
    omega
  have hcuts : ∀ j ∈ J, ∀ k ∈ range X, ∀ p ∈ minorArcDyadicPrimes P j,
      (k + H) / (1 * p) < M j := by
    intro j hj k hk p hp
    simp only [one_mul]
    exact minor_arc_cofactor_cutoff X H (2 ^ j) p k (by positivity)
      (minor_arc_dyadic_primes_bounds P j p hp (hP p (mem_filter.mp hp).1).1.pos).1
      (mem_range.mp hk)
  let K : ℝ := D * (X : ℝ) * H * (Real.log (H : ℝ)/W)^(1/4:ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hblock : ∀ j ∈ J,
      (∑ k ∈ range X, ‖minorArcBilinearWindow (minorArcDyadicPrimes P j) (M j) H 1 a c α k‖) ≤
        K / Real.log ((2 : ℝ) ^ j) := by
    intro j hj
    have hprime : ∀ p ∈ minorArcDyadicPrimes P j,
        p.Prime ∧ p ≠ 2 ∧ 2 ^ j ≤ p ∧ p ≤ 2 * 2 ^ j := by
      intro p hp
      have hpP := (mem_filter.mp hp).1
      exact ⟨(hP p hpP).1, (hP p hpP).2,
        minor_arc_dyadic_primes_bounds P j p hp (hP p hpP).1.pos⟩
    have hh := hR₀ (2 ^ j) (hR j hj).1 (minorArcDyadicPrimes P j) X H
      hH hHX (hR j hj).2 hlogH hprime a c ha
      (fun p hp => hc p (mem_filter.mp hp).1)
      W hW (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hgeom j hj).1)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hgeom j hj).2)
      r q hq hWq hqH α hcop happ
    dsimp [M, K]
    convert hh using 1
    push_cast
    ring
  calc
    _ ≤ ∑ j ∈ J, ∑ k ∈ range X,
        ‖minorArcBilinearWindow (minorArcDyadicPrimes P j) (M j) H 1 a c α k‖ :=
      minor_arc_bilinear_dyadic_sum_le J P hPJ X (X + H + 1) H 1 M hcut hcuts a c α
    _ ≤ K * (1 + Real.log (N : ℝ)) / Real.log 2 :=
      minor_arc_weighted_dyadic_log_sum J N hJN K hK _ hblock
    _ = _ := by dsimp [K]; ring

end TwoPointCorrelations

end OAI
end U40_21
