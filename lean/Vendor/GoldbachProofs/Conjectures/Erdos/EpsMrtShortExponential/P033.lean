import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Floor
import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P012
import Conjectures.Erdos.EpsMrtShortExponential.P025
import Conjectures.Erdos.EpsMrtShortExponential.P026
import Conjectures.Erdos.EpsMrtShortExponential.P030
import Conjectures.Erdos.EpsMrtShortExponential.P031
import Conjectures.Erdos.EpsMrtShortExponential.P032

section U33_0
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma mrt_exponential_sieve_tail (M L : ℝ) (j : ℕ) (hL : 1 ≤ L)
    (hM : M ≤ 5 * Real.log L) (hj : 220 * Real.log L ≤ (j : ℝ)) :
    Real.exp (2 * M) / (2 : ℝ) ^ j ≤ L ^ (-100 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh
    linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num),
    ← Real.exp_sub, Real.rpow_def_of_pos hLp]
  apply Real.exp_le_exp.mpr
  have horder : 110 * Real.log L ≤ (j : ℝ) * Real.log 2 := by
    calc
      _ = (220 * Real.log L) * (1 / 2 : ℝ) := by ring
      _ ≤ (j : ℝ) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hj (by norm_num)
      _ ≤ (j : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)
  nlinarith

lemma mrt_prime_band_card_le (P Q : ℝ) (hQ : 0 ≤ Q) :
    ((mrtPrimeBand P Q).card : ℝ) ≤ Q := by
  have hc : (mrtPrimeBand P Q).card ≤ (sievePrimesUpTo Q).card :=
    card_le_card sdiff_subset
  exact (show ((mrtPrimeBand P Q).card : ℝ) ≤ (sievePrimesUpTo Q).card by
    exact_mod_cast hc).trans (sievePrimesUpTo_card_le Q hQ)

theorem mrt_eventually_missing_band : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      Q ≤ Real.exp (L ^ (99 / 100 : ℝ)) →
      ∀ (A N : ℕ) [NeZero N],
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A + j.val)) ≤
        C * Real.log P / Real.log Q + 2 * L ^ (-100 : ℝ) := by
  obtain ⟨C, hC, hband⟩ := mrt_missing_band_probability
  obtain ⟨CM, _, hmass⟩ := primeReciprocalInput.rough_scale
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), hmass,
    eventually_sieve_boundary_cost 222 1 (by norm_num) (by norm_num)] with
      L hL hmass hboundary
  intro P Q hP hPQ hQmax A N _ hN
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  let r : ℕ := ⌈110 * Real.log L⌉₊
  have hrlo : 110 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < 110 * Real.log L + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hR : ((2 * r : ℕ) : ℝ) ≤ 222 * Real.log L := by
    push_cast
    nlinarith
  have hj : 220 * Real.log L ≤ ((2 * r + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hsub : mrtPrimeBand P Q ⊆
      sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))) :=
    sdiff_subset.trans (mrt_sievePrimesUpTo_mono hQmax)
  have hM : (∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) ≤ 5 * Real.log L := by
    calc
      _ ≤ ∑ p ∈ sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))), 1 / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ (5 / 4 : ℝ) * Real.log L := hmass.2
      _ ≤ _ := by nlinarith
  have ht := mrt_exponential_sieve_tail _ L (2 * r + 1) hL1 hM hj
  have hb := hboundary Q ((mrtPrimeBand P Q).card : ℝ) N (2 * r) hQ0
    (Nat.cast_nonneg _) (mrt_prime_band_card_le P Q hQ0) hQmax hR hN
  have hh := hband P Q hP hPQ A N r
  simp only [one_div] at hb hh ht
  linarith

theorem mrt_eventually_atypical_family : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (ι : Type*) [Fintype ι] (P Q : ι → ℝ),
      (∀ i, 2 ≤ P i) → (∀ i, P i ≤ Q i) →
      (∀ i, Q i ≤ Real.exp (L ^ (99 / 100 : ℝ))) →
      ∀ (A N : ℕ) [NeZero N],
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      (uniformFiniteLaw (Fin N)).probability
        (fun j => ¬mrtTypical univ (fun i => mrtPrimeBand (P i) (Q i)) (A + j.val)) ≤
        C * ∑ i, Real.log (P i) / Real.log (Q i) +
          2 * Fintype.card ι * L ^ (-100 : ℝ) := by
  obtain ⟨C, hC, hband⟩ := mrt_eventually_missing_band
  refine ⟨C, hC, ?_⟩
  filter_upwards [hband] with L hband
  intro ι _ P Q hP hPQ hQ A N _ hN
  calc
    _ ≤ ∑ i, (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand (P i) (Q i)) (A + j.val)) :=
      mrtTypical_missing_union _ _ _
    _ ≤ ∑ i, (C * Real.log (P i) / Real.log (Q i) + 2 * L ^ (-100 : ℝ)) :=
      sum_le_sum (fun i _ => hband (P i) (Q i) (hP i) (hPQ i) (hQ i) A N hN)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [mul_sum]
      congr 1
      · apply sum_congr rfl
        intro i _
        ring
      · ring

end TwoPointCorrelations

end OAI
end U33_0

section U33_1
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_sievePrimesUpTo_nat (N : ℕ) : sievePrimesUpTo (N : ℝ) = primesUpTo N := by
  ext p
  simp only [sievePrimesUpTo, primesUpTo, mem_filter, mem_Iic, Nat.floor_natCast,
    mem_range, Nat.lt_succ_iff]

lemma mrt_prime_inverse_square_sum (N : ℕ) :
    (∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 2 := by
  have hs : primesUpTo N ⊆ Ioo 0 (N + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨(mem_filter.mp hp).2.pos, mem_range.mp (mem_filter.mp hp).1⟩
  calc
    _ ≤ ∑ n ∈ Ioo 0 (N + 1), ((n : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ 2 := by simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1))

theorem mrt_smooth_distance_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (F : ℕ → ℂ), F 1 = 1 →
      (∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n) → OneBounded F →
      ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ,
      ‖∑' n : Nat.smoothNumbers (N + 1), LSeries.term F (1 + (t : ℂ) * Complex.I) n‖ ≤
        C * Real.log N * Real.exp (-squaredDistance F (mrtArchimedeanTwist t) N) := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  refine ⟨Real.exp (C + 2), Real.exp_pos _, ?_⟩
  intro F hF1 hF hFb N hN t
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hm := hC (N : ℝ) hN2
  rw [mrt_sievePrimesUpTo_nat] at hm
  have hmass := (abs_le.mp hm).2
  have hsq := mrt_prime_inverse_square_sum N
  calc
    _ ≤ Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance F (mrtArchimedeanTwist t) N +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) :=
      mrt_smooth_euler_distance_bound F hF1 hF hFb N t
    _ ≤ Real.exp (C + 2 + Real.log (Real.log N) +
        (-squaredDistance F (mrtArchimedeanTwist t) N)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hlog]

end TwoPointCorrelations

end OAI
end U33_1

section U33_2
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical

noncomputable def mrtMaskedCoefficient (F : ℕ → ℂ) (P : Finset ℕ) (n : ℕ) : ℂ :=
  F n * (mrtPrimeMask P n : ℂ)

lemma mrtMaskedCoefficient_one (F : ℕ → ℂ) (hF : F 1 = 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : mrtMaskedCoefficient F P 1 = 1 := by
  simp only [mrtMaskedCoefficient, hF, mrtPrimeMask_one P hP, Complex.ofReal_one, mul_one]

lemma mrtMaskedCoefficient_mul (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    mrtMaskedCoefficient F P (m * n) =
      mrtMaskedCoefficient F P m * mrtMaskedCoefficient F P n := by
  simp only [mrtMaskedCoefficient, hF m n hm hn, mrtPrimeMask_mul P hP,
    Complex.ofReal_mul]
  ring

lemma mrtMaskedCoefficient_oneBounded (F : ℕ → ℂ) (hF : OneBounded F)
    (P : Finset ℕ) : OneBounded (mrtMaskedCoefficient F P) := by
  intro n hn
  by_cases h : mrtPrimeAvoids P n
  · simpa [mrtMaskedCoefficient, mrtPrimeMask, h] using hF n hn
  · simp [mrtMaskedCoefficient, mrtPrimeMask, h]

lemma mrtMaskedCoefficient_term (F : ℕ → ℂ) (P : Finset ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (mrtMaskedCoefficient F P) s n =
      (mrtPrimeMask P n : ℂ) * LSeries.term F s n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, mrtMaskedCoefficient]
  ring

theorem mrt_masked_smooth_euler (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) (t : ℝ) :
    HasSum (fun n : Nat.smoothNumbers (N + 1) =>
      LSeries.term (mrtMaskedCoefficient F P) (1 + (t : ℂ) * Complex.I) n)
      (∏ p ∈ primesUpTo N \ P, (1 - mrtPrimeEulerTerm F t p)⁻¹) := by
  have hs := (mrt_smooth_euler_product (mrtMaskedCoefficient F P)
    (mrtMaskedCoefficient_one F hF1 P hP) (mrtMaskedCoefficient_mul F hF P hP)
    (mrtMaskedCoefficient_oneBounded F hFb P) N t).2
  have he : (∏ p ∈ primesUpTo N,
      (1 - mrtPrimeEulerTerm (mrtMaskedCoefficient F P) t p)⁻¹) =
      ∏ p ∈ primesUpTo N \ P, (1 - mrtPrimeEulerTerm F t p)⁻¹ := by
    have hset : primesUpTo N \ P = (primesUpTo N).filter (fun p => p ∉ P) := by
      ext p
      simp
    rw [hset, prod_filter]
    apply prod_congr rfl
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    by_cases hpP : p ∈ P <;>
      simp [mrtPrimeEulerTerm, mrtMaskedCoefficient, mrtPrimeMask_prime P hP hprime, hpP]
  rwa [he] at hs

theorem mrt_typical_smooth_euler {ι : Type*} (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, P j ⊆ primesUpTo N) (hdis : Set.PairwiseDisjoint (J : Set ι) P) :
    HasSum (fun n : Nat.smoothNumbers (N + 1) =>
      if mrtTypical J P n then LSeries.term F (1 + (t : ℂ) * Complex.I) n else 0)
      ((∏ p ∈ primesUpTo N \ J.biUnion P, (1 - mrtPrimeEulerTerm F t p)⁻¹) *
        ∏ j ∈ J, ((∏ p ∈ P j, (1 - mrtPrimeEulerTerm F t p)⁻¹) - 1)) := by
  have hprime (I : Finset ι) (hI : I ∈ J.powerset) :
      ∀ p ∈ I.biUnion P, p.Prime := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp (hP j (mem_powerset.mp hI hj) hpj)).2
  have hs := hasSum_sum (s := J.powerset) (fun I hI =>
    (mrt_masked_smooth_euler F hF1 hF hFb (I.biUnion P) (hprime I hI) N t).mul_left
      ((-1 : ℂ) ^ I.card))
  have hpoint (n : Nat.smoothNumbers (N + 1)) :
      (∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        LSeries.term (mrtMaskedCoefficient F (I.biUnion P))
          (1 + (t : ℂ) * Complex.I) n) =
      if mrtTypical J P n then LSeries.term F (1 + (t : ℂ) * Complex.I) n else 0 := by
    have hi : (∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        (mrtPrimeMask (I.biUnion P) n : ℂ)) = if mrtTypical J P n then 1 else 0 := by
      have hh := congrArg Complex.ofRealHom (mrtTypical_inclusion_exclusion J P (n : ℕ))
      simpa only [map_sum, map_mul, map_pow, map_neg, map_one, apply_ite, map_zero,
        Complex.ofRealHom_eq_coe] using hh
    simp only [mrtMaskedCoefficient_term, ← mul_assoc, ← sum_mul, hi]
    split_ifs <;> simp
  have hfun : (fun n : Nat.smoothNumbers (N + 1) =>
      ∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        LSeries.term (mrtMaskedCoefficient F (I.biUnion P))
          (1 + (t : ℂ) * Complex.I) n) =
      (fun n : Nat.smoothNumbers (N + 1) => if mrtTypical J P n then
        LSeries.term F (1 + (t : ℂ) * Complex.I) n else 0) := funext hpoint
  rw [hfun] at hs
  convert hs using 1
  exact (mrt_euler_inclusion_exclusion (primesUpTo N) J P
    (fun p => (1 - mrtPrimeEulerTerm F t p)⁻¹) hP hdis).symm

end TwoPointCorrelations

end OAI
end U33_2

section U33_3
namespace OAI

namespace TwoPointCorrelations

lemma minor_arc_integer_zero (z : ℤ) : ((z : ℝ) : UnitAddCircle) = 0 := by
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨z, by simp⟩

lemma minor_arc_centered_coe (x : ℝ) :
    ((x - (round x : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_sub, minor_arc_integer_zero, sub_zero]

lemma minor_arc_centered_difference (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤
      |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by
  have h := minor_arc_circle_norm_le ((x - (round x : ℝ)) - (y - (round y : ℝ)))
  rw [AddCircle.coe_sub, minor_arc_centered_coe, minor_arc_centered_coe] at h
  simpa only [dist_eq_norm] using h

lemma minor_arc_centered_small (x : ℝ) : |x - (round x : ℝ)| ≤ 1 / 2 := by
  simpa only [UnitAddCircle.norm_eq, abs_one] using
    (AddCircle.norm_le_half_period (1 : ℝ) (by norm_num) (x := (x : UnitAddCircle)))

end TwoPointCorrelations

end OAI
end U33_3

section U33_4
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical

theorem mrt_sparse_majorized_energy {ι : Type*} (K P : Finset ι) (hPK : P ⊆ K)
    (w freq : ι → ℝ) (a : ι → ℂ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (hwP : ∀ n ∈ P, 1 ≤ w n) (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖mrtExponentialPolynomial K (fun n => (w n:ℂ)) freq (t-s)‖ ≤
        A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial P a freq t‖^2) ≤
      (8*A+(S.card:ℝ)*D) * ∑ n ∈ P, ‖a n‖^2 := by
  let b := fun n => if n ∈ P then a n/(w n:ℂ) else 0
  have hb (n : ι) (hn : n ∈ P) : (w n:ℂ)*b n = a n := by
    have hpos : 0 < w n := lt_of_lt_of_le zero_lt_one (hwP n hn)
    have hnz : (w n:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    dsimp only [b]
    rw [ite_eq_left hn]
    field_simp
  have he (t : ℝ) : mrtExponentialPolynomial K (fun n => (w n:ℂ)*b n) freq t =
      mrtExponentialPolynomial P a freq t := by
    unfold mrtExponentialPolynomial
    calc
      _ = ∑ n ∈ P, (w n:ℂ)*b n*Complex.exp (((freq n*t:ℝ):ℂ)*I) := by
        symm
        apply sum_subset hPK
        intro n _ hn
        simp [b,hn]
      _ = _ := sum_congr rfl (fun n hn => by rw [hb n hn])
  have hmass : (∑ n ∈ K, w n*‖b n‖^2) ≤ ∑ n ∈ P, ‖a n‖^2 := by
    calc
      _ = ∑ n ∈ P, w n*‖b n‖^2 := by
        symm
        apply sum_subset hPK
        intro n _ hn
        simp [b,hn]
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        have hpos : 0 < w n := lt_of_lt_of_le zero_lt_one (hwP n hn)
        dsimp only [b]
        rw [ite_eq_left hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos]
        calc
          _ = ‖a n‖^2/w n := by field_simp
          _ ≤ _ := div_le_self (sq_nonneg _) (hwP n hn)
  have h := mrt_sparse_weighted_row_energy K w freq b hw S hsep hA hD hkernel
  simp_rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left hmass (by positivity))

end TwoPointCorrelations

end OAI
end U33_4

section U33_5
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem minor_arc_window_fourth (P : Finset ℕ) (X M H d : ℕ) (hd : 0 < d)
    (hP : ∀ p ∈ P, 0 < p ∧ ∀ q ∈ P, q ≤ 2 * p)
    (c θ : ℕ → ℂ) (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) (hθ : ∀ k, ‖θ k‖ ≤ 1)
    (α V : ℝ) (hV : ∀ p ∈ P, (H : ℝ) / (d * p : ℕ) + 1 ≤ V) :
    (∑ m ∈ range M, ‖∑ p ∈ P, ∑ k ∈ range X,
      minorArcWindowTerm M (d * p) k H (c p * θ k) (α * p) m‖ ^ 4) ≤
      (X * (3 * H + 1) ^ 3 : ℕ) *
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
          minorArcGeometricBound V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄)) := by
  classical
  let f := fun v : ℕ × ℕ =>
    minorArcWindowTerm M (d * v.1) v.2 H (c v.1 * θ v.2) (α * v.1)
  have he := minor_arc_fourth_moment_bound (P ×ˢ range X) (range M) f
  dsimp [f] at he
  simp only [sum_product] at he
  simp_rw [sum_comm (s := range X) (t := P)] at he
  apply he.trans
  simp only [mul_sum]
  apply sum_le_sum
  intro p₁ hp₁
  apply sum_le_sum
  intro p₂ hp₂
  apply sum_le_sum
  intro p₃ hp₃
  apply sum_le_sum
  intro p₄ hp₄
  have hcoef (p : ℕ) (hp : p ∈ P) (k : ℕ) : ‖c p * θ k‖ ≤ 1 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (hc p hp) (hθ k) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have h := minor_arc_origin_kernel_sum X M (d * p₁) (d * p₂) (d * p₃) (d * p₄) H
    (Nat.mul_pos hd (hP p₁ hp₁).1)
    (Nat.mul_pos hd (hP p₂ hp₂).1)
    (Nat.mul_pos hd (hP p₃ hp₃).1)
    (Nat.mul_pos hd (hP p₄ hp₄).1)
    (by nlinarith [(hP p₁ hp₁).2 p₂ hp₂])
    (by nlinarith [(hP p₁ hp₁).2 p₃ hp₃])
    (by nlinarith [(hP p₁ hp₁).2 p₄ hp₄])
    (fun k => c p₁ * θ k) (fun k => c p₂ * θ k)
    (fun k => c p₃ * θ k) (fun k => c p₄ * θ k)
    (hcoef p₁ hp₁) (hcoef p₂ hp₂) (hcoef p₃ hp₃) (hcoef p₄ hp₄)
    (α * p₁) (α * p₂) (α * p₃) (α * p₄) V (hV p₁ hp₁)
  have hphase : α * (p₁ : ℝ) + α * p₂ - α * p₃ - α * p₄ =
      α * ((p₁ : ℝ) + p₂ - p₃ - p₄) := by ring
  rw [hphase] at h
  exact h

end TwoPointCorrelations

end OAI
end U33_5

section U33_6
namespace OAI

namespace TwoPointCorrelations

open Finset Complex

noncomputable def halaszLogCoefficient {k : ℕ} (t z : ℝ) (j : Fin k) : ℝ :=
  t*(-1:ℝ)^j.val/(2*Real.pi*(j.val+1)*z^(j.val+1))

lemma halasz_log_coefficient_ne_zero {k : ℕ} {t z : ℝ}
    (ht : t≠0) (hz : z≠0) (j : Fin k) : halaszLogCoefficient t z j≠0 := by
  unfold halaszLogCoefficient
  exact div_ne_zero (mul_ne_zero ht (pow_ne_zero _ (by norm_num)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (by positivity)) (pow_ne_zero _ hz))

lemma halasz_log_coefficient_abs {k : ℕ} (t z : ℝ) (j : Fin k) :
    |halaszLogCoefficient t z j|=|t|/(2*Real.pi*(j.val+1)*|z|^(j.val+1)) := by
  simp only [halaszLogCoefficient,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    mul_one,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_pos Real.pi_pos]
  rw [abs_of_nonneg (show 0≤(j.val:ℝ)+1 by positivity)]

lemma halasz_log_taylor_character (k : ℕ) (t : ℝ) {z : ℝ} (hz : z≠0) (a b : ℕ) :
    halaszVinogradovCharacter (fun j : Fin k => ((a^(j.val+1):ℕ):ℤ))
      (halaszScaledFrequency (halaszLogCoefficient t z)
        (fun j => ((b^(j.val+1):ℕ):ℤ)))=
      Complex.exp (Complex.I*((t*halaszLogTaylor k z ((a*b:ℕ):ℝ):ℝ):ℂ)) := by
  have he (j : Fin k) :
      fourier ((a^(j.val+1):ℕ):ℤ)
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => ((b^(j.val+1):ℕ):ℤ)) j)=
      Complex.exp (Complex.I*((t*((-1:ℝ)^j.val*
        (((a*b:ℕ):ℝ)/z)^(j.val+1)/(j.val+1)):ℝ):ℂ)) := by
    dsimp only [halaszScaledFrequency]
    rw [fourier_coe_apply]
    dsimp only [halaszLogCoefficient]
    congr 1
    push_cast
    have hzC : (z:ℂ)≠0 := by exact_mod_cast hz
    have hpiC : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    simp only [div_pow,mul_pow]
    field_simp [hzC,hpiC]
  unfold halaszVinogradovCharacter
  simp_rw [he]
  rw [← Complex.exp_sum]
  congr 1
  rw [halaszLogTaylor,← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [mul_sum,mul_sum]

end TwoPointCorrelations

end OAI
end U33_6

section U33_7
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_integer_interval_card (S : Finset ℤ) {a b : ℝ} (hab : a≤b)
    (hS : ∀ d∈S,a≤(d:ℝ) ∧ (d:ℝ)≤b) : (S.card:ℝ)≤b-a+1 := by
  have hcf : ⌈a⌉≤⌊b⌋+1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact hab.trans (Int.lt_floor_add_one b).le
  have hsub : S⊆Icc ⌈a⌉ ⌊b⌋ := by
    intro d hd
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (hS d hd).1,Int.le_floor.mpr (hS d hd).2⟩
  have hcard : ((Icc ⌈a⌉ ⌊b⌋).card:ℝ)=(⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈a⌉ ⌊b⌋ hcf
  have hh : (S.card:ℝ)≤((Icc ⌈a⌉ ⌊b⌋).card:ℝ) := by
    exact_mod_cast card_le_card hsub
  rw [hcard] at hh
  linarith [Int.floor_le b,Int.le_ceil a]

theorem halasz_integer_window_card (S : Finset ℤ) {K γ δ : ℝ}
    (hK : 0≤K) (hγ : 0<γ) (hδ : 0≤δ) (hδhalf : δ≤1/2)
    (hS : ∀ d∈S, |(d:ℝ)|≤K ∧ ‖((γ*(d:ℝ):ℝ):AddCircle (1:ℝ))‖≤δ) :
    (S.card:ℝ)≤4*K*δ+2*K*γ+4*δ/γ+2 := by
  let f : ℤ → ℤ := fun d => round (γ*(d:ℝ))
  have hnear (d : ℤ) (hd : d∈S) : |γ*(d:ℝ)-(f d:ℝ)|≤δ := by
    simpa only [AddCircle.norm_eq,inv_one,one_mul,mul_one,f] using (hS d hd).2
  have himage : ∀ j∈S.image f, -K*γ-δ≤(j:ℝ) ∧ (j:ℝ)≤K*γ+δ := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    have hdK := abs_le.mp (hS d hd).1
    have hnd := abs_le.mp (hnear d hd)
    constructor <;> nlinarith
  have hjcard := halasz_integer_interval_card (S.image f)
    (show -K*γ-δ≤K*γ+δ by nlinarith [mul_nonneg hK hγ.le]) himage
  have hfcard (j : ℤ) : ((S.filter (fun d => f d=j)).card:ℝ)≤2*δ/γ+1 := by
    have hh := halasz_integer_interval_card (S.filter (fun d => f d=j))
      (show ((j:ℝ)-δ)/γ≤((j:ℝ)+δ)/γ from
        (div_le_div_iff_of_pos_right hγ).mpr (by linarith)) (by
          intro d hd
          obtain ⟨hd,hf⟩ := mem_filter.mp hd
          have hn := abs_le.mp (hnear d hd)
          rw [hf] at hn
          constructor
          · apply (div_le_iff₀ hγ).mpr
            nlinarith [hn.2]
          · apply (le_div_iff₀ hγ).mpr
            nlinarith [hn.1])
    convert hh using 1; ring
  have hsum : (S.card:ℝ)=∑ j∈S.image f,((S.filter (fun d => f d=j)).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_image f S
  calc
    _ = _ := hsum
    _ ≤ ∑ _j∈S.image f,(2*δ/γ+1) := sum_le_sum (fun j _ => hfcard j)
    _ = ((S.image f).card:ℝ)*(2*δ/γ+1) := by simp; ring
    _ ≤ (2*K*γ+2*δ+1)*(2*δ/γ+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ _ := by
      have hδ2 : 4*δ^2≤2*δ := by nlinarith
      have hγ0 : γ≠0 := ne_of_gt hγ
      apply (le_of_sub_nonneg ?_)
      field_simp
      nlinarith

end TwoPointCorrelations

end OAI
end U33_7

section U33_8
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Finset Set
open scoped Classical

private lemma relative_box_integrable (S : Finset ℕ) (a : ℕ → ℂ)
    {N : ℝ} (hN : 0 < N) (r : ℝ) :
    Integrable (fun z : ℝ × ℝ => z.1 * ‖mrtIntervalSum S a z.1 (z.1*z.2)‖^2)
      ((volume.restrict (Ioc N (3*N))).prod (volume.restrict (Ioc 0 r))) := by
  rw [Measure.prod_restrict]
  apply Measure.integrableOn_of_bounded
    (by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne)
    (by
      exact (measurable_fst.mul
        ((mrt_interval_sum_measurable S a measurable_fst
          (measurable_fst.mul measurable_snd)).norm.pow_const 2)).aestronglyMeasurable)
    (M := 3*N*(∑ n ∈ S, ‖a n‖)^2)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  have hx : 0 < z.1 := lt_trans hN hz.1.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le (sq_nonneg _))]
  exact mul_le_mul hz.1.2
    (pow_le_pow_left₀ (norm_nonneg _) (mrt_interval_sum_norm S a _ _) 2)
    (sq_nonneg _) (by positivity)

private lemma relative_rescale (S : Finset ℕ) (a : ℕ → ℂ)
    {x H r : ℝ} (hH : 0 ≤ H) (hHr : H ≤ x*r) :
    (∫ w in 0..H, ‖mrtIntervalSum S a x w‖^2) ≤
      ∫ u in 0..r, x * ‖mrtIntervalSum S a x (x*u)‖^2 := by
  calc
    _ ≤ ∫ w in 0..x*r, ‖mrtIntervalSum S a x w‖^2 :=
      intervalIntegral.integral_mono_interval le_rfl hH hHr
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (mrt_interval_sum_sq_intervalIntegrable S a (x := fun _ => x) (h := id)
          measurable_const measurable_id _ _)
    _ = x * ∫ u in 0..r, ‖mrtIntervalSum S a x (x*u)‖^2 := by
      simpa only [mul_zero, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left
          (a := 0) (b := r) (fun w => ‖mrtIntervalSum S a x w‖^2) x).symm
    _ = _ := (intervalIntegral.integral_const_mul _ _).symm

theorem mrt_fixed_window_log_energy (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {N h : ℝ} (hN : 0 < N) (hh : 0 < h) (hhN : h ≤ N) :
    (∫ x in N..2*N, ‖mrtIntervalSum S a x h‖^2) ≤
      (162 * N^4 / h) *
        ∫ u in 0..(3*h/N), ∫ y : ℝ,
          ‖mrtLogWindow S a (Real.log (1+u)) y‖^2 := by
  let r : ℝ := 3*h/N
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr3 : r ≤ 3 := by dsimp [r]; apply (div_le_iff₀ hN).mpr; linarith
  have hi := relative_box_integrable S a hN r
  have hleft : IntervalIntegrable
      (fun x => ∫ w in 0..3*h, ‖mrtIntervalSum S a x w‖^2) volume N (3*N) :=
    mrt_interval_sum_sq_inner S a _ _ (by positivity)
  have hright : IntervalIntegrable
      (fun x => ∫ u in 0..r, x * ‖mrtIntervalSum S a x (x*u)‖^2)
      volume N (3*N) := by
    rw [intervalIntegrable_iff, uIoc_of_le (by linarith : N ≤ 3*N)]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hr0] using! hi.integral_prod_left
  have hres := intervalIntegral.integral_mono_on (by linarith : N ≤ 3*N)
    hleft hright (fun x hx => relative_rescale S a
      (by positivity) (by
        dsimp [r]
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hN).mpr
        have := mul_le_mul_of_nonneg_right hx.1 (show 0 ≤ 3*h by positivity)
        nlinarith))
  have hswap :
      (∫ x in N..3*N, ∫ u in 0..r, x * ‖mrtIntervalSum S a x (x*u)‖^2) =
      ∫ u in 0..r, ∫ x in N..3*N, x * ‖mrtIntervalSum S a x (x*u)‖^2 := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : N ≤ 3*N),
      intervalIntegral.integral_of_le hr0]
    exact integral_integral_swap hi
  have houter : IntervalIntegrable
      (fun u => ∫ x in N..3*N, x * ‖mrtIntervalSum S a x (x*u)‖^2)
      volume 0 r := by
    rw [intervalIntegrable_iff, uIoc_of_le hr0]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le (by linarith : N ≤ 3*N)] using!
      hi.integral_prod_right
  have hlog := intervalIntegral.integral_mono_on hr0 houter
    ((mrt_log_window_energy_intervalIntegrable S a hr0 hr3).const_mul ((3*N)^4))
    (fun u hu => mrt_relative_window_energy S hn a hN hu.1)
  rw [intervalIntegral.integral_const_mul] at hlog
  calc
    _ ≤ (2/h) * ∫ x in N..3*N, ∫ w in 0..3*h,
        ‖mrtIntervalSum S a x w‖^2 := mrt_additive_window_rectangular S a hN hh hhN
    _ ≤ (2/h) * ∫ x in N..3*N, ∫ u in 0..r,
        x * ‖mrtIntervalSum S a x (x*u)‖^2 :=
      mul_le_mul_of_nonneg_left hres (by positivity)
    _ = (2/h) * ∫ u in 0..r, ∫ x in N..3*N,
        x * ‖mrtIntervalSum S a x (x*u)‖^2 := by rw [hswap]
    _ ≤ (2/h) * ((3*N)^4 * ∫ u in 0..r, ∫ y : ℝ,
        ‖mrtLogWindow S a (Real.log (1+u)) y‖^2) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by dsimp [r]; ring

theorem mrt_fixed_window_fourier_energy (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {N h : ℝ} (hN : 0 < N) (hh : 0 < h) (hhN : h ≤ N) :
    (∫ x in N..2*N, ‖mrtIntervalSum S a x h‖^2) ≤
      (486 * N^3 / (2*Real.pi)) *
        ∫ t : ℝ, mrtWindowKernel (3*h/N) t * ‖mrtLogDirichlet S a t‖^2 := by
  have hr0 : 0 ≤ 3*h/N := by positivity
  have hr3 : 3*h/N ≤ 3 := by apply (div_le_iff₀ hN).mpr; linarith
  calc
    _ ≤ (162*N^4/h) * ∫ u in 0..(3*h/N), ∫ y : ℝ,
        ‖mrtLogWindow S a (Real.log (1+u)) y‖^2 :=
      mrt_fixed_window_log_energy S hn a hN hh hhN
    _ ≤ (162*N^4/h) * ((3*h/N)*(2*Real.pi)⁻¹ *
        ∫ t : ℝ, mrtWindowKernel (3*h/N) t * ‖mrtLogDirichlet S a t‖^2) :=
      mul_le_mul_of_nonneg_left (mrt_log_window_kernel_average S a hr0 hr3) (by positivity)
    _ = _ := by field_simp; ring

end TwoPointCorrelations

end OAI
end U33_8

section U33_9
namespace OAI

namespace J970

section

open Set
namespace ErdosAlgebraicCurve
open ErdosCriticalGeometry ErdosImplicitCurvature ErdosDivisibleInflection ErdosLocalFiberGraphs

theorem finite_real_preimage (A : Set ℂ) (hA : A.Finite) :
    (Complex.ofReal ⁻¹' A).Finite ∧ (Complex.ofReal ⁻¹' A).ncard ≤ A.ncard := by
  refine ⟨hA.preimage Complex.ofReal_injective.injOn,?_⟩
  exact ncard_le_ncard_of_injOn Complex.ofReal (fun _ h => h) Complex.ofReal_injective.injOn hA

theorem real_vertical_nonzero (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) (x : ℝ) : verticalPolynomial Q x ≠ 0 := by
  intro hz
  have hdegC : 1 < (complexify Q).totalDegree := by rwa [complexify_totalDegree]
  let P := ErdosBivariateResultant.specialize (nestedY ℂ (complexify Q)) (x : ℂ)
  have hp : P ≠ 0 := nonlinear_fibers_nonzero (complexify Q) hQ hdegC x
  have hroot : ∀ y : ℝ, P.IsRoot (y : ℂ) := by
    intro y
    have hy : peval Q x y = 0 := by rw [← verticalPolynomial_eval,hz,Polynomial.eval_zero]
    change ErdosBivariateResultant.beval (nestedY ℂ (complexify Q)) (x : ℂ) (y : ℂ) = 0
    rw [beval_nested,complexify_eval,← peval_eq_eval_pair,hy,Complex.ofReal_zero]
  have hinf : (range Complex.ofReal).Infinite := infinite_range_of_injective Complex.ofReal_injective
  apply hinf
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  rintro y ⟨z,rfl⟩
  exact hroot z

end ErdosAlgebraicCurve

end

end J970

end OAI
end U33_9

section U33_10
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def oscillatoryReciprocalLog (t x : ℝ) : ℝ :=
  (1 - Real.cos (t * Real.log x)) * reciprocalLog x

lemma reciprocalLog_size {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |reciprocalLog x| ≤ 1 / x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  unfold reciprocalLog
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hl0).mpr
  have hh := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hx0.le)
  simpa only [mul_one, one_div] using hh

lemma reciprocalLog_deriv_size {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |deriv reciprocalLog x| ≤ 2 / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(reciprocalLog_hasDerivAt hx).deriv, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ (2 * Real.log x ^ 2) / (x ^ 2 * Real.log x ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (Real.log x - 1)]
    _ = _ := by field_simp

lemma oscillatoryReciprocalLog_hasDerivAt (t x : ℝ) (hx : 1 < x) :
    HasDerivAt (oscillatoryReciprocalLog t)
      ((t * Real.sin (t * Real.log x) / x) * reciprocalLog x +
        (1 - Real.cos (t * Real.log x)) * deriv reciprocalLog x) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hg := ((Real.hasDerivAt_cos (t * Real.log x)).comp x
    ((Real.hasDerivAt_log hx0).const_mul t)).const_sub 1
  have hh := hg.mul (reciprocalLog_hasDerivAt hx)
  convert hh using 1
  · rfl
  · rw [(reciprocalLog_hasDerivAt hx).deriv]
    simp only [div_eq_mul_inv, Function.comp_def]
    ring

lemma oscillatoryReciprocalLog_bounds (t x : ℝ) (ht : |t| ≤ 2)
    (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |oscillatoryReciprocalLog t x| ≤ 2 / x ∧
      |deriv (oscillatoryReciprocalLog t) x| ≤ 6 / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hg : |1 - Real.cos (t * Real.log x)| ≤ 2 :=
    (abs_of_nonneg (one_sub_cos_bounds _).1).trans_le (one_sub_cos_bounds _).2
  have hs : |t * Real.sin (t * Real.log x) / x| ≤ 2 / x := by
    rw [abs_div, abs_mul, abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ hx0.le
    exact (mul_le_mul ht (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 2)
  have hrec := reciprocalLog_size hx hl
  have hdrec := reciprocalLog_deriv_size hx hl
  constructor
  · unfold oscillatoryReciprocalLog
    rw [abs_mul]
    calc
      _ ≤ 2 * (1 / x) := mul_le_mul hg hrec (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [(oscillatoryReciprocalLog_hasDerivAt t x hx).deriv]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (2 / x) * (1 / x) + 2 * (2 / x ^ 2) := add_le_add (mul_le_mul hs hrec (abs_nonneg _) (by positivity))
          (mul_le_mul hg hdrec (abs_nonneg _) (by norm_num))
      _ = _ := by field_simp; ring

theorem oscillatory_theta_error (c : ℕ → ℝ) (α K a b t : ℝ)
    (hK : 0 ≤ K) (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (ht : |t| ≤ 2)
    (hE : ∀ x ∈ Set.Icc a b,
      |partialCoefficientSum c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, oscillatoryReciprocalLog t n * c n) -
      α * (∫ x in a..b, oscillatoryReciprocalLog t x)| ≤ 10 * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have hx1 (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha1.trans_le hx.1
  have hl (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (ha.trans hx.1)
  suffices hh : |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, oscillatoryReciprocalLog t n * c n) -
      α * (∫ x in a..b, oscillatoryReciprocalLog t x)| ≤ (2 * 2 + 6) * K / Real.log a by
    norm_num at hh
    exact hh
  apply weighted_theta_error c α K 2 6 a b hK (by norm_num) (by norm_num) ha hab
  · intro x hx
    exact (oscillatoryReciprocalLog_hasDerivAt t x (hx1 x hx)).differentiableAt
  · intro x hx
    have hxn : x ≠ 0 := (zero_lt_one.trans (hx1 x hx)).ne'
    have hln : Real.log x ≠ 0 := (Real.log_pos (hx1 x hx)).ne'
    have hc : ContDiffAt ℝ 2 (oscillatoryReciprocalLog t) x := by
      unfold oscillatoryReciprocalLog reciprocalLog
      fun_prop (disch := assumption)
    exact (hc.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  · exact fun x hx => (oscillatoryReciprocalLog_bounds t x ht (hx1 x hx) (hl x hx)).1
  · exact fun x hx => (oscillatoryReciprocalLog_bounds t x ht (hx1 x hx) (hl x hx)).2
  · exact hE

end TwoPointCorrelations

end OAI
end U33_10

section U33_11
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

noncomputable def modFiveSummatory (χ : DirichletCharacter ℂ 5) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod 5)

noncomputable def modFiveAbelKernel (χ : DirichletCharacter ℂ 5) (s : ℂ) (t : ℝ) : ℂ :=
  modFiveSummatory χ t * (t : ℂ) ^ (-(s + 1))

noncomputable def modFiveAbelIntegral (χ : DirichletCharacter ℂ 5) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), modFiveAbelKernel χ s t

lemma modFiveSummatory_measurable (χ : DirichletCharacter ℂ 5) :
    Measurable (modFiveSummatory χ) := by
  exact (measurable_from_nat (f := fun N => ∑ n ∈ Icc 1 N, χ (n : ZMod 5))).comp
    Nat.measurable_floor

lemma modFiveSummatory_norm (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (t : ℝ) :
    ‖modFiveSummatory χ t‖ ≤ 4 :=
  modFive_character_Icc_norm χ hχ ⌊t⌋₊

lemma modFiveAbelKernel_measurable (χ : DirichletCharacter ℂ 5) (s : ℂ) :
    AEStronglyMeasurable (modFiveAbelKernel χ s) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
  exact (modFiveSummatory_measurable χ).aestronglyMeasurable.mul
    (hpow.aestronglyMeasurable measurableSet_Ioi)

lemma modFiveAbelKernel_norm_le (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖modFiveAbelKernel χ s t‖ ≤ 4 * t ^ (-(s.re + 1)) := by
  rw [modFiveAbelKernel, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.neg_re,
    Complex.add_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right (modFiveSummatory_norm χ hχ t)
    (Real.rpow_nonneg (zero_lt_one.trans ht).le _)

theorem modFiveAbelKernel_integrable (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (modFiveAbelKernel χ s) (Set.Ioi (1 : ℝ)) := by
  have hmajor : IntegrableOn (fun t : ℝ => 4 * t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one).const_mul 4
  refine hmajor.mono' (modFiveAbelKernel_measurable χ s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact modFiveAbelKernel_norm_le χ hχ s ht

lemma modFiveAbelKernel_integral_norm (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi (1 : ℝ), modFiveAbelKernel χ s t‖ ≤ 4 / s.re := by
  have hexp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), 4 * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul 4)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact modFiveAbelKernel_norm_le χ hχ s ht
    _ = 4 / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
      field_simp [ne_of_gt hs]
      ring

theorem modFiveAbelIntegral_norm (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖modFiveAbelIntegral χ s‖ ≤ 4 * ‖s‖ / s.re := by
  rw [modFiveAbelIntegral, norm_mul]
  calc
    _ ≤ ‖s‖ * (4 / s.re) :=
      mul_le_mul_of_nonneg_left (modFiveAbelKernel_integral_norm χ hχ hs) (norm_nonneg s)
    _ = _ := by ring

theorem modFiveAbelIntegral_eq_LFunction (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    modFiveAbelIntegral χ s = DirichletCharacter.LFunction χ s :=
  (modFive_LFunction_Abel χ hχ hs).symm

end TwoPointCorrelations

end OAI
end U33_11

section U33_12
namespace OAI

namespace TwoPointCorrelations

open Complex Set MeasureTheory
open scoped Classical

noncomputable def modFiveTriangle (x : ℝ) : ℂ :=
  ((max (1 - x) 0 : ℝ) : ℂ)

lemma modFiveTriangle_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin modFiveTriangle s (1 / (s * (s + 1))) := by
  have h0 := hasMellin_one_Ioc hs
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simpa using (show 0 < s.re + 1 by linarith))
  have hd := hasMellin_sub h0.1 h1.1
  rw [h0.2, h1.2] at hd
  have he : ∀ t ∈ Ioi (0 : ℝ), modFiveTriangle t =
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
        (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
      simp [modFiveTriangle, indicator_of_mem hm, max_eq_left (sub_nonneg.mpr ht1)]
    · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [modFiveTriangle, indicator_of_notMem hm, max_eq_right (by linarith : 1 - t ≤ 0)]
  have hc : MellinConvergent modFiveTriangle s := by
    exact hd.1.congr_fun (fun t ht => by rw [he t ht]) measurableSet_Ioi
  refine ⟨hc, ?_⟩
  calc
    mellin modFiveTriangle s = mellin
        (fun t => (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
          (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t) s := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [he t ht]
    _ = 1 / s - 1 / (s + 1) := hd.2
    _ = _ := by
      have hs0 : s ≠ 0 := by intro h; simp [h] at hs
      have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      field_simp
      ring

lemma modFiveTriangle_continuous : Continuous modFiveTriangle := by
  unfold modFiveTriangle
  fun_prop

lemma modFiveTriangle_verticalIntegrable {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Complex.VerticalIntegrable (mellin modFiveTriangle) σ := by
  have hi := modFivePerronKernel_integrable (by norm_num : (0 : ℝ) < 1) hσ
  apply hi.congr
  filter_upwards [] with t
  have hs : 0 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using (show 0 < σ by linarith)
  rw [(modFiveTriangle_hasMellin hs).2]
  simp [modFivePerronKernel]

theorem modFivePerron_inversion {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.VerticalIntegral' (modFivePerronKernel x) σ = modFiveTriangle (1 / x) := by
  have hsp : 0 < σ := by linarith
  have hi := mellinInv_mellin_eq σ modFiveTriangle (one_div_pos.mpr hx)
    (modFiveTriangle_hasMellin (by simpa using hsp)).1
    (modFiveTriangle_verticalIntegrable hσ) (modFiveTriangle_continuous.continuousAt)
  have hpoint : ∀ t : ℝ,
      ((1 / x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin modFiveTriangle ((σ : ℂ) + (t : ℂ) * Complex.I) =
          modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [show (1 / x : ℝ) = x⁻¹ by ring, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hx.le, Complex.cpow_neg, inv_inv,
      (modFiveTriangle_hasMellin (by simpa using hsp)).2]
    unfold modFivePerronKernel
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

lemma modFivePerron_gt_one {x σ : ℝ} (hx : 1 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.VerticalIntegral' (modFivePerronKernel x) σ = 1 - 1 / (x : ℂ) := by
  rw [modFivePerron_inversion (zero_lt_one.trans hx) hσ]
  have hi : (1 : ℝ) / x ≤ 1 := (div_le_one (zero_lt_one.trans hx)).mpr hx.le
  rw [modFiveTriangle, max_eq_left (sub_nonneg.mpr hi)]
  push_cast
  rfl

lemma modFivePerron_lt_one {x σ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hσ : 1 / 2 ≤ σ) :
    Erdos970.VerticalIntegral' (modFivePerronKernel x) σ = 0 := by
  rw [modFivePerron_inversion hx hσ]
  have hi : (1 : ℝ) ≤ 1 / x := (le_div_iff₀ hx).mpr (by simpa using hx1.le)
  rw [modFiveTriangle, max_eq_right (sub_nonpos.mpr hi)]
  rfl

end TwoPointCorrelations

end OAI
end U33_12

section U33_13
namespace OAI

namespace TwoPointCorrelations

open Complex

noncomputable def halaszPerronWindowKernel (x δ : ℝ) (s : ℂ) : ℂ :=
  (((1 + δ : ℝ) : ℂ) * modFivePerronKernel ((1 + δ) * x) s -
    modFivePerronKernel x s) / (δ : ℂ)

lemma halasz_exp_window_difference {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) * (Real.log (1 + δ) : ℂ)) - 1‖ ≤
      δ * (3 + |t|) := by
  have hy : 0 < 1 + δ := by linarith
  have hlog0 : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hlog : Real.log (1 + δ) ≤ δ := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hy
  let z := Complex.exp (((t * Real.log (1 + δ) : ℝ) : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz1 : ‖z - 1‖ ≤ |t| * Real.log (1 + δ) := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * Real.log (1 + δ))
    simpa only [z, mul_comm Complex.I, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog0] using h
  have he : Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) *
      (Real.log (1 + δ) : ℂ)) = (((1 + δ) ^ 2 : ℝ) : ℂ) * z := by
    rw [show ((2 : ℂ) + (t : ℂ) * Complex.I) * (Real.log (1 + δ) : ℂ) =
      ((2 * Real.log (1 + δ) : ℝ) : ℂ) +
        (((t * Real.log (1 + δ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp]
    congr 1
    exact_mod_cast (show Real.exp (2 * Real.log (1 + δ)) = (1 + δ) ^ 2 by
      simpa only [Nat.cast_ofNat, Real.exp_log hy] using Real.exp_nat_mul (Real.log (1 + δ)) 2)
  rw [he, show (((1 + δ) ^ 2 : ℝ) : ℂ) * z - 1 =
    (((1 + δ) ^ 2 - 1 : ℝ) : ℂ) * z + (z - 1) by push_cast; ring]
  calc
    _ ≤ ‖(((1 + δ) ^ 2 - 1 : ℝ) : ℂ) * z‖ + ‖z - 1‖ := norm_add_le _ _
    _ ≤ ((1 + δ) ^ 2 - 1) + |t| * Real.log (1 + δ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one,
        abs_of_nonneg (by nlinarith : 0 ≤ (1 + δ) ^ 2 - 1)]
      exact add_le_add le_rfl hz1
    _ ≤ δ * (3 + |t|) := by
      have hm := mul_le_mul_of_nonneg_left hlog (abs_nonneg t)
      nlinarith

lemma halasz_perron_window_factor {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (s : ℂ) :
    halaszPerronWindowKernel x δ s =
      (x : ℂ) ^ s * (Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) - 1) /
        ((δ : ℂ) * s * (s + 1)) := by
  have hy : 0 < 1 + δ := by linarith
  have hyexp : ((1 + δ : ℝ) : ℂ) * ((1 + δ : ℝ) : ℂ) ^ s =
      Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) := by
    calc
      _ = ((1 + δ : ℝ) : ℂ) ^ (s + 1) := by
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), Complex.cpow_one]
        ring
      _ = _ := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_log hy.le]
        congr 1
        ring
  unfold halaszPerronWindowKernel modFivePerronKernel
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le hx.le]
  calc
    _ = (x : ℂ) ^ s *
        (((1 + δ : ℝ) : ℂ) * ((1 + δ : ℝ) : ℂ) ^ s - 1) /
          ((δ : ℂ) * s * (s + 1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hyexp]

theorem halasz_perron_window_bound {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖halaszPerronWindowKernel x δ (1 + (t : ℂ) * Complex.I)‖ ≤
      4 * x / ‖1 + (t : ℂ) * Complex.I‖ := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have hs : 1 ≤ ‖s‖ := by simpa [s] using Complex.abs_re_le_norm s
  have hs1 : 2 ≤ ‖s + 1‖ := by
    have h := Complex.abs_re_le_norm (s + 1)
    norm_num [s] at h
    exact h
  have ht : |t| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
  have hs0 : 0 < ‖s‖ := by linarith
  have hs10 : 0 < ‖s + 1‖ := by linarith
  have he : ‖Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) - 1‖ ≤
      δ * (4 * ‖s + 1‖) := by
    have he := halasz_exp_window_difference hδ hδ1 t
    have hshape : s + 1 = (2 : ℂ) + (t : ℂ) * Complex.I := by dsimp [s]; ring
    rw [hshape]
    apply he.trans
    have hnorm : 3 + |t| ≤ 4 * ‖s + 1‖ := by linarith
    rw [← hshape]
    exact mul_le_mul_of_nonneg_left hnorm hδ.le
  rw [halasz_perron_window_factor hx hδ, norm_div, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  change x ^ s.re * ‖Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) - 1‖ /
    ‖(δ : ℂ) * s * (s + 1)‖ ≤ 4 * x / ‖s‖
  have hre : s.re = 1 := by simp [s]
  rw [hre, Real.rpow_one, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hδ]
  calc
    _ ≤ x * (δ * (4 * ‖s + 1‖)) / (δ * ‖s‖ * ‖s + 1‖) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hx.le) (by positivity)
    _ = _ := by field_simp [ne_of_gt hδ, ne_of_gt hs0, ne_of_gt hs10]

theorem halasz_perron_window_tail {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖halaszPerronWindowKernel x δ (1 + (t : ℂ) * Complex.I)‖ ≤
      20 * x / (δ * (1 + t ^ 2)) := by
  have hy : 0 < 1 + δ := by linarith
  have hk1 := modFive_perron_kernel_vertical (mul_pos hy hx) (by norm_num : (1 / 2 : ℝ) ≤ 1) t
  have hk0 := modFive_perron_kernel_vertical hx (by norm_num : (1 / 2 : ℝ) ≤ 1) t
  simp only [Real.rpow_one] at hk1 hk0
  unfold halaszPerronWindowKernel
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  apply (div_le_div_of_nonneg_right (norm_sub_le _ _) hδ.le).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have htop : (1 + δ) * ‖modFivePerronKernel ((1 + δ) * x)
      (1 + (t : ℂ) * Complex.I)‖ + ‖modFivePerronKernel x (1 + (t : ℂ) * Complex.I)‖ ≤
      20 * x / (1 + t ^ 2) := by
    calc
      _ ≤ (1 + δ) * (4 * ((1 + δ) * x) / (1 + t ^ 2)) + 4 * x / (1 + t ^ 2) := add_le_add (mul_le_mul_of_nonneg_left hk1 hy.le) hk0
      _ ≤ _ := by
        have hδ2 : (1 + δ) ^ 2 ≤ 4 := by nlinarith
        have hnum : (1 + δ) * (4 * ((1 + δ) * x)) + 4 * x ≤ 20 * x := by
          nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hδ2)]
        calc
          _ = ((1 + δ) * (4 * ((1 + δ) * x)) + 4 * x) / (1 + t ^ 2) := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  exact (div_le_div_of_nonneg_right htop hδ.le).trans_eq (by
    field_simp [ne_of_gt hδ, show (1 + t ^ 2 : ℝ) ≠ 0 by positivity])

end TwoPointCorrelations

end OAI
end U33_13

section U33_14
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def halaszScaledPolynomial (k N : ℕ) (m : ℤ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  halaszFinitePhase (univ : Finset (Fin N))
    (fun x j => m*((x.val+1)^(j.val+1):ℕ)) α

lemma halasz_scaled_polynomial_continuous (k N : ℕ) (m : ℤ) :
    Continuous (halaszScaledPolynomial k N m) := halasz_finite_phase_continuous _ _

theorem halasz_scaled_moment (s k N : ℕ) (m : ℤ) (hm : m≠0) :
    (∫ α, ‖halaszScaledPolynomial k N m α‖^(2*s) ∂halaszVinogradovHaar k) =
      (halaszVinogradovCount s k N:ℝ) := by
  let f (x : Fin N) : Fin k → ℤ := fun j => m*((x.val+1)^(j.val+1):ℕ)
  let A := Fintype.piFinset (fun _ : Fin s => (univ : Finset (Fin N)))
  have h := halasz_finite_phase_energy A (fun x => ∑ i, f (x i))
  have hp (α : Fin k → AddCircle (1:ℝ)) :
      halaszFinitePhase A (fun x => ∑ i, f (x i)) α =
        (halaszScaledPolynomial k N m α)^s :=
    halasz_finite_phase_power univ f s α
  simp_rw [hp,norm_pow,← pow_mul,Nat.mul_comm s 2] at h
  have he : halaszFiberEnergy A (fun x => ∑ i, f (x i)) =
      halaszVinogradovCount s k N := by
    change halaszFiberEnergy (univ : Finset (Fin s → Fin N)) _ = _
    rw [← halasz_nat_power_energy s k N]
    apply halasz_fiber_energy_congr
    intro x _ y _
    constructor
    · intro hxy
      funext j
      have hj := congrFun hxy j
      simp only [Finset.sum_apply,f,← mul_sum,← Nat.cast_sum] at hj
      have hc := mul_left_cancel₀ hm hj
      exact_mod_cast hc
    · intro hxy
      funext j
      simp only [Finset.sum_apply,f,← mul_sum,← Nat.cast_sum]
      exact congrArg (fun t : ℕ => m*(t:ℤ)) (congrFun hxy j)
  rwa [he] at h

theorem halasz_scaled_mixed_moment {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (k N : ℕ) (m : ℤ) (hm : m≠0) :
    (∫ α, ‖halaszVinogradovPolynomial k N α‖^(2*a) *
      ‖halaszScaledPolynomial k N m α‖^(2*b) ∂halaszVinogradovHaar k) ≤
        (halaszVinogradovCount (a+b) k N : ℝ) := by
  have hF : Continuous (halaszVinogradovPolynomial k N) :=
    halasz_finite_phase_continuous _ _
  have h := halasz_equal_moment_bound (a := 2*a) (b := 2*b)
    (Nat.mul_pos (by decide : 0<2) ha) (Nat.mul_pos (by decide : 0<2) hb) (halaszVinogradovPolynomial k N)
    (halaszScaledPolynomial k N m) hF (halasz_scaled_polynomial_continuous k N m)
    (by rw [← Nat.mul_add,halasz_vinogradov_real_moment,halasz_scaled_moment _ _ _ _ hm])
  rwa [← Nat.mul_add,halasz_vinogradov_real_moment] at h

end TwoPointCorrelations

end OAI
end U33_14

section U33_15
namespace OAI

namespace TwoPointCorrelations

open Finset Polynomial
open scoped Classical

def halaszShiftedLongShortFrequency {s k N Q : ℕ} (p a : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) : Fin k → ℕ :=
  fun j => (∑ i, ((x.1 i).val+1+a)^(j.val+1)) +
    p^(j.val+1)*halaszNatPowerFrequency k x.2 j

def halaszCommonResidueFrequency {s k N Q : ℕ} (p a : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) : Fin k → ℕ :=
  fun j => halaszNatPowerFrequency k x.1 j +
    ∑ i, (p*((x.2 i).val+1)-a)^(j.val+1)

lemma halasz_common_residue_translate {s k N Q p a : ℕ} (ha : a<p)
    (x y : (Fin k → Fin N) × (Fin s → Fin Q)) :
    halaszCommonResidueFrequency p a x = halaszCommonResidueFrequency p a y ↔
      halaszShiftedLongShortFrequency p a x = halaszShiftedLongShortFrequency p a y := by
  let v (z : (Fin k → Fin N) × (Fin s → Fin Q)) : (Fin k ⊕ Fin s) → ℕ :=
    Sum.elim (fun i => (z.1 i).val+1) (fun i => p*((z.2 i).val+1)-a)
  have hadd (z : (Fin k → Fin N) × (Fin s → Fin Q)) (i : Fin s) :
      p*((z.2 i).val+1)-a+a=p*((z.2 i).val+1) := by
    apply Nat.sub_add_cancel
    exact ha.le.trans (Nat.le_mul_of_pos_right p (by omega))
  have h := halasz_power_vector_translate_iff (k := k) (v x) (v y) a
  have hraw (z : (Fin k → Fin N) × (Fin s → Fin Q)) :
      (fun j : Fin k => ∑ i, v z i^(j.val+1)) = halaszCommonResidueFrequency p a z := by
    funext j
    simp only [v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      halaszCommonResidueFrequency,halaszNatPowerFrequency]
  have hshift (z : (Fin k → Fin N) × (Fin s → Fin Q)) :
      (fun j : Fin k => ∑ i, (v z i+a)^(j.val+1)) =
        halaszShiftedLongShortFrequency p a z := by
    funext j
    simp only [v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hadd,mul_pow,
      ← mul_sum,halaszShiftedLongShortFrequency,halaszNatPowerFrequency]
  rw [hraw,hraw,hshift,hshift] at h
  exact h

lemma halasz_shifted_long_short_congruence {s k N Q : ℕ} (p a r : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) (j : Fin k) :
    (∑ i, (((X+C (a : ZMod (p^(r+1))))^(j.val+1)).eval
      (halaszLongResidues p r x i))).val % p^(min (j.val+1) (r+1)) =
        halaszShiftedLongShortFrequency p a x j % p^(min (j.val+1) (r+1)) := by
  have hcast : (∑ i, (((X+C (a : ZMod (p^(r+1))))^(j.val+1)).eval
      (halaszLongResidues p r x i))) =
      ((∑ i, ((x.1 i).val+1+a)^(j.val+1) : ℕ) : ZMod (p^(r+1))) := by
    simp only [eval_pow,eval_add,eval_X,eval_C,halaszLongResidues,Nat.cast_sum,
      Nat.cast_pow,Nat.cast_add]
  rw [hcast,ZMod.val_natCast,Nat.mod_mod_of_dvd _
    (pow_dvd_pow p (Nat.min_le_right _ _))]
  have hd : p^(min (j.val+1) (r+1)) ∣
      p^(j.val+1)*halaszNatPowerFrequency k x.2 j :=
    dvd_mul_of_dvd_left (pow_dvd_pow p (Nat.min_le_left _ _)) _
  simp only [halaszShiftedLongShortFrequency,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd, add_zero,Nat.mod_mod]

theorem halasz_shifted_long_short_congruence_energy {s k N Q p r : ℕ} [Fact p.Prime]
    (hkp : k<p) (hrk : r+1≤k) (a : ℕ)
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q)))
    (hF : ∀ x∈F, Function.Injective
      (fun i => (((x.1 i).val+1:ℕ) : ZMod p))) :
    halaszFiberEnergy F (halaszShiftedLongShortFrequency p a) ≤
      (k^k*p^((r+1)*r/2)) * halaszFiberEnergy F
        (fun x => (halaszShiftedLongShortFrequency p a x,halaszLongResidues p r x)) := by
  apply halasz_mixed_congruence_energy_triangular hkp hrk
    (fun j => (X+C (a : ZMod (p^(r+1))))^(j.val+1))
  · intro j
    have hb : (X+C (a : ZMod (p^(r+1)))).natDegree≤1 :=
      (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
    simpa only [Nat.mul_one] using natDegree_pow_le_of_le (j.val+1) hb
  · intro j
    simp only [coeff_X_add_C_pow,Nat.choose_self,Nat.sub_self,pow_zero,
      Nat.cast_one,mul_one,isUnit_one]
  · intro x hx
    simpa only [halaszLongResidues,map_natCast] using hF x hx
  · exact fun x _ j => halasz_shifted_long_short_congruence p a r x j

lemma halasz_shifted_long_short_refined_energy {s k N Q p r : ℕ}
    (hp : 0<p) (a : ℕ) (hN : N<p^(r+1))
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q))) :
    halaszFiberEnergy F
      (fun x => (halaszShiftedLongShortFrequency p a x,halaszLongResidues p r x)) ≤
        N^k * halaszVinogradovCount s k Q := by
  have he : halaszFiberEnergy F
      (fun x => (halaszShiftedLongShortFrequency p a x,halaszLongResidues p r x)) =
      halaszFiberEnergy F (fun x => (x.1,halaszNatPowerFrequency k x.2)) := by
    apply halasz_fiber_energy_congr
    intro x _ y _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hf,hz⟩
      have hxy := halasz_long_residues_injective hN y x hz
      refine ⟨hxy,?_⟩
      funext j
      have hj := congrFun hf j
      simp only [halaszShiftedLongShortFrequency,hxy] at hj
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp _) (Nat.add_left_cancel hj)
    · rintro ⟨hz,hf⟩
      constructor
      · funext j
        simp only [halaszShiftedLongShortFrequency,hz,hf]
      · funext i
        simp only [halaszLongResidues,hz]
  rw [he]
  calc
    _ ≤ halaszFiberEnergy
        ((univ : Finset (Fin k → Fin N)) ×ˢ (univ : Finset (Fin s → Fin Q)))
        (fun x => (x.1,halaszNatPowerFrequency k x.2)) :=
      halasz_fiber_energy_mono (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) _
    _ = _ := by
      rw [halasz_fiber_energy_product,halasz_nat_power_energy]
      simp

theorem halasz_common_residue_energy {s k N Q p r a : ℕ} [Fact p.Prime]
    (hkp : k<p) (hrk : r+1≤k) (ha : a<p) (hN : N<p^(r+1))
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q)))
    (hF : ∀ x∈F, Function.Injective
      (fun i => (((x.1 i).val+1:ℕ) : ZMod p))) :
    halaszFiberEnergy F (halaszCommonResidueFrequency p a) ≤
      (k^k*p^((r+1)*r/2)) * (N^k*halaszVinogradovCount s k Q) := by
  have he : halaszFiberEnergy F (halaszCommonResidueFrequency p a) =
      halaszFiberEnergy F (halaszShiftedLongShortFrequency p a) := by
    exact halasz_fiber_energy_congr F _ _ (fun x _ y _ =>
      halasz_common_residue_translate ha y x)
  rw [he]
  exact (halasz_shifted_long_short_congruence_energy hkp hrk a F hF).trans
    (Nat.mul_le_mul_left _ (halasz_shifted_long_short_refined_energy
      (Fact.out : p.Prime).pos a hN F))

end TwoPointCorrelations

end OAI
end U33_15

section U33_16
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

def halaszTupleJoin (a b N : ℕ) :
    ((Fin a → Fin N) × (Fin b → Fin N)) ≃ (Fin (a+b) → Fin N) where
  toFun x := Fin.append x.1 x.2
  invFun y := (fun i => y (i.castAdd b),fun i => y (i.natAdd a))
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp
  right_inv y := Fin.append_castAdd_natAdd

lemma halasz_join_frequency {a b k N : ℕ} (x : (Fin a → Fin N) × (Fin b → Fin N)) :
    halaszNatPowerFrequency k (halaszTupleJoin a b N x) =
      halaszNatPowerFrequency k x.1+halaszNatPowerFrequency k x.2 := by
  funext j
  unfold halaszNatPowerFrequency halaszTupleJoin
  rw [Fin.sum_univ_add]
  simp only [Equiv.coe_fn_mk,Fin.append_left,Fin.append_right,Pi.add_apply]

theorem halasz_vinogradov_product_count (a b k N : ℕ) :
    halaszFiberEnergy ((univ : Finset (Fin a → Fin N))×ˢ(univ : Finset (Fin b → Fin N)))
      (fun x => halaszNatPowerFrequency k x.1+halaszNatPowerFrequency k x.2) =
      halaszVinogradovCount (a+b) k N := by
  let e := halaszTupleJoin a b N
  have he := halasz_fiber_energy_image
    (univ : Finset ((Fin a → Fin N) × (Fin b → Fin N))) e e.injective.injOn
    (halaszNatPowerFrequency k)
  have he' : halaszFiberEnergy (univ : Finset (Fin (a+b) → Fin N))
      (halaszNatPowerFrequency k) =
      halaszFiberEnergy (univ : Finset ((Fin a → Fin N) × (Fin b → Fin N)))
        (fun x => halaszNatPowerFrequency k (e x)) := by
    convert he using 1
    congr 1
    ext y
    simp only [mem_image,mem_univ,true_and,true_iff]
    exact e.surjective y
  rw [halasz_nat_power_energy] at he'
  rw [he']
  simp only [univ_product_univ]
  apply halasz_fiber_energy_congr
  intro x _ y _
  rw [halasz_join_frequency,halasz_join_frequency]

theorem halasz_vinogradov_diagonal_extension (s k N : ℕ) :
    N^k*halaszVinogradovCount s k N ≤ halaszVinogradovCount (k+s) k N := by
  have h := halasz_energy_diagonal_lower
    (univ : Finset (Fin k → Fin N)) (univ : Finset (Fin s → Fin N))
    (halaszNatPowerFrequency k) (halaszNatPowerFrequency k)
  rw [halasz_nat_power_energy,halasz_vinogradov_product_count] at h
  simpa using h

end TwoPointCorrelations

end OAI
end U33_16

section U33_17
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem mrt_factored_coefficient_mass (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {L U : ℕ}
    (hL : 0 < L) (hLU : L ≤ U) {A : ℝ}
    (hb : ∀ n ∈ Ioc L U, ‖b n‖ ≤ A *
      (((mrtFactoredUpTo P U).filter (fun d => d ∣ n)).card : ℝ)) :
    (∑ n ∈ Ioc L U, ‖b n / (n : ℂ)‖ ^ 2) ≤
      (2 / (L : ℝ)) * A ^ 2 * (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 := by
  let S := mrtFactoredUpTo P U
  let g : ℕ → ℝ := fun n => ((S.filter (fun d => d ∣ n)).card : ℝ) ^ 2
  let E := ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹
  have hE : 0 ≤ E := by
    apply prod_nonneg
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    exact inv_nonneg.mpr (by linarith)
  have hpref (n : ℕ) (_hn : n ≤ U) : (∑ i ∈ Icc 1 n, g i) ≤ E ^ 3 * n := by
    have hc := mrt_divisor_count_second_moment S
      (fun _ hd => mrtFactoredUpTo_pos P U hd)
      (fun _ hd _ he hed => mrtFactoredUpTo_divisor_closed P U hd he hed) n
    calc
      _ ≤ (n : ℝ) * (∑ d ∈ S, 1 / (d : ℝ)) ^ 3 := hc
      _ ≤ (n : ℝ) * E ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
          (mrt_factored_reciprocal_sum P hP U) 3
      _ = _ := mul_comm _ _
  have ht := mrt_weighted_square_tail g (fun _ => sq_nonneg _) hL hLU
    (pow_nonneg hE 3) hpref
  calc
    _ ≤ ∑ n ∈ Ioc L U, A ^ 2 * (g n / (n : ℝ) ^ 2) := by
      apply sum_le_sum
      intro n hn
      rw [norm_div, Complex.norm_natCast, div_pow]
      apply (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2) (sq_nonneg _)).trans_eq
      dsimp [g]
      ring
    _ = A ^ 2 * ∑ n ∈ Ioc L U, g n / (n : ℝ) ^ 2 := (mul_sum _ _ _).symm
    _ ≤ A ^ 2 * (2 * E ^ 3 / L) :=
      mul_le_mul_of_nonneg_left ht (sq_nonneg A)
    _ = _ := by ring

theorem mrt_mixed_coefficient_mean_square (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a b : ℕ → ℂ)
    (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ m ∈ M, ‖b m‖ ≤ 1)
    (r : ℕ) {L U : ℕ} (hL : 0 < L) (hLU : L ≤ U)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtExponentialPolynomial (Ioc L U)
      (fun n => mrtMixedPrimeCoefficient P M a b r n / (n : ℂ))
      (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      16 * Real.exp 1 * ((T + U) / (L : ℝ)) * (r.factorial : ℝ) ^ 2 *
        (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 := by
  have hs : Ioc L U ⊆ Ioc 0 U := by
    intro n hn
    exact mem_Ioc.mpr ⟨lt_of_lt_of_le hL (mem_Ioc.mp hn).1.le, (mem_Ioc.mp hn).2⟩
  apply (mrt_dirichlet_mean_square_subset (Ioc L U) (N := U) hs
    (fun n => mrtMixedPrimeCoefficient P M a b r n / (n : ℂ)) hT).trans
  have hmass := mrt_factored_coefficient_mass P hP
    (mrtMixedPrimeCoefficient P M a b r) hL hLU
    (fun n hn => mrt_mixed_prime_coefficient_bound P M hP a b ha hb r
      (lt_of_lt_of_le hL (mem_Ioc.mp hn).1.le) (mem_Ioc.mp hn).2)
  calc
    _ ≤ (8 * Real.exp 1 * (T + U)) *
        ((2 / (L : ℝ)) * (r.factorial : ℝ) ^ 2 *
          (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U33_17

section U33_18
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtTypicalCoefficient {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  if mrtTypical J P n then F n else 0

lemma mrtTypicalCoefficient_oneBounded {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F) :
    OneBounded (mrtTypicalCoefficient J P F) := by
  intro n hn
  unfold mrtTypicalCoefficient
  split_ifs
  · exact hF n hn
  · simp

lemma mrtTypicalCoefficient_supported {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) {j : ι} (hj : j ∈ J) (F : ℕ → ℂ) :
    mrtSupportedCoefficient (P j) (mrtTypicalCoefficient J P F) =
      mrtTypicalCoefficient J P F := by
  funext n
  exact mrtTypical_ramare_supported J P hj F n

lemma mrtTypicalCoefficient_prime_mul {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    {p : ℕ} (hp : p ∈ P j) {m : ℕ} (hm : 0 < m) :
    mrtTypicalCoefficient J P F (p * m) =
      F p * mrtTypicalCoefficient (J.erase j) P F m := by
  unfold mrtTypicalCoefficient
  rw [mrtTypical_prime_mul J P hP hdis hj hp]
  split_ifs
  · exact hF p m (hP j hj p hp).pos hm
  · simp

theorem mrt_typical_coarse_bins {ι κ : Type*} [DecidableEq κ]
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P j, bin p ∈ K)
    (lower : κ → ℝ) (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P j, lower (bin p) ≤ p ∧ (p : ℝ) ≤ δ * lower (bin p))
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b) (t : ℝ) :
    mrtCoarsePolynomial (P j) (fun p => lower (bin p)) N
      (mrtTypicalCoefficient J P F) t =
      ∑ k ∈ K,
        mrtExponentialPolynomial ((P j).filter (fun p => bin p = k))
          (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t *
        mrtCofactorPolynomial (P j) (mrtTypicalCoefficient (J.erase j) P F)
          N (lower k) t := by
  apply mrt_coarse_polynomial_bins_of_product K (P j) (hP j hj) bin hbin lower N
    hδ hδ2 hL
  intro p hp m hm
  exact mrtTypicalCoefficient_prime_mul J P hP hdis hj F hF hp hm

theorem mrt_typical_coarse_mean_square {ι κ : Type*} [DecidableEq κ]
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P j, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P j, lower (bin p) ≤ p ∧ (p : ℝ) ≤ δ * lower (bin p))
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFb : OneBounded F) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t -
      ∑ k ∈ K,
        mrtExponentialPolynomial ((P j).filter (fun p => bin p = k))
          (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t *
        mrtCofactorPolynomial (P j) (mrtTypicalCoefficient (J.erase j) P F)
          N (lower k) t‖ ^ 2) ≤
      192 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) := by
  have hb := mrt_coarse_error_mean_square (P j) (hP j hj) (fun p => lower (bin p))
    hN hδ hδ2 hL (mrtTypicalCoefficient J P F)
    (mrtTypicalCoefficient_oneBounded J P F hFb) hT
  rw [mrtTypicalCoefficient_supported J P hj F] at hb
  simpa only [mrt_typical_coarse_bins J P hP hdis hj K bin hbin lower N
    hδ hδ2 hL F hF] using hb

end TwoPointCorrelations

end OAI
end U33_18

section U33_19
namespace OAI

namespace TwoPointCorrelations

open Finset Problem337
open scoped Classical

lemma sieve_goldbach_denominator_two_scale :
    ∃ c : ℝ, 0 < c ∧ ∀ N z : ℕ, 2 ∣ N → N ≠ 0 → 2 ≤ z →
      ∀ y : ℝ, 2 ≤ y →
      4 * (Real.log y + halaszMertensConstant) ≤ Real.log z →
      c * Real.log y ^ 2 / sieveSingularFactor N ≤
        GoldbachSelberg.denominator N (primorial z) z := by
  obtain ⟨c, hc, hEuler⟩ := sieve_euler_product_log_lower
  refine ⟨c ^ 2 / 2, by positivity, ?_⟩
  intro N z hN hN0 hz y hy hscale
  have hylog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have he := pow_le_pow_left₀ (mul_nonneg hc.le hylog) (hEuler y hy) 2
  have hprod := sieve_goldbach_product_lower hN hN0 (sievePrimesUpTo y) (sievePrimesUpTo_prime y)
  have hden := sieve_goldbach_denominator_small_primes N z hN hz (by linarith) hscale
  have hS := sieve_singular_factor_pos N
  have hdiv := div_le_div_of_nonneg_right he hS.le
  calc
    _ = (c * Real.log y) ^ 2 / sieveSingularFactor N / 2 := by ring
    _ ≤ (∏ p ∈ sievePrimesUpTo y, sieveEulerFactor p) ^ 2 / sieveSingularFactor N / 2 := by
      linarith
    _ ≤ (∏ p ∈ sievePrimesUpTo y, (1 + sieveGoldbachWeight N p)) / 2 := by linarith
    _ ≤ _ := hden

theorem sieve_goldbach_denominator_log_square :
    ∃ c : ℝ, 0 < c ∧ ∀ N z : ℕ, 2 ∣ N → N ≠ 0 → 2 ≤ z →
      8 * (halaszMertensConstant + Real.log 2) ≤ Real.log z →
      c * Real.log z ^ 2 / sieveSingularFactor N ≤
        GoldbachSelberg.denominator N (primorial z) z := by
  obtain ⟨c, hc, hden⟩ := sieve_goldbach_denominator_two_scale
  refine ⟨c / 64, by positivity, ?_⟩
  intro N z hN hN0 hz hscale
  let y := Real.exp (Real.log z / 8)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hy : 2 ≤ y := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)]]
    apply Real.exp_le_exp.mpr
    linarith [halaszMertensConstant_nonneg]
  have hylog : Real.log y = Real.log z / 8 := Real.log_exp _
  have ht : 4 * (Real.log y + halaszMertensConstant) ≤ Real.log z := by
    rw [hylog]
    linarith
  have he := hden N z hN hN0 hz y hy ht
  rw [hylog] at he
  convert he using 1
  ring

end TwoPointCorrelations

end OAI
end U33_19

section U33_20
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszBandIndex (y : ℝ) : ℕ := Nat.log 2 ⌊y / Real.log 2⌋₊

noncomputable def halaszBandScale (j : ℕ) : ℝ := Real.log 2 * 2 ^ j

lemma halasz_band_scale_bounds {y : ℝ} (hy : Real.log 2 ≤ y) :
    halaszBandScale (halaszBandIndex y) ≤ y ∧
      y < 2 * halaszBandScale (halaszBandIndex y) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy0 : 0 ≤ y / Real.log 2 := div_nonneg (htwo.le.trans hy) htwo.le
  have hfloor : 1 ≤ ⌊y / Real.log 2⌋₊ :=
    (Nat.le_floor_iff hy0).mpr ((le_div_iff₀ htwo).mpr (by simpa using hy))
  have hlow := Nat.pow_log_le_self 2 (by omega : ⌊y / Real.log 2⌋₊ ≠ 0)
  have hhigh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊y / Real.log 2⌋₊
  have hlowR : (2 : ℝ) ^ halaszBandIndex y ≤ (⌊y / Real.log 2⌋₊ : ℝ) := by
    exact_mod_cast hlow
  have hhighR : (⌊y / Real.log 2⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (halaszBandIndex y + 1) := by
    exact_mod_cast hhigh
  constructor
  · have h := hlowR.trans (Nat.floor_le hy0)
    have hh := (le_div_iff₀ htwo).mp h
    simpa only [halaszBandScale, mul_comm] using hh
  · have h := (Nat.lt_floor_add_one (y / Real.log 2)).trans_le hhighR
    have hh := (div_lt_iff₀ htwo).mp h
    simpa only [halaszBandScale, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hh

lemma halasz_band_index_mono {y Y : ℝ} (hyY : y ≤ Y) :
    halaszBandIndex y ≤ halaszBandIndex Y := by
  apply Nat.log_mono_right
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right hyY (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

noncomputable def halaszPrimeBandPart (P : Finset ℕ) (X : ℝ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p : ℕ => halaszBandIndex (Real.log (X / p)) = j)

lemma halasz_prime_band_part_bounds (P : Finset ℕ) {X : ℝ} {j p : ℕ}
    (hP : ∀ p ∈ P, Real.log 2 ≤ Real.log (X / p))
    (hp : p ∈ halaszPrimeBandPart P X j) :
    halaszBandScale j ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * halaszBandScale j := by
  obtain ⟨hpP, hpj⟩ := mem_filter.mp hp
  simpa only [hpj] using halasz_band_scale_bounds (hP p hpP)

theorem halasz_prime_band_partition (P : Finset ℕ) {X Y : ℝ}
    (hP : ∀ p ∈ P, Real.log (X / p) ≤ Y) (a : ℕ → ℂ) :
    (∑ p ∈ P, a p) =
      ∑ j ∈ range (halaszBandIndex Y + 1), ∑ p ∈ halaszPrimeBandPart P X j, a p := by
  symm
  apply sum_fiberwise_of_maps_to
  intro p hp
  exact mem_range.mpr (Nat.lt_succ_of_le (halasz_band_index_mono (hP p hp)))

lemma halasz_band_scale_ge_log_two (j : ℕ) : Real.log 2 ≤ halaszBandScale j := by
  have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  simpa only [mul_one, halaszBandScale] using
    mul_le_mul_of_nonneg_left hp (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

end TwoPointCorrelations

end OAI
end U33_20

section U33_21
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

noncomputable def halaszDenominatorWeight (X x : ℝ) : ℝ :=
  (Real.log X - Real.log x)⁻¹

lemma halasz_log_gap_pos {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    0 < Real.log X - Real.log x := sub_pos.mpr (Real.log_lt_log hx hxX)

lemma halasz_denominator_hasDerivAt {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    HasDerivAt (halaszDenominatorWeight X)
      (x⁻¹ / (Real.log X - Real.log x) ^ 2) x := by
  have hg := (hasDerivAt_const x (Real.log X)).sub (Real.hasDerivAt_log hx.ne')
  have hd := hg.inv (ne_of_gt (halasz_log_gap_pos hx hxX))
  convert hd using 1
  · rfl
  · simp only [Pi.sub_apply, zero_sub, neg_neg]

lemma halasz_denominator_primitive {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    HasDerivAt (fun y => -Real.log (Real.log X - Real.log y))
      (halaszDenominatorWeight X x / x) x := by
  have hg := (hasDerivAt_const x (Real.log X)).sub (Real.hasDerivAt_log hx.ne')
  have hd := ((Real.hasDerivAt_log (ne_of_gt (halasz_log_gap_pos hx hxX))).comp x hg).neg
  convert hd using 1
  · rfl
  · simp only [zero_sub, halaszDenominatorWeight]
    ring

lemma halasz_denominator_deriv_continuous {X a b : ℝ} (ha : 0 < a)
    (hbX : b < X) : ContinuousOn (deriv (halaszDenominatorWeight X)) (Set.Icc a b) := by
  have hxn (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hgap (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log X - Real.log x ≠ 0 :=
    (halasz_log_gap_pos (ha.trans_le hx.1) (hx.2.trans_lt hbX)).ne'
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  apply ContinuousOn.congr (f := fun x => x⁻¹ / (Real.log X - Real.log x) ^ 2)
  · exact (continuousOn_id.inv₀ hxn).div
      ((continuousOn_const.sub hlog).pow 2) (fun x hx => pow_ne_zero 2 (hgap x hx))
  · intro x hx
    exact (halasz_denominator_hasDerivAt (ha.trans_le hx.1) (hx.2.trans_lt hbX)).deriv

lemma halasz_denominator_integral {X a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbX : b < X) :
    (∫ t in a..b, halaszDenominatorWeight X t / t) =
      Real.log (Real.log X - Real.log a) - Real.log (Real.log X - Real.log b) := by
  have hf : ContinuousOn (fun t => halaszDenominatorWeight X t / t) (Set.Icc a b) := by
    have hxn (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
    have hgap (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log X - Real.log x ≠ 0 :=
      (halasz_log_gap_pos (ha.trans_le hx.1) (hx.2.trans_lt hbX)).ne'
    have hlog : ContinuousOn Real.log (Set.Icc a b) :=
      fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
    exact ((continuousOn_const.sub hlog).inv₀ hgap).div continuousOn_id hxn
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => halasz_denominator_primitive
      (ha.trans_le (show x ∈ Set.Icc a b from by simpa [Set.uIcc_of_le hab] using hx).1)
      ((show x ∈ Set.Icc a b from by simpa [Set.uIcc_of_le hab] using hx).2.trans_lt hbX))
    (hf.intervalIntegrable_of_Icc hab)
  linarith

end TwoPointCorrelations

end OAI
end U33_21

section U33_22
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszDoubleConvolution (f : ℕ → ℂ) (N : ℕ) (L : ℝ) : ℂ :=
  ∑ p ∈ mrtPrimeBand L ((N : ℝ) / 2),
    (Real.log (p : ℝ) : ℂ) * f p *
      (halaszPrimeConvolution f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))

lemma halasz_divisor_cutoff {N p : ℕ} (hp : 0 < p) (hpN : 2 * p ≤ N) :
    1 ≤ N / p ∧ ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p ∧
      (N : ℝ) / p ≤ 2 * ((N / p : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hM : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  refine ⟨hM, ?_, ?_⟩
  · apply (le_div_iff₀ hp0).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  · have hmod : ((N % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt N hp
    have hid : ((N % p : ℕ) : ℝ) + (p : ℝ) * ((N / p : ℕ) : ℝ) = N := by
      exact_mod_cast Nat.mod_add_div N p
    have hM1 : (1 : ℝ) ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hM
    apply (div_le_iff₀ hp0).mpr
    nlinarith

theorem halasz_double_convolution_error (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ‖halaszPrimeBandConvolution f N L ((N : ℝ) / 2) -
        halaszDoubleConvolution f N L‖ ≤
      halaszInnerErrorConstant * (N : ℝ) *
        ∑ p ∈ mrtPrimeBand L ((N : ℝ) / 2),
          Real.log (p : ℝ) / ((p : ℝ) * Real.log ((N : ℝ) / p)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := by linarith
  unfold halaszPrimeBandConvolution halaszDoubleConvolution halaszPrimeTerm
  rw [← sum_sub_distrib, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  have hprime := mrtPrimeBand_prime hp
  have hb := mrtPrimeBand_bounds hL0 (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2) hp
  have hpN : 2 * p ≤ N := by exact_mod_cast (show 2 * (p : ℝ) ≤ N by linarith)
  obtain ⟨hM, hMx, hxM⟩ := halasz_divisor_cutoff hprime.pos hpN
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hx : 1 < (N : ℝ) / p := by
    have hh : (2 : ℝ) ≤ (N : ℝ) / p := (le_div_iff₀ hp0).mpr (by linarith)
    linarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog]
  calc
    _ ≤ Real.log (p : ℝ) * 1 *
        (halaszInnerErrorConstant * ((N : ℝ) / p) / Real.log ((N : ℝ) / p)) := by
      gcongr
      · exact hf p hprime.pos
      · exact halasz_real_inner_approximation f hf hmul (N / p) hM hx hMx hxM
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U33_22

section U33_23
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszRawPrimeTerm (B : ℕ → ℂ) (N p : ℕ) : ℂ :=
  (Real.log (p:ℝ):ℂ) * ∑ m ∈ Icc 1 (N/p), B (p*m)

noncomputable def halaszMixedPrimeConvolution (G B : ℕ → ℂ) (N : ℕ) (L U : ℝ) : ℂ :=
  ∑ p ∈ mrtPrimeBand L U,
    (Real.log (p:ℝ):ℂ)*G p*(∑ m ∈ Icc 1 (N/p), B m)

lemma halasz_raw_logarithmic_sum (B : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) =
      ∑ d ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt d:ℂ)*
        ∑ m ∈ Icc 1 (N/d), B (d*m) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.vonMangoldt p.1:ℂ)*B (p.1*p.2) := by
      apply sum_congr rfl
      intro n _
      rw [Nat.sum_divisorsAntidiagonal (fun a b =>
        (ArithmeticFunction.vonMangoldt a:ℂ)*B (a*b))]
      have he : (∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d:ℂ)*B n) =
          B n*(Real.log (n:ℝ):ℂ) := by
        rw [← sum_mul, ← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum]
        ring
      rw [← he]
      apply sum_congr rfl
      intro d hd
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ = ∑ p ∈ halaszHyperbola N,
        (ArithmeticFunction.vonMangoldt p.1:ℂ)*B (p.1*p.2) :=
      halasz_sum_divisorsAntidiagonal
        (fun a b => (ArithmeticFunction.vonMangoldt a:ℂ)*B (a*b)) N
    _ = _ := by
      rw [halasz_hyperbola_rows
        (fun a b => (ArithmeticFunction.vonMangoldt a:ℂ)*B (a*b)) N]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]

lemma halasz_raw_row_bound (B : ℕ → ℂ) (hB : OneBounded B)
    (N d : ℕ) (hd : 0 < d) :
    ‖∑ m ∈ Icc 1 (N/d), B (d*m)‖ ≤ (N:ℝ)/d := by
  have hdiv : ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d := by
    apply (le_div_iff₀ (show (0:ℝ)<d by exact_mod_cast hd)).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  calc
    _ ≤ ∑ _m ∈ Icc 1 (N/d), (1:ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum (fun m hm =>
        hB (d*m) (Nat.mul_pos hd (mem_Icc.mp hm).1)))
    _ = ((N/d:ℕ):ℝ) := by simp
    _ ≤ _ := hdiv

lemma halasz_raw_prime_term_bound (B : ℕ → ℂ) (hB : OneBounded B)
    (N p : ℕ) (hp : p.Prime) :
    ‖halaszRawPrimeTerm B N p‖ ≤ (N:ℝ)*(Real.log (p:ℝ)/p) := by
  have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [halaszRawPrimeTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hl]
  calc
    _ ≤ Real.log (p:ℝ)*((N:ℝ)/p) :=
      mul_le_mul_of_nonneg_left (halasz_raw_row_bound B hB N p hp.pos) hl
    _ = _ := by ring

lemma halasz_raw_prime_power_error (B : ℕ → ℂ) (hB : OneBounded B) (N : ℕ) :
    ‖(∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) -
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, halaszRawPrimeTerm B N p‖ ≤
        (N:ℝ)*halaszPrimePowerConstant := by
  rw [halasz_raw_logarithmic_sum, sum_filter, ← sum_sub_distrib]
  have he (d:ℕ) : (ArithmeticFunction.vonMangoldt d:ℂ)*
      (∑ m ∈ Icc 1 (N/d), B (d*m)) -
      (if d.Prime then halaszRawPrimeTerm B N d else 0) =
      (halaszPrimePowerWeight d:ℂ)*(∑ m ∈ Icc 1 (N/d), B (d*m)) := by
    by_cases hd : d.Prime
    · simp [hd,halaszRawPrimeTerm,halaszPrimePowerWeight,
        ArithmeticFunction.vonMangoldt_apply_prime hd]
    · simp [hd,halaszPrimePowerWeight]
  simp_rw [he]
  calc
    _ ≤ ∑ d ∈ Icc 1 N, (N:ℝ)*(halaszPrimePowerWeight d/d) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro d hd
      have hw := halaszPrimePowerWeight_nonneg d
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      calc
        _ ≤ halaszPrimePowerWeight d*((N:ℝ)/d) :=
          mul_le_mul_of_nonneg_left
            (halasz_raw_row_bound B hB N d (mem_Icc.mp hd).1) hw
        _ = _ := by ring
    _ = (N:ℝ)*∑ d ∈ Icc 1 N, halaszPrimePowerWeight d/d := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (halaszPrimePowerWeight_summable.sum_le_tsum _
        (fun d _ => div_nonneg (halaszPrimePowerWeight_nonneg d) (Nat.cast_nonneg d)))
      (Nat.cast_nonneg N)

lemma halasz_raw_prime_band_error (B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ N) :
    ‖(∑ p ∈ (Icc 1 N).filter Nat.Prime, halaszRawPrimeTerm B N p) -
      ∑ p ∈ mrtPrimeBand L N, halaszRawPrimeTerm B N p‖ ≤
        (N:ℝ)*(Real.log L+halaszMertensConstant) := by
  have hnat : (Icc 1 N).filter Nat.Prime = sievePrimesUpTo (N:ℝ) := by
    ext p
    simp only [mem_filter,mem_Icc,sievePrimesUpTo,Nat.floor_natCast,mem_Iic]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  rw [hnat, mrtPrimeBand, sum_sdiff_eq_sub (mrt_sievePrimesUpTo_mono hLN),
    sub_sub_cancel]
  calc
    _ ≤ (N:ℝ)*∑ p ∈ sievePrimesUpTo L, Real.log (p:ℝ)/p := by
      rw [mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun p hp =>
        halasz_raw_prime_term_bound B hB N p (sievePrimesUpTo_prime L p hp)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (halasz_prime_prefix_mass_le hL) (Nat.cast_nonneg N)

theorem halasz_mixed_logarithmic_approximation (G B : ℕ → ℂ) (hB : OneBounded B)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ N)
    (hmul : ∀ p : ℕ, p.Prime → L < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    ‖(∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) -
      halaszMixedPrimeConvolution G B N L N‖ ≤
        (N:ℝ)*(halaszPrimePowerConstant+Real.log L+halaszMertensConstant) := by
  have hmixed : (∑ p ∈ mrtPrimeBand L N, halaszRawPrimeTerm B N p) =
      halaszMixedPrimeConvolution G B N L N := by
    unfold halaszMixedPrimeConvolution halaszRawPrimeTerm
    apply sum_congr rfl
    intro p hp
    have hpl := (mrtPrimeBand_bounds (by linarith) (Nat.cast_nonneg N) hp).1
    rw [mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    exact hmul p (mrtPrimeBand_prime hp) hpl m (mem_Icc.mp hm).1
  have hp := halasz_raw_prime_power_error B hB N
  have hl := halasz_raw_prime_band_error B hB N hL hLN
  rw [hmixed] at hl
  have hh := norm_add_le
    ((∑ n ∈ Icc 1 N, B n*(Real.log (n:ℝ):ℂ)) -
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, halaszRawPrimeTerm B N p)
    ((∑ p ∈ (Icc 1 N).filter Nat.Prime, halaszRawPrimeTerm B N p) -
      halaszMixedPrimeConvolution G B N L N)
  rw [sub_add_sub_cancel] at hh
  nlinarith

end TwoPointCorrelations

end OAI
end U33_23

section U33_24
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def mrtBandLower (P Q : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ (4 * j) * (Real.log Q) ^ (j - 1) * Real.log P)

noncomputable def mrtBandUpper (Q : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q) ^ j)

lemma mrtBandLower_one (P Q : ℝ) (hP : 0 < P) : mrtBandLower P Q 1 = P := by
  simp [mrtBandLower, Real.exp_log hP]

lemma mrtBandUpper_one (Q : ℝ) (hQ : 0 < Q) : mrtBandUpper Q 1 = Q := by
  simp [mrtBandUpper, Real.exp_log hQ]

lemma mrt_band_log_ratio (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j) (hQ : 1 < Q) :
    Real.log (mrtBandLower P Q j) / Real.log (mrtBandUpper Q j) =
      (Real.log P / Real.log Q) / (j : ℝ) ^ 2 := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hq0 : Real.log Q ≠ 0 := (Real.log_pos hQ).ne'
  have hpow : (Real.log Q) ^ j = (Real.log Q) ^ (j - 1) * Real.log Q := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [mrtBandLower, mrtBandUpper, Real.log_exp]
  rw [pow_add, hpow]
  field_simp [hj0, hq0]

lemma mrt_band_endpoints (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogQ : 1 ≤ Real.log Q) :
    2 ≤ mrtBandLower P Q j ∧ mrtBandLower P Q j ≤ mrtBandUpper Q j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp0 : 0 < P := by linarith
  have hq0 : 0 < Q := hp0.trans_le hPQ
  have hlp : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hlpq : Real.log P ≤ Real.log Q := Real.log_le_log hp0 hPQ
  have hc : 1 ≤ (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj1) (one_le_pow₀ hlogQ)
  constructor
  · calc
      2 ≤ P := hP
      _ = Real.exp (Real.log P) := (Real.exp_log hp0).symm
      _ ≤ mrtBandLower P Q j := by
        apply Real.exp_le_exp.mpr
        nlinarith
  · apply Real.exp_le_exp.mpr
    have hpow : (Real.log Q) ^ j = (Real.log Q) ^ (j - 1) * Real.log Q := by
      rw [← pow_succ]
      congr 1
      omega
    calc
      (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) * Real.log P ≤
          (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) * Real.log Q :=
        mul_le_mul_of_nonneg_left hlpq (by positivity)
      _ = (j : ℝ) ^ (4 * j) * Real.log Q ^ j := by rw [hpow]; ring
      _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hj1 (by omega)) (by positivity)

lemma mrt_band_index_le_log_upper (Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hlogQ : 1 ≤ Real.log Q) : (j : ℝ) ≤ Real.log (mrtBandUpper Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  simp only [mrtBandUpper, Real.log_exp]
  calc
    (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
      simpa using pow_le_pow_right₀ hj1 (show 1 ≤ 4 * j + 2 by omega)
    _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j := by
      have hh := one_le_pow₀ (n := j) hlogQ
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ j) (4 * j + 2)]

lemma mrt_band_ratio_sum (P Q : ℝ) (J : ℕ) (hP : 1 ≤ P) (hQ : 1 < Q) :
    (∑ j ∈ Icc 1 J, Real.log (mrtBandLower P Q j) /
      Real.log (mrtBandUpper Q j)) ≤ 2 * Real.log P / Real.log Q := by
  have hr : 0 ≤ Real.log P / Real.log Q := div_nonneg
    (Real.log_nonneg hP) (Real.log_pos hQ).le
  have hs : (∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹) ≤ 2 := by
    have he : Icc 1 J = Ioo 0 (J + 1) := by ext j; simp; omega
    rw [he]
    simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1))
  calc
    _ = (Real.log P / Real.log Q) * ∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mrt_band_log_ratio P Q j (mem_Icc.mp hj).1 hQ]
      ring
    _ ≤ (Real.log P / Real.log Q) * 2 := mul_le_mul_of_nonneg_left hs hr
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U33_24

section U33_25
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped ComplexConjugate Classical

lemma mrt_liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  simp [liouville,ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]

lemma mrt_characterTwist_pow {q : ℕ} (χ : DirichletCharacter ℂ q)
    {k : ℕ} (hk : k≠0) (t : ℝ) (n : ℕ) :
    characterTwist (χ^k) ((k:ℝ)*t) n = (characterTwist χ t n)^k := by
  simp only [characterTwist,MulChar.pow_apply' χ hk,mul_pow]
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma mrt_prime_sum_real (S : Finset ℕ) (g : ℕ → ℂ) :
    (∑ p ∈ S, (1+(g p).re)/(p:ℝ)) =
      (∑ p ∈ S, 1/(p:ℝ))+(∑ p ∈ S, g p/((p:ℝ):ℂ)).re := by
  simp only [Complex.re_sum,Complex.div_ofReal_re,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

lemma mrt_liouville_distance_sum (g : ℕ → ℂ) (N : ℕ) :
    squaredDistance liouville g N =
      ∑ p ∈ primesUpTo N, (1+(g p).re)/(p:ℝ) := by
  unfold squaredDistance
  apply sum_congr rfl
  intro p hp
  rw [mrt_liouville_prime (mem_filter.mp hp).2]
  simp

lemma mrt_liouville_distance_prime_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N : ℕ) :
    squaredDistance liouville (characterTwist χ t) N =
      (∑ p ∈ primesUpTo N, 1/(p:ℝ))+
        (∑ p ∈ primesUpTo N, characterTwist χ t p/((p:ℝ):ℂ)).re := by
  rw [mrt_liouville_distance_sum,mrt_prime_sum_real]

lemma mrt_liouville_distance_band_lower {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N : ℕ) (P : ℝ) :
    (∑ p ∈ mrtPrimeBand P N, 1/(p:ℝ))+
      (∑ p ∈ mrtPrimeBand P N, characterTwist χ t p/((p:ℝ):ℂ)).re ≤
        squaredDistance liouville (characterTwist χ t) N := by
  rw [mrt_liouville_distance_sum,← mrt_prime_sum_real]
  apply sum_le_sum_of_subset_of_nonneg
  · rw [mrtPrimeBand,mrt_sievePrimesUpTo_nat]
    exact sdiff_subset
  · intro p _ _
    apply div_nonneg _ (Nat.cast_nonneg p)
    have hr := (abs_le.mp ((Complex.abs_re_le_norm (characterTwist χ t p)).trans
      (characterTwist_norm_le_one χ t p))).1
    linarith

noncomputable def mrtLiouvillePrimeTail (X : ℕ) : Finset ℕ :=
  mrtPrimePowerTail (3/4) X

theorem mrt_liouville_prime_tail_mass :
    ∃ C : ℝ, 0≤C ∧ ∀ X : ℕ, 1≤Real.log (X:ℝ) →
      (1/4:ℝ)*Real.log (Real.log (X:ℝ))-C ≤
        ∑ p ∈ mrtLiouvillePrimeTail X, 1/(p:ℝ) := by
  obtain ⟨C,hC,hm⟩ := mrt_prime_power_tail_mass
  refine ⟨C,hC,?_⟩
  intro X hL
  simpa only [mrtLiouvillePrimeTail,show (1-(3/4:ℝ))=1/4 by norm_num] using
    hm (3/4) (by norm_num) (by norm_num) X hL

theorem mrt_liouville_distance_from_prime_tail (K : ℝ)
    (htail : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0<q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤X →
        -K ≤ (∑ p ∈ mrtLiouvillePrimeTail X,
          characterTwist χ t p/((p:ℝ):ℂ)).re) :
    ∃ K' : ℝ, 0≤K' ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0<q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤X →
        (1/10:ℝ)*Real.log (Real.log (X:ℝ))-K' ≤
          squaredDistance liouville (characterTwist χ t) X := by
  obtain ⟨C,hC,hm⟩ := mrt_liouville_prime_tail_mass
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C+|K|,by positivity,?_⟩
  filter_upwards [htail,hlog.eventually (eventually_ge_atTop (1:ℝ))]
    with X ht hL
  intro q hq hqX χ t htx
  have hb := mrt_liouville_distance_band_lower χ t X
    (Real.exp ((Real.log (X:ℝ))^(3/4:ℝ)))
  change (∑ p ∈ mrtLiouvillePrimeTail X, 1/(p:ℝ))+
    (∑ p ∈ mrtLiouvillePrimeTail X, characterTwist χ t p/((p:ℝ):ℂ)).re ≤ _ at hb
  have hp := ht q hq hqX χ t htx
  have hh := hm X hL
  have hLL : 0≤Real.log (Real.log (X:ℝ)) := Real.log_nonneg hL
  linarith [le_abs_self K]

end TwoPointCorrelations

end OAI
end U33_25

section U33_26
namespace OAI

namespace TwoPointCorrelations

open Complex Finset
open scoped Classical

theorem mrt_typical_smooth_euler_bound {ι : Type*} (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, P j ⊆ primesUpTo N) (hdis : Set.PairwiseDisjoint (J : Set ι) P) :
    ‖∑' n : Nat.smoothNumbers (N + 1),
      if mrtTypical J P n then LSeries.term F (1 + (t : ℂ) * Complex.I) n else 0‖ ≤
      Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance F (mrtArchimedeanTwist t) N / 2 +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) := by
  let z : ℕ → ℂ := mrtPrimeEulerTerm F t
  have hz (p : ℕ) (hp : p ∈ primesUpTo N) : ‖z p‖ ≤ 1 / 2 := by
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    exact (mrtPrimeEulerTerm_norm_le F t hprime.pos (hFb p hprime.pos)).trans
      (one_div_le_one_div_of_le (by norm_num) hp2)
  rw [(mrt_typical_smooth_euler F hF1 hF hFb N t J P hP hdis).tsum_eq]
  have he := mrt_partitioned_euler_bound (primesUpTo N) J P z hP hdis hz
  apply he.trans
  have hmass : (∑ p ∈ primesUpTo N, (‖z p‖ + ‖z p‖ ^ 2)) ≤
      (∑ p ∈ primesUpTo N, (1 : ℝ) / p) +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hn := mrtPrimeEulerTerm_norm_le F t hprime.pos (hFb p hprime.pos)
    apply add_le_add hn
    simpa only [one_div, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hfull := mrt_finite_euler_distance_bound F hFb t N
  calc
    _ ≤ Real.sqrt (Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
          squaredDistance F (mrtArchimedeanTwist t) N +
          ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2)) *
        Real.exp (((∑ p ∈ primesUpTo N, (1 : ℝ) / p) +
          ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) / 2) := by
      exact mul_le_mul (Real.sqrt_le_sqrt hfull)
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hmass (by norm_num)))
        (Real.exp_pos _).le (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.exp_half, ← Real.exp_add]
      congr 1
      ring

theorem mrt_typical_smooth_distance_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (F : ℕ → ℂ), F 1 = 1 →
      (∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n) → OneBounded F →
      ∀ (N : ℕ), 2 ≤ N → ∀ (t : ℝ) {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, P j ⊆ primesUpTo N) → Set.PairwiseDisjoint (J : Set ι) P →
      ‖∑' n : Nat.smoothNumbers (N + 1),
        if mrtTypical J P n then LSeries.term F (1 + (t : ℂ) * Complex.I) n else 0‖ ≤
        C * Real.log N * Real.exp (-squaredDistance F (mrtArchimedeanTwist t) N / 2) := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  refine ⟨Real.exp (C + 2), Real.exp_pos _, ?_⟩
  intro F hF1 hF hFb N hN t ι J P hP hdis
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hm := hC (N : ℝ) hN2
  rw [mrt_sievePrimesUpTo_nat] at hm
  have hmass := (abs_le.mp hm).2
  have hsq := mrt_prime_inverse_square_sum N
  calc
    _ ≤ Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance F (mrtArchimedeanTwist t) N / 2 +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) :=
      mrt_typical_smooth_euler_bound F hF1 hF hFb N t J P hP hdis
    _ ≤ Real.exp (C + 2 + Real.log (Real.log N) +
        (-squaredDistance F (mrtArchimedeanTwist t) N / 2)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hlog]

end TwoPointCorrelations

end OAI
end U33_26

section U33_27
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma minor_arc_kernel_le (L α : ℝ) : minorArcGeometricBound L α ≤ L := by
  unfold minorArcGeometricBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem minor_arc_separated_kernel {ι : Type*} (S : Finset ι) (θ : ι → ℝ)
    (δ V : ℝ) (hδ : 0 < δ) (hV : 0 ≤ V)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (θ i : UnitAddCircle) (θ j : UnitAddCircle)) :
    (∑ i ∈ S, minorArcGeometricBound V (θ i)) ≤
      2 * V + (2 / δ) * (1 + Real.log (⌈(1 / 2 : ℝ) / δ⌉₊ : ℝ)) := by
  let x := fun i => θ i - (round (θ i) : ℝ)
  apply minor_arc_packing_sum S x (fun i => minorArcGeometricBound V (θ i))
    δ V (1 / 2) hδ hV
  · intro i hi j hj hij
    exact (hsep i hi j hj hij).trans (minor_arc_centered_difference (θ i) (θ j))
  · intro i _
    exact minor_arc_centered_small (θ i)
  · intro i _
    exact minor_arc_kernel_le V (θ i)
  · intro i _ hxi
    have hnorm : ‖(θ i : UnitAddCircle)‖ = |x i| := UnitAddCircle.norm_eq
    have hb := minor_arc_geometric_circle (L := V) (hnorm.symm ▸ hxi)
    apply (hb.trans (min_le_right _ _)).trans
    rw [hnorm]
    exact one_div_le_one_div_of_le hxi (by linarith)

theorem minor_arc_rational_block (S : Finset ℤ) (α : ℝ) (a q : ℤ)
    (hq : 0 < q) (hcop : IsCoprime q a) (V : ℝ) (hV : 0 ≤ V)
    (hwidth : ∀ m ∈ S, ∀ n ∈ S, |((m - n : ℤ) : ℝ)| ≤ (q : ℝ) / 2)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ S, minorArcGeometricBound V ((n : ℝ) * α)) ≤
      2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hb := minor_arc_separated_kernel S (fun n => (n : ℝ) * α)
    (1 / (2 * (q : ℝ))) V (by positivity) hV
    (fun m hm n hn hmn => minor_arc_pair_spacing hq hcop hmn (hwidth m hm n hn) happrox)
  have hceil : ⌈(1 / 2 : ℝ) / (1 / (2 * (q : ℝ)))⌉₊ = q.toNat := by
    rw [show (1 / 2 : ℝ) / (1 / (2 * (q : ℝ))) = (q : ℝ) by field_simp]
    exact Nat.ceil_intCast q
  have hcast : (q.toNat : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hq.le
  rw [hceil, hcast] at hb
  have he : 2 / (1 / (2 * (q : ℝ))) = 4 * (q : ℝ) := by field_simp; norm_num
  rw [he] at hb
  exact hb

end TwoPointCorrelations

end OAI
end U33_27

section U33_28
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma minor_arc_sum_fourth {ι : Type*} (S : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ S, a i) ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ i ∈ S, a i ^ 4 := by
  have h₁ := sq_sum_le_card_mul_sum_sq (s := S) (f := a)
  have h₂ := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => a i ^ 2)
  calc
    _ = ((∑ i ∈ S, a i) ^ 2) ^ 2 := by ring
    _ ≤ ((S.card : ℝ) * ∑ i ∈ S, a i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = (S.card : ℝ) ^ 2 * (∑ i ∈ S, a i ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ (S.card : ℝ) ^ 2 * ((S.card : ℝ) * ∑ i ∈ S, (a i ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; ring

lemma minor_arc_weighted_fourth {ι : Type*} (S : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ S, a i * b i‖ ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ i ∈ S, ‖b i‖ ^ 4 := by
  have hn : ‖∑ i ∈ S, a i * b i‖ ≤ ∑ i ∈ S, ‖b i‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg (b i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 4).trans (minor_arc_sum_fourth S (fun i => ‖b i‖))

lemma minor_arc_norm_sum_duality (S : Finset ℕ) (f : ℕ → ℂ) :
    ∃ θ : ℕ → ℂ, (∀ k, ‖θ k‖ = 1) ∧
      (∑ k ∈ S, ‖f k‖) = ‖∑ k ∈ S, θ k * f k‖ := by
  classical
  choose θ hθnorm hθmul using (fun k => Complex.exists_norm_eq_mul_self (f k))
  refine ⟨θ, hθnorm, ?_⟩
  have he : (∑ k ∈ S, θ k * f k) = ((∑ k ∈ S, ‖f k‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl (fun k _ => (hθmul k).symm)
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun k _ => norm_nonneg (f k)))]

end TwoPointCorrelations

end OAI
end U33_28
