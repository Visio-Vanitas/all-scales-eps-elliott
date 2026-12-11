import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Convolution
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P020
import Conjectures.Erdos.EpsMrtShortExponential.P025
import Conjectures.Erdos.EpsMrtShortExponential.P026
import Conjectures.Erdos.EpsMrtShortExponential.P029
import Conjectures.Erdos.EpsMrtShortExponential.P032
import Conjectures.Erdos.EpsMrtShortExponential.P033
import Conjectures.Erdos.EpsMrtShortExponential.P035
import Conjectures.Erdos.EpsMrtShortExponential.P036

section U37_0
namespace OAI

namespace TwoPointCorrelations

open Finset Complex MeasureTheory Erdos970
open scoped Classical 

noncomputable def halaszSmoothFunction (f : ℕ → ℂ) (N n : ℕ) : ℂ :=
  if n ∈ Nat.smoothNumbers (N + 1) then f n else 0

noncomputable def halaszFiniteCoefficient (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ P then a n else 0

lemma halasz_smooth_term (f : ℕ → ℂ) (N : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (halaszSmoothFunction f N) s n =
      (Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s) n := by
  by_cases hn : n ∈ Nat.smoothNumbers (N + 1) <;>
    simp [LSeries.term, halaszSmoothFunction, hn]

lemma halasz_smooth_LSeries (f : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    LSeries (halaszSmoothFunction f N) s =
      ∑' n : Nat.smoothNumbers (N + 1), LSeries.term f s n := by
  rw [LSeries, tsum_subtype (Nat.smoothNumbers (N + 1)) (LSeries.term f s)]
  exact tsum_congr (halasz_smooth_term f N s)

lemma halasz_smooth_LSeries_summable (f : ℕ → ℂ) (hf1 : f 1 = 1)
    (hf : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hbound : OneBounded f) (N : ℕ) (t : ℝ) :
    LSeriesSummable (halaszSmoothFunction f N) (1 + (t : ℂ) * Complex.I) := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have hs : Summable (fun n : Nat.smoothNumbers (N + 1) => LSeries.term f s n) :=
    (mrt_smooth_euler_product f hf1 hf hbound N t).1.of_norm
  have hi : Summable ((Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s)) :=
    (summable_subtype_iff_indicator (s := Nat.smoothNumbers (N + 1))).mp hs
  change Summable (LSeries.term (halaszSmoothFunction f N) s)
  have he : LSeries.term (halaszSmoothFunction f N) s =
      (Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s) :=
    funext (halasz_smooth_term f N s)
  rw [he]
  exact hi

lemma halasz_smooth_function_eq {f : ℕ → ℂ} {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    halaszSmoothFunction f N n = f n := by
  exact ite_eq_left (Nat.mem_smoothNumbers_of_lt hn (Nat.lt_succ_of_le hnN))

lemma halasz_finite_term (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (halaszFiniteCoefficient P a) s n =
      if n ∈ P then LSeries.term a s n else 0 := by
  by_cases hn : n ∈ P <;> simp [halaszFiniteCoefficient, LSeries.term, hn]

lemma halasz_finite_LSeries_summable (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (halaszFiniteCoefficient P a) s := by
  apply summable_of_ne_finset_zero (s := P)
  intro n hn
  simp only [halasz_finite_term, hn, ite_false]

lemma halasz_finite_LSeries (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) :
    LSeries (halaszFiniteCoefficient P a) s = ∑ n ∈ P, LSeries.term a s n := by
  unfold LSeries
  rw [tsum_eq_sum (s := P) (fun n hn => by simp [halasz_finite_term, hn])]
  exact sum_congr rfl (fun n hn => by simp [halasz_finite_term, hn])

theorem halasz_smooth_triple_perron (f : ℕ → ℂ) (hf1 : f 1 = 1)
    (hf : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hbound : OneBounded f) (N : ℕ) (P Q : Finset ℕ) (a b : ℕ → ℂ)
    {x : ℝ} (hx : 0 < x) (hxnat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    (∑ n ∈ Icc 1 ⌊x⌋₊,
      LSeries.convolution (halaszFiniteCoefficient P a)
        (LSeries.convolution (halaszFiniteCoefficient Q b) (halaszSmoothFunction f N)) n *
          ((1 - (n : ℝ) / x : ℝ) : ℂ)) =
      VerticalIntegral' (fun s =>
        (∑ p ∈ P, LSeries.term a s p) * (∑ q ∈ Q, LSeries.term b s q) *
          LSeries (halaszSmoothFunction f N) s * modFivePerronKernel x s) 1 := by
  have hc (t : ℝ) :=
    (halasz_finite_LSeries_summable P a (1 + (t : ℂ) * Complex.I)).convolution
      ((halasz_finite_LSeries_summable Q b (1 + (t : ℂ) * Complex.I)).convolution
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t))
  have hc0 := hc 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hc0
  rw [← modFivePerron_finite_sum _ (x := x) (σ := 1) hx (by norm_num) hc0 hxnat]
  simp only [VerticalIntegral', VerticalIntegral]
  apply congrArg
  apply congrArg
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [Complex.ofReal_one]
  rw [LSeries_convolution' (halasz_finite_LSeries_summable P a _)
    ((halasz_finite_LSeries_summable Q b _).convolution
      (halasz_smooth_LSeries_summable f hf1 hf hbound N t)),
    LSeries_convolution' (halasz_finite_LSeries_summable Q b _)
      (halasz_smooth_LSeries_summable f hf1 hf hbound N t),
    halasz_finite_LSeries, halasz_finite_LSeries]
  ring

end TwoPointCorrelations

end OAI
end U37_0

section U37_1
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszGoodLongTuples {n N ℓ : ℕ} (L : Fin ℓ → Fin n) :
    Finset (Fin n → Fin N) := univ.filter (fun x => Function.Injective (x ∘ L))

noncomputable def halaszBadLongCount {n k N ℓ : ℕ} (L : Fin ℓ → Fin (n+2)) : ℕ :=
  (univ.filter (fun xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N) =>
    ¬Function.Injective (xy.1 ∘ L) ∧
    halaszVinogradovFrequency k xy.1=halaszVinogradovFrequency k xy.2)).card

theorem halasz_bad_long_count_bound {n k N ℓ : ℕ} (L : Fin ℓ → Fin (n+2))
    (hL : Function.Injective L) :
    halaszBadLongCount (k := k) (N := N) L ≤ ℓ^2*halaszRepeatedCount n k N := by
  let P := (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun ij => ij.1≠ij.2)
  let S := fun ij : Fin ℓ × Fin ℓ => halaszPairCollision n k N (L ij.1) (L ij.2)
  have hsub : (univ.filter (fun xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N) =>
      ¬Function.Injective (xy.1 ∘ L) ∧
      halaszVinogradovFrequency k xy.1=halaszVinogradovFrequency k xy.2)) ⊆
      P.biUnion S := by
    intro xy hxy
    obtain ⟨hbad,hfreq⟩ := (mem_filter.mp hxy).2
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hbad
    apply mem_biUnion.mpr
    refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hne⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,hij,hfreq⟩
  have hP : P.card≤ℓ^2 := by
    calc
      P.card ≤ (univ : Finset (Fin ℓ × Fin ℓ)).card := card_filter_le _ _
      _ = ℓ^2 := by simp [pow_two]
  calc
    halaszBadLongCount (k := k) (N := N) L ≤ (P.biUnion S).card := card_le_card hsub
    _ ≤ ∑ ij∈P, (S ij).card := card_biUnion_le
    _ ≤ ∑ _ij∈P, halaszRepeatedCount n k N := by
      apply sum_le_sum
      intro ij hij
      exact halasz_pair_collision_bound _ _ (fun h => (mem_filter.mp hij).2 (hL h))
    _ = P.card*halaszRepeatedCount n k N := by simp
    _ ≤ ℓ^2*halaszRepeatedCount n k N := Nat.mul_le_mul_right _ hP

lemma halasz_frequency_energy (n k N : ℕ) :
    halaszFiberEnergy (univ : Finset (Fin n → Fin N)) (halaszVinogradovFrequency k) =
      halaszVinogradovCount n k N := by
  rw [← halasz_nat_power_energy n k N]
  apply halasz_fiber_energy_congr
  intro x _ y _
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    simp only [halaszVinogradovFrequency,← Nat.cast_sum] at hj
    exact_mod_cast hj
  · intro h
    funext j
    simp only [halaszVinogradovFrequency,← Nat.cast_sum]
    exact_mod_cast congrFun h j

theorem halasz_long_collision_partition {n k N ℓ : ℕ} (L : Fin ℓ → Fin (n+2))
    (hL : Function.Injective L) :
    halaszVinogradovCount (n+2) k N ≤ 2*(ℓ^2*halaszRepeatedCount n k N) +
      halaszFiberEnergy (halaszGoodLongTuples (N := N) L) (halaszVinogradovFrequency k) := by
  have h := halasz_energy_restriction (univ : Finset (Fin (n+2) → Fin N))
    (halaszGoodLongTuples (N := N) L) (halaszVinogradovFrequency k)
  rw [halasz_frequency_energy] at h
  apply h.trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left 2
  convert halasz_bad_long_count_bound (k := k) (N := N) L hL using 1
  unfold halaszCrossCount halaszBadLongCount
  congr 1
  ext xy
  simp only [mem_filter,mem_product,mem_sdiff,mem_univ,true_and,
    halaszGoodLongTuples,and_true]

end TwoPointCorrelations

end OAI
end U37_1

section U37_2
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma major_arc_divisor_reciprocal (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, (d:ℝ)⁻¹) ≤ 1+Real.log q := by
  have hs : q.divisors ⊆ Icc 1 q := by
    intro d hd
    have hdq := (Nat.mem_divisors.mp hd).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdq hq,Nat.le_of_dvd hq hdq⟩
  calc
    _  ≤  ∑ d ∈ Icc 1 q, (d:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = (harmonic q:ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    _  ≤  _ := harmonic_le_one_add_log q

lemma major_arc_divisor_weighted (q : ℕ) (hq : 0 < q) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ d ∈ q.divisors, Real.sqrt ((q/d:ℕ):ℝ)*(A/(d:ℝ)+B))  ≤
      Real.sqrt (q:ℝ)*((1+Real.log q)*A+(q:ℝ)*B) := by
  calc
    _  ≤  ∑ d ∈ q.divisors, Real.sqrt (q:ℝ)*(A/(d:ℝ)+B) := by
      apply sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.sqrt_le_sqrt
      exact_mod_cast Nat.div_le_self q d
    _ = Real.sqrt (q:ℝ)*(A*(∑ d ∈ q.divisors,(d:ℝ)⁻¹)+(q.divisors.card:ℝ)*B) := by
      rw [mul_sum]
      simp only [div_eq_mul_inv,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    _  ≤  _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply add_le_add
      · simpa only [mul_comm] using mul_le_mul_of_nonneg_left
          (major_arc_divisor_reciprocal q hq) hA
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self q) hB

lemma major_arc_log_overhead {W : ℝ} (hW : 1 ≤ W) :
    1+Real.log W ≤ 101*W^(1/100:ℝ) := by
  have hp : 1 ≤ W^(1/100:ℝ) := Real.one_le_rpow hW (by norm_num)
  have hl := Real.log_le_rpow_div (show 0 ≤ W by linarith) (show (0:ℝ) < 1/100 by norm_num)
  nlinarith

end TwoPointCorrelations

end OAI
end U37_2

section U37_3
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma major_arc_rational_val (q : ℕ) [NeZero q] (r : ℤ) (n : ℕ) :
    additiveCharacter ((r:ℝ)/q) (n:ZMod q).val = additiveCharacter ((r:ℝ)/q) n := by
  rw [major_arc_rational_character,major_arc_rational_character]
  simp

lemma major_arc_character_inversion_nat (q : ℕ) [NeZero q] (r : ℤ) (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, mrtAdditiveCharacterCoefficient q r χ*naturalCharacter χ n) =
      if IsUnit (n:ZMod q) then additiveCharacter ((r:ℝ)/q) n else 0 := by
  rw [show (∑ χ : DirichletCharacter ℂ q,
      mrtAdditiveCharacterCoefficient q r χ*naturalCharacter χ n) =
    ∑ χ : DirichletCharacter ℂ q, mrtAdditiveCharacterCoefficient q r χ*χ (n:ZMod q) by rfl]
  rw [mrt_additive_character_inversion,major_arc_rational_val]

lemma major_arc_divisor_quotient_pos {q : ℕ} (hq : 0 < q)
    (d : {d : ℕ // d ∈ q.divisors}) : 0 < q/d.val := by
  have hdq := (Nat.mem_divisors.mp d.property).1
  exact Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_dvd_of_pos hdq hq)

noncomputable def majorArcDivisorTerm {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (q : ℕ) (hq : 0 < q) (r : ℤ)
    (d : {d : ℕ // d ∈ q.divisors}) (n : ℕ) : ℂ := by
  letI : NeZero (q/d.val) := ⟨(major_arc_divisor_quotient_pos hq d).ne'⟩
  exact F d.val * ∑ χ : DirichletCharacter ℂ (q/d.val),
    mrtAdditiveCharacterCoefficient (q/d.val) r χ *
      dilationSequence d.val (mrtTypicalCoefficient J P (twistByCharacter F χ)) n

lemma major_arc_divisor_term {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : ∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b)
    (q : ℕ) (hq : 0 < q) (r : ℤ) (d : {d : ℕ // d ∈ q.divisors})
    (havoid : mrtPrimeAvoids (J.biUnion P) d.val) (n : ℕ) (hn : 0 < n) :
    majorArcDivisorTerm J P F q hq r d n =
      if n.gcd q=d.val then
        mrtTypicalCoefficient J P F n*additiveCharacter ((r:ℝ)/q) n else 0 := by
  let : NeZero (q/d.val) := ⟨(major_arc_divisor_quotient_pos hq d).ne'⟩
  have hdq := (Nat.mem_divisors.mp d.property).1
  have hd : 0 < d.val := Nat.pos_of_dvd_of_pos hdq hq
  have he : majorArcDivisorTerm J P F q hq r d n =
      mrtTypicalCoefficient J P F n *
        ∑ χ : DirichletCharacter ℂ (q/d.val),
          mrtAdditiveCharacterCoefficient (q/d.val) r χ*dilate d.val (naturalCharacter χ) n := by
    unfold majorArcDivisorTerm
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro χ _
    have hh := major_arc_typical_dilation J P hP F hF hd havoid χ hn
    calc
      _ = mrtAdditiveCharacterCoefficient (q/d.val) r χ *
          (F d.val*dilationSequence d.val (mrtTypicalCoefficient J P (twistByCharacter F χ)) n) := by ring
      _ = _ := by rw [←hh]; ring
  rw [he]
  by_cases hdn : d.val∣n
  · simp only [dilate,hdn,ite_true]
    rw [major_arc_character_inversion_nat]
    by_cases hu : IsUnit ((n/d.val:ℕ):ZMod (q/d.val))
    · have hg := (major_arc_reduced_unit_iff q d.val n hq hdq hdn).mp hu
      rw [ite_eq_left hu,ite_eq_left hg]
      have hp := major_arc_gcd_phase q n hq r
      rw [hg] at hp
      rw [hp]
    · have hg : n.gcd q≠d.val := fun h => hu
        ((major_arc_reduced_unit_iff q d.val n hq hdq hdn).mpr h)
      rw [ite_eq_right hu,ite_eq_right hg,mul_zero]
  · simp only [dilate,hdn,ite_false,mul_zero,sum_const_zero]
    have hg : n.gcd q≠d.val := by
      intro hg
      exact hdn (hg ▸ Nat.gcd_dvd_left n q)
    rw [ite_eq_right hg]

theorem major_arc_divisor_expansion {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : ∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b)
    (q : ℕ) (hq : 0 < q) (r : ℤ)
    (havoid : ∀ d ∈ q.divisors, mrtPrimeAvoids (J.biUnion P) d)
    (n : ℕ) (hn : 0 < n) :
    mrtTypicalCoefficient J P F n*additiveCharacter ((r:ℝ)/q) n =
      ∑ d : {d : ℕ // d ∈ q.divisors}, majorArcDivisorTerm J P F q hq r d n := by
  simp_rw [major_arc_divisor_term J P hP F hF q hq r _ (havoid _ (Subtype.property _)) n hn]
  let dg : {d : ℕ // d ∈ q.divisors} := ⟨n.gcd q,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q,hq.ne'⟩⟩
  rw [sum_eq_single dg]
  · simp [dg]
  · intro d _ hd
    have hg : n.gcd q≠d.val := by
      intro hg
      apply hd
      exact Subtype.ext hg.symm
    rw [ite_eq_right hg]
  · simp

end TwoPointCorrelations

end OAI
end U37_3

section U37_4
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma major_arc_character_distance (F : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) :
    squaredDistance (twistByCharacter F χ) (mrtArchimedeanTwist t) N =
      squaredDistance F (characterTwist (conjugateCharacter χ) t) N := by
  unfold squaredDistance
  apply sum_congr rfl
  intro p _
  simp only [twistByCharacter, mrtArchimedeanTwist, characterTwist,
    conjugateCharacter_apply, map_mul, Complex.conj_conj, mul_assoc]

lemma MRTDistanceLowerBound.major_arc_character {F : ℕ → ℂ} {X H : ℕ} {M : ℝ}
    (hd : MRTDistanceLowerBound F X H M) (q : ℕ) (hq : 0 < q)
    (hqmax : (q : ℝ) ≤ mrtModulusCutoff X H)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : |t| ≤ (X : ℝ)) :
    M ≤ squaredDistance (twistByCharacter F χ) (mrtArchimedeanTwist t) X := by
  rw [major_arc_character_distance]
  exact hd q hq hqmax (conjugateCharacter χ) t ht

theorem major_arc_reduction {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFb : OneBounded F) (q X H : ℕ) [NeZero q] (hH : 0 < H)
    (r : ℤ) (β W K : ℝ) (hK : 0 ≤ K)
    (hβ : |β| ≤ W / ((H : ℝ) * q))
    (havoid : ∀ b : ZMod q, mrtPrimeAvoids (J.biUnion P) (b.val.gcd q))
    (hshort : ∀ (h : ℕ), 1 ≤ h → h ≤ H →
      ∀ (b : ZMod q) (χ : DirichletCharacter ℂ (q / b.val.gcd q)),
        (b.val.gcd q : ℝ) * shortExponentialIntegral
          (mrtTypicalCoefficient J P (twistByCharacter F χ))
          (X / b.val.gcd q + 1) (h / b.val.gcd q + 1) 0 + X ≤ K) :
    shortExponentialIntegral (mrtTypicalCoefficient J P F) X H
      ((r : ℝ) / q + β) ≤ ((q : ℝ) + 2 * Real.pi * W) * K := by
  have hprefix (h : ℕ) (hh : 1 ≤ h) (hhH : h ≤ H) :
      shortExponentialIntegral (mrtTypicalCoefficient J P F) X h ((r : ℝ) / q) ≤
        (q : ℝ) * K :=
    major_arc_typical_rational_bound J P hP F hF hFb q X h r K havoid (hshort h hh hhH)
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hqr : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hb : |β| * ((H : ℝ) * q) ≤ W :=
    (le_div_iff₀ (mul_pos hHr hqr)).mp hβ
  calc
    _ ≤ (1 + 2 * Real.pi * |β| * H) * ((q : ℝ) * K) :=
      major_arc_integral_perturbation_uniform _ X H hH _ β _
        (mul_nonneg hqr.le hK) hprefix
    _ = (q : ℝ) * K + (2 * Real.pi * K) * (|β| * ((H : ℝ) * q)) := by ring
    _ ≤ (q : ℝ) * K + (2 * Real.pi * K) * W := add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U37_4

section U37_5
namespace OAI

namespace TwoPointCorrelations

noncomputable def mrtArcSubdivisionLength (H : ℕ) (W : ℝ) : ℕ := ⌊(H : ℝ) / W⌋₊

lemma mrt_arc_subdivision_bounds {H : ℕ} {W : ℝ}
    (hW : 2 ≤ W) (hH : W ^ (250 : ℕ) ≤ (H : ℝ)) :
    0 < mrtArcSubdivisionLength H W ∧ mrtArcSubdivisionLength H W ≤ H ∧
      (H : ℝ) / W ^ (2 : ℕ) ≤ (mrtArcSubdivisionLength H W : ℝ) ∧
      (mrtArcSubdivisionLength H W : ℝ) ≤ (H : ℝ) / W := by
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hH0 : (0 : ℝ) < H := (by positivity : (0 : ℝ) < W ^ (250 : ℕ)).trans_le hH
  have hp : W ^ (2 : ℕ) ≤ (H : ℝ) :=
    (pow_le_pow_right₀ hW1 (by norm_num : (2 : ℕ) ≤ 250)).trans hH
  have hWsq : 2 * W ≤ W ^ (2 : ℕ) := by nlinarith
  have htwo : (2 : ℝ) ≤ (H : ℝ) / W :=
    (le_div_iff₀ hW0).mpr (hWsq.trans hp)
  have hfloor := Nat.lt_floor_add_one ((H : ℝ) / W)
  have hlow : ((H : ℝ) / W) / 2 ≤ (mrtArcSubdivisionLength H W : ℝ) := by
    change (H : ℝ) / W / 2 ≤ (⌊(H : ℝ) / W⌋₊ : ℝ)
    linarith
  have hupper : (mrtArcSubdivisionLength H W : ℝ) ≤ (H : ℝ) / W :=
    Nat.floor_le (div_nonneg hH0.le hW0.le)
  refine ⟨Nat.floor_pos.mpr (by linarith), ?_, ?_, hupper⟩
  · have hh := hupper.trans (div_le_self hH0.le hW1)
    exact_mod_cast hh
  · calc
      _ ≤ (H : ℝ) / (2 * W) :=
        div_le_div_of_nonneg_left hH0.le (by positivity) hWsq
      _ = ((H : ℝ) / W) / 2 := by ring
      _ ≤ _ := hlow

lemma mrt_arc_subdivision_remainder {H : ℕ} {W : ℝ}
    (hW : 2 ≤ W) (hH : W ^ (250 : ℕ) ≤ (H : ℝ)) :
    (mrtArcSubdivisionLength H W : ℝ) / H ≤ W ^ (-(1 / 4 : ℝ)) := by
  have hW0 : 0 < W := by linarith
  have hH0 : (0 : ℝ) < H := (by positivity : (0 : ℝ) < W ^ (250 : ℕ)).trans_le hH
  have hupper := (mrt_arc_subdivision_bounds hW hH).2.2.2
  calc
    _ ≤ ((H : ℝ) / W) / H := div_le_div_of_nonneg_right hupper hH0.le
    _ = W ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; field_simp
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

lemma mrt_arc_subdivision_phase {H q : ℕ} {W β : ℝ}
    (hW : 2 ≤ W) (hH : W ^ (250 : ℕ) ≤ (H : ℝ)) (hq : 0 < q)
    (hβ : |β| ≤ W / ((H : ℝ) * q)) :
    |β| * (mrtArcSubdivisionLength H W : ℝ) ≤ 1 / (q : ℝ) := by
  have hW0 : 0 < W := by linarith
  have hH0 : (0 : ℝ) < H := (by positivity : (0 : ℝ) < W ^ (250 : ℕ)).trans_le hH
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hh := (mrt_arc_subdivision_bounds hW hH).2.2.2
  calc
    _ ≤ (W / ((H : ℝ) * q)) * ((H : ℝ) / W) :=
      mul_le_mul hβ hh (Nat.cast_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem mrt_arc_subdivision_integral (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) (hHX : H ≤ X) {W ε : ℝ}
    (hW : 2 ≤ W) (hH : W ^ (250 : ℕ) ≤ (H : ℝ)) (hε : 0 ≤ ε) (α : ℝ)
    (hshort : shortExponentialIntegral F (X + H) (mrtArcSubdivisionLength H W) α ≤
      ε * (X + H : ℕ) * (mrtArcSubdivisionLength H W : ℝ)) :
    shortExponentialIntegral F X H α ≤
      (X : ℝ) * H * (2 * ε + W ^ (-(1 / 4 : ℝ))) := by
  let h := mrtArcSubdivisionLength H W
  have hh : 0 < h := (mrt_arc_subdivision_bounds hW hH).1
  have hW0 : 0 < W := by linarith
  have hH0 : (0 : ℝ) < H := (by positivity : (0 : ℝ) < W ^ (250 : ℕ)).trans_le hH
  have hcount : (H / h : ℕ) * (h : ℝ) ≤ H := by
    exact_mod_cast Nat.div_mul_le_self H h
  have hX : (X + H : ℕ) ≤ (2 : ℝ) * X := by
    have hreal : (H : ℝ) ≤ X := by exact_mod_cast hHX
    push_cast
    linarith
  have hmain : (H / h : ℕ) * shortExponentialIntegral F (X + H) h α ≤
      2 * ε * X * H := by
    calc
      _ ≤ (H / h : ℕ) * (ε * (X + H : ℕ) * (h : ℝ)) :=
        mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg _)
      _ = (ε * (X + H : ℕ)) * ((H / h : ℕ) * (h : ℝ)) := by ring
      _ ≤ (ε * ((2 : ℝ) * X)) * (H : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX hε) hcount
          (by positivity) (by positivity)
      _ = _ := by ring
  have hrem : (X : ℝ) * h ≤ (X : ℝ) * H * W ^ (-(1 / 4 : ℝ)) := by
    have hb := (div_le_iff₀ hH0).mp (mrt_arc_subdivision_remainder hW hH)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg X)
  calc
    _ ≤ (H / h : ℕ) * shortExponentialIntegral F (X + H) h α + (X : ℝ) * h :=
      mrt_short_integral_subdivision F hF X H h hh α
    _ ≤ 2 * ε * X * H + (X : ℝ) * H * W ^ (-(1 / 4 : ℝ)) := add_le_add hmain hrem
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U37_5

section U37_6
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma mrt_correction_window_log_lower {W H : ℝ} {h d : ℕ}
    (hW : 1 ≤ W) (hH : W ^ (250 : ℕ) ≤ H)
    (hd : 0 < d) (hdW : (d : ℝ) ≤ W ^ (5 : ℕ))
    (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) :
    (243 / 250 : ℝ) * Real.log H ≤ Real.log (h / d + 1 : ℕ) := by
  have hW0 : 0 < W := by linarith
  have hH0 : 0 < H := (by positivity : (0 : ℝ) < W ^ (250 : ℕ)).trans_le hH
  have hpower := Real.log_le_log (by positivity : (0 : ℝ) < W ^ (250 : ℕ)) hH
  rw [Real.log_pow] at hpower
  norm_num only [Nat.cast_ofNat] at hpower
  have hquot := mrt_correction_quotient_length hW0 hd hdW hh
  have hlog := Real.log_le_log (div_pos hH0 (pow_pos hW0 7)) hquot
  rw [Real.log_div hH0.ne' (pow_ne_zero 7 hW0.ne'), Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

lemma mrt_loglog_ratio_of_comparable {H y : ℝ} (_hH0 : 0 < H)
    (_hy0 : 0 < y) (hlogH : 2 ≤ Real.log H)
    (hlo : Real.log H / 2 ≤ Real.log y) (hhi : Real.log y ≤ 2 * Real.log H) :
    Real.log (Real.log y) / Real.log y ≤
      4 * Real.log (Real.log H) / Real.log H := by
  have hLH0 : 0 < Real.log H := by linarith
  have hLy0 : 0 < Real.log y := by linarith
  have hLL0 : 0 ≤ Real.log (Real.log H) := Real.log_nonneg (by linarith)
  have hlogtwo : Real.log 2 ≤ Real.log (Real.log H) :=
    Real.log_le_log (by norm_num) hlogH
  have hLL := Real.log_le_log hLy0 hhi
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hLH0.ne'] at hLL
  have hLLhi : Real.log (Real.log y) ≤ 2 * Real.log (Real.log H) := by linarith
  calc
    _ ≤ (2 * Real.log (Real.log H)) / Real.log y :=
      div_le_div_of_nonneg_right hLLhi hLy0.le
    _ ≤ (2 * Real.log (Real.log H)) / (Real.log H / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
    _ = _ := by ring

theorem mrt_correction_window_log_rate {W H : ℝ} {h d : ℕ}
    (hW : 1 ≤ W) (hH : W ^ (250 : ℕ) ≤ H) (hlogH : 2 ≤ Real.log H)
    (hd : 0 < d) (hdW : (d : ℝ) ≤ W ^ (5 : ℕ))
    (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) (hhH : (h : ℝ) ≤ H) :
    Real.log (Real.log (h / d + 1 : ℕ)) / Real.log (h / d + 1 : ℕ) ≤
      4 * Real.log (Real.log H) / Real.log H := by
  have hW0 : 0 < W := by linarith
  have hH0 : 0 < H := (by positivity : (0 : ℝ) < W ^ (250 : ℕ)).trans_le hH
  have hq0 : (0 : ℝ) < (h / d + 1 : ℕ) := by positivity
  have hlo := mrt_correction_window_log_lower hW hH hd hdW hh
  have hL0 : 0 ≤ Real.log H := by linarith
  have hlo' : Real.log H / 2 ≤ Real.log (h / d + 1 : ℕ) := by linarith
  have hq : (h / d + 1 : ℕ) ≤ h + 1 := Nat.add_le_add_right (Nat.div_le_self h d) 1
  have hqr : ((h / d + 1 : ℕ) : ℝ) ≤ H + 1 := by
    have hr : ((h / d + 1 : ℕ) : ℝ) ≤ (h : ℝ) + 1 := by exact_mod_cast hq
    linarith
  have hH2 : 2 ≤ H := by linarith [Real.log_le_sub_one_of_pos hH0]
  have hqH : ((h / d + 1 : ℕ) : ℝ) ≤ H ^ 2 := by clear hH; nlinarith
  have hhi := Real.log_le_log hq0 hqH
  rw [Real.log_pow] at hhi
  norm_num only [Nat.cast_ofNat] at hhi
  exact mrt_loglog_ratio_of_comparable hH0 hq0 hlogH hlo' hhi

theorem mrt_correction_outer_log_scale :
    ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log (X : ℝ) ∧
      ∀ W : ℝ, 1 ≤ W → W ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ d : ℕ, 0 < d → (d : ℝ) ≤ W ^ (5 : ℕ) →
        Real.log (X : ℝ) / 2 ≤ Real.log (X / d + 1 : ℕ) ∧
        Real.log (X / d + 1 : ℕ) ≤ 2 * Real.log (X : ℝ) := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hscale : ∀ᶠ X : ℕ in atTop,
      (Real.log (X : ℝ)) ^ (2 : ℕ) ≤ (X : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall] with X hs
    dsimp only [id] at hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (X : ℝ))),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg X : (0 : ℝ) ≤ X), one_mul] at hs
    exact hs
  have hlogs : ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hscale, hlogs, eventually_ge_atTop (2 : ℕ)] with X hs hL hX
  refine ⟨hL, ?_⟩
  intro W hW hWX d hd hdW
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL0 : 0 < Real.log (X : ℝ) := by linarith
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hWpow : W ^ (5 : ℕ) ≤ (Real.log (X : ℝ)) ^ (1 / 25 : ℝ) := by
    calc
      _ ≤ ((Real.log (X : ℝ)) ^ (1 / 125 : ℝ)) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (by linarith) hWX 5
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        norm_num
  have hdL : (d : ℝ) ≤ Real.log (X : ℝ) := by
    apply hdW.trans (hWpow.trans _)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ Real.log (X : ℝ) by linarith) (show (1 / 25 : ℝ) ≤ 1 by norm_num)
  have hdX : (d : ℝ) ^ 2 ≤ X := (pow_le_pow_left₀ hdr.le hdL 2).trans hs
  have hlogd := Real.log_le_log (pow_pos hdr 2) hdX
  rw [Real.log_pow] at hlogd
  norm_num only [Nat.cast_ofNat] at hlogd
  have hquot : (X : ℝ) / d < (X / d + 1 : ℕ) := by
    apply (div_lt_iff₀ hdr).mpr
    have hnat : (X : ℝ) < (d : ℝ) * (X / d + 1 : ℕ) := by
      exact_mod_cast Nat.lt_mul_div_succ X hd
    simpa only [mul_comm] using hnat
  have hlo := Real.log_le_log (div_pos hX0 hdr) hquot.le
  rw [Real.log_div hX0.ne' hdr.ne'] at hlo
  have hq0 : (0 : ℝ) < (X / d + 1 : ℕ) := by positivity
  have hqX : ((X / d + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
    have hnat := Nat.add_le_add_right (Nat.div_le_self X d) 1
    have hreal : ((X / d + 1 : ℕ) : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast hnat
    have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hhi := Real.log_le_log hq0 hqX
  rw [Real.log_pow] at hhi
  norm_num only [Nat.cast_ofNat] at hhi
  exact ⟨by linarith, hhi⟩

end TwoPointCorrelations

end OAI
end U37_6

section U37_7
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem minor_arc_typical_integral_le {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    (X H M : ℕ) (hM : ∀ p ∈ P j, ∀ k ∈ range X, (k + H) / p < M) (α : ℝ) :
    shortExponentialIntegral (mrtTypicalCoefficient J P F) X H α ≤
      (∑ k ∈ range X, ‖minorArcBilinearWindow (P j) M H 1
        (minorArcRamareCofactor (P j) (mrtTypicalCoefficient (J.erase j) P F)) F α k‖) +
        3 * (H : ℝ) * (X + H) * ∑ p ∈ P j, 1 / (p : ℝ) ^ 2 := by
  let C := mrtTypicalCoefficient J P F
  let B := mrtTypicalCoefficient (J.erase j) P F
  let A := minorArcRamareApprox (P j) F B
  let E := fun n => C n - A n
  have herr : (∑ k ∈ range X, ‖shortExponentialSum E H α k‖) ≤
      3 * (H : ℝ) * (X + H) * ∑ p ∈ P j, 1 / (p : ℝ) ^ 2 := by
    apply minor_arc_short_square_error (P j) (hP j hj) E X H 3 (by norm_num)
    intro n hn _
    exact minor_arc_typical_ramare_pointwise J P hP hdis hj F hF hFb hn
  have hlin (k : ℕ) : shortExponentialSum C H α k =
      shortExponentialSum A H α k + shortExponentialSum E H α k := by
    simp only [shortExponentialSum_at_nat]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [shortExponentialIntegral_eq_sum]
  calc
    _ ≤ ∑ k ∈ range X, (‖shortExponentialSum A H α k‖ +
        ‖shortExponentialSum E H α k‖) := by
      apply sum_le_sum
      intro k _
      rw [show mrtTypicalCoefficient J P F = C from rfl, hlin]
      exact norm_add_le _ _
    _ = (∑ k ∈ range X, ‖minorArcBilinearWindow (P j) M H 1
          (minorArcRamareCofactor (P j) B) F α k‖) +
        ∑ k ∈ range X, ‖shortExponentialSum E H α k‖ := by
      rw [sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro k hk
      exact congrArg norm (minor_arc_ramare_short_eq_bounded (P j) M H k
        (fun p hp => (hP j hj p hp).pos) (fun p hp => hM p hp k hk) F B α)
    _ ≤ _ := add_le_add le_rfl herr

end TwoPointCorrelations

end OAI
end U37_7

section U37_8
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrtCofactorPolynomial_continuous (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) (a : ℝ) : Continuous (mrtCofactorPolynomial P F N a) := by
  unfold mrtCofactorPolynomial
  apply continuous_finsetSum
  intro m _
  by_cases hw : (N : ℝ) < a * m ∧ a * m ≤ 2 * N
  · simp only [ite_eq_left hw]
    unfold mrtDirichletAtom
    fun_prop
  · simp only [ite_eq_right hw]
    exact continuous_const

lemma mrt_extracted_prime_bins {κ : Type*} [DecidableEq κ]
    (K : Finset κ) (P : Finset ℕ) (bin : ℕ → κ)
    (hbin : ∀ p ∈ P, bin p ∈ K) (lower : κ → ℝ) (N : ℕ)
    (A B : ℕ → ℂ) (t : ℝ) :
    (∑ p ∈ P, mrtDirichletAtom A p t * mrtCofactorPolynomial P B N (lower (bin p)) t) =
      ∑ k ∈ K,
        mrtExponentialPolynomial (P.filter (fun p => bin p = k))
          (fun p => A p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t *
        mrtCofactorPolynomial P B N (lower k) t := by
  rw [← sum_fiberwise_of_maps_to hbin]
  apply sum_congr rfl
  intro k _
  unfold mrtExponentialPolynomial
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  have hbp := (mem_filter.mp hp).2
  simp only [mrtDirichletAtom, hbp]

theorem mrt_typical_general_prime_mean_square {ι : Type*}
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (lower : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P j, lower p ≤ p ∧ (p : ℝ) ≤ δ * lower p)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t -
        ∑ p ∈ P j, mrtDirichletAtom F p t *
          mrtCofactorPolynomial (P j) (mrtTypicalCoefficient (J.erase j) P F) N (lower p) t‖ ^ 2) ≤
      1408 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) := by
  let C := mrtTypicalCoefficient J P F
  let B := mrtTypicalCoefficient (J.erase j) P F
  let D := mrtDyadicPolynomial C N
  let G := mrtCoarsePolynomial (P j) lower N C
  let H : ℝ → ℂ := fun t => ∑ p ∈ P j, mrtDirichletAtom F p t *
    mrtCofactorPolynomial (P j) B N (lower p) t
  have hD : Continuous D := mrtExponentialPolynomial_continuous _ _ _
  have hG : Continuous G := mrtExponentialPolynomial_continuous _ _ _
  have hR (p : ℕ) : Continuous (fun t => mrtCofactorPolynomial (P j) B N (lower p) t) :=
    mrtCofactorPolynomial_continuous (P j) B N (lower p)
  have hH : Continuous H := by
    apply continuous_finsetSum
    intro p _
    apply Continuous.mul _ (hR p)
    unfold mrtDirichletAtom
    fun_prop
  have hboundary := mrt_coarse_error_mean_square (P j) (hP j hj) lower
    hN hδ hδ2 hL C (mrtTypicalCoefficient_oneBounded J P F hFb) hT
  rw [mrtTypicalCoefficient_supported J P hj F] at hboundary
  change (∫ t in -T..T, ‖D t - G t‖ ^ 2) ≤ _ at hboundary
  have hproduct := mrt_general_prime_factorization_mean (P j) (hP j hj) lower hN hδ hδ2 hL
    C F B (mrtTypicalCoefficient_oneBounded J P F hFb) hFb
    (mrtTypicalCoefficient_oneBounded (J.erase j) P F hFb)
    (fun p hp m hm hpm => mrtTypicalCoefficient_prime_mul_coprime J P hP hdis hj F hF hp hm hpm)
    hT
  change (∫ t in -T..T, ‖G t - H t‖ ^ 2) ≤ _ at hproduct
  have hproduct' : (∫ t in -T..T, ‖G t - H t‖ ^ 2) ≤
      512 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) := by
    apply hproduct.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (by linarith)
  have hs := mrt_restricted_energy_split (fun t => D t - H t) (fun t => G t - H t)
    (hD.sub hH) (hG.sub hH) hT.le (Set.Subset.refl (Set.Ioc (-T) T))
  have he (t : ℝ) : (D t - H t) - (G t - H t) = D t - G t := by ring
  simp only [he, ← intervalIntegral.integral_of_le (show -T ≤ T by linarith)] at hs
  apply hs.trans
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left hboundary (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hproduct' (by norm_num : (0 : ℝ) ≤ 2))
  convert hh using 1; ring

end TwoPointCorrelations

end OAI
end U37_8

section U37_9
namespace OAI

namespace TwoPointCorrelations

open Finset Filter Problem337
open scoped Classical Pointwise

lemma sieve_prime_pair_card (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ((P ×ˢ P).filter (fun v => v.1 + v.2 = N)).card ≤ (PrimePairSieve.primePairs N).card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨p, q⟩ hpq
    obtain ⟨hpq, hsum⟩ := mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    have hp2 := (hP p hp).two_le
    have hq2 := (hP q hq).two_le
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      hP p hp, by convert hP q hq using 1; omega⟩
  · rintro ⟨p, q⟩ hpq ⟨r, s⟩ hrs heq
    have hsum1 := (mem_filter.mp hpq).2
    have hsum2 := (mem_filter.mp hrs).2
    change p = r at heq
    apply Prod.ext heq
    omega

lemma sieve_prime_sum_even {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    {N : ℕ} (hN : N ∈ P + P) : 2 ∣ N := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.mp hN
  have hpodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have hqodd := (hP q hq).1.odd_of_ne_two (hP q hq).2
  exact (hpodd.add_odd hqodd).two_dvd

theorem sieve_prime_additive_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) ≤ 2 * x) →
      (Finset.addEnergy P P : ℝ) ≤ C * x ^ 3 / Real.log x ^ 4 := by
  obtain ⟨C, hC, hevent⟩ := sieve_goldbach_pairs_uniform
  refine ⟨4 * C ^ 2 * (sieveSingularMeanConstant + 1), by
    have := sieve_singular_mean_constant_nonneg
    positivity, ?_⟩
  filter_upwards [hevent] with x hx
  obtain ⟨hx1, hxlog, hpairs⟩ := hx
  intro P hP
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  let A := C * x / Real.log x ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsub : P + P ⊆ Icc 1 ⌊4 * x⌋₊ := by
    intro N hN
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.mp hN
    have hp2 := (hP p hp).1.two_le
    have hq2 := (hP q hq).1.two_le
    apply mem_Icc.mpr
    constructor
    · omega
    · apply (Nat.le_floor_iff (by positivity : 0 ≤ 4 * x)).mpr
      push_cast
      linarith [(hP p hp).2.2, (hP q hq).2.2]
  have hpair (N : ℕ) (hN : N ∈ P + P) :
      (((P ×ˢ P).filter (fun v => v.1 + v.2 = N)).card : ℝ) ≤ A * sieveSingularFactor N := by
    have hNI := mem_Icc.mp (hsub hN)
    have hNx : (N : ℝ) ≤ 4 * x :=
      (show (N : ℝ) ≤ ⌊4 * x⌋₊ by exact_mod_cast hNI.2).trans (Nat.floor_le (by positivity))
    calc
      _ ≤ ((PrimePairSieve.primePairs N).card : ℝ) := by
        exact_mod_cast sieve_prime_pair_card P (fun p hp => (hP p hp).1) N
      _ ≤ C * x * sieveSingularFactor N / Real.log x ^ 2 := hpairs N (by omega)
        (sieve_prime_sum_even (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hN) hNx
      _ = _ := by dsimp [A]; ring
  have henergy : (Finset.addEnergy P P : ℝ) ≤
      A ^ 2 * (∑ N ∈ Icc 1 ⌊4 * x⌋₊, sieveSingularFactor N ^ 2) := by
    rw [Finset.addEnergy_eq_sum_sq', Nat.cast_sum]
    calc
      _ = ∑ N ∈ P + P, (((P ×ˢ P).filter (fun v => v.1 + v.2 = N)).card : ℝ) ^ 2 := by
        simp only [Nat.cast_pow]
      _ ≤ ∑ N ∈ P + P, (A * sieveSingularFactor N) ^ 2 := by
        apply sum_le_sum
        intro N hN
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hpair N hN) 2
      _ = A ^ 2 * (∑ N ∈ P + P, sieveSingularFactor N ^ 2) := by
        simp only [mul_pow, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun N _ _ => sq_nonneg _)) (sq_nonneg _)
  have havg := sieve_singular_square_average ⌊4 * x⌋₊
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 4 * x)
  have hK := sieve_singular_mean_constant_nonneg
  calc
    _ ≤ A ^ 2 * (sieveSingularMeanConstant * ⌊4 * x⌋₊) :=
      henergy.trans (mul_le_mul_of_nonneg_left havg (sq_nonneg _))
    _ ≤ A ^ 2 * (sieveSingularMeanConstant * (4 * x)) := by
      gcongr
    _ ≤ A ^ 2 * ((sieveSingularMeanConstant + 1) * (4 * x)) := by
      gcongr
      linarith
    _ = _ := by dsimp [A]; ring

end TwoPointCorrelations

end OAI
end U37_9

section U37_10
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical 

lemma mrt_character_shifted_norm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {eps : ℝ} (heps : 0≤eps) {p : ℕ} (hp : p.Prime) :
    ‖(characterTwist χ t p/(p:ℂ))*(Real.exp (-eps*Real.log (p:ℝ)):ℂ)‖≤1/2 := by
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hn : ‖characterTwist χ t p/(p:ℂ)‖≤1/2 := by
    rw [norm_div,Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (characterTwist_norm_le_one χ t p)
      (Nat.cast_nonneg p)).trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have he : Real.exp (-eps*Real.log (p:ℝ))≤1 := by
    apply Real.exp_le_one_iff.mpr
    have hl := Real.log_nonneg (show (1:ℝ)≤p by linarith)
    nlinarith
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) he).trans hn

lemma mrt_character_shifted_log_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {eps : ℝ} (heps : 0≤eps) (S : Finset ℕ) (hS : ∀p∈S,p.Prime) :
    Real.log ‖mrtCharacterShiftedEuler χ t eps S‖ =
      ∑ p ∈ S, Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-eps*Real.log (p:ℝ)):ℂ))⁻¹‖ := by
  rw [mrtCharacterShiftedEuler,norm_prod]
  apply Real.log_prod
  intro p hp
  apply norm_ne_zero_iff.mpr
  apply inv_ne_zero
  intro he
  have hz := mrt_character_shifted_norm χ t heps (hS p hp)
  rw [show (characterTwist χ t p/(p:ℂ))*
    (Real.exp (-eps*Real.log (p:ℝ)):ℂ)=1 from (sub_eq_zero.mp he).symm,norm_one] at hz
  norm_num at hz

lemma mrt_character_shifted_log_local {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {eps : ℝ} (heps : 0≤eps) {p : ℕ} (hp : p.Prime) :
    |Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
      (Real.exp (-eps*Real.log (p:ℝ)):ℂ))⁻¹‖| ≤
        2*Real.exp (-eps*Real.log (p:ℝ))/(p:ℝ) := by
  have hh := mrt_local_euler_log_lipschitz (mrt_character_shifted_norm χ t heps hp)
    (show ‖(0:ℂ)‖≤1/2 by norm_num)
  simp only [sub_zero,inv_one,norm_one,Real.log_one] at hh
  have hb : ‖characterTwist χ t p/(p:ℂ)‖≤1/(p:ℝ) := by
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (characterTwist_norm_le_one χ t p) (Nat.cast_nonneg p)
  have hn : ‖(characterTwist χ t p/(p:ℂ))*
      (Real.exp (-eps*Real.log (p:ℝ)):ℂ)‖≤
      Real.exp (-eps*Real.log (p:ℝ))/(p:ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    convert mul_le_mul_of_nonneg_right hb (Real.exp_pos (-eps*Real.log (p:ℝ))).le using 1
    ring
  apply hh.trans
  calc
    _ ≤ 2*(Real.exp (-eps*Real.log (p:ℝ))/(p:ℝ)) :=
      mul_le_mul_of_nonneg_left hn (by norm_num)
    _ = _ := by ring

lemma mrt_character_shifted_finite_tail {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {X Y : ℕ} (hX : 1≤Real.log (X:ℝ)) (hXY : X≤Y) :
    |Real.log ‖mrtCharacterShiftedEuler χ t (1/Real.log (X:ℝ)) (primesUpTo Y)‖-
      Real.log ‖mrtCharacterShiftedEuler χ t (1/Real.log (X:ℝ)) (primesUpTo X)‖| ≤
        8+8*halaszMertensConstant := by
  have heps : 0≤1/Real.log (X:ℝ) := by positivity
  have hsub : primesUpTo X⊆primesUpTo Y := by
    intro p hp
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hp).trans_le (by omega)),hprime⟩
  let S := primesUpTo Y \ primesUpTo X
  have hS : ∀p∈S,p.Prime ∧ X<p := by
    intro p hp
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hp
    have hprime := (mem_filter.mp hy).2
    refine ⟨hprime,?_⟩
    by_contra hh
    exact hx (mem_filter.mpr ⟨mem_range.mpr (by omega),hprime⟩)
  rw [mrt_character_shifted_log_sum χ t heps (primesUpTo Y) (fun p hp => (mem_filter.mp hp).2),
    mrt_character_shifted_log_sum χ t heps (primesUpTo X) (fun p hp => (mem_filter.mp hp).2),
    ← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ p ∈ S, |Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-(1/Real.log (X:ℝ))*Real.log (p:ℝ)):ℂ))⁻¹‖| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, 2*Real.exp (-(1/Real.log (X:ℝ))*Real.log (p:ℝ))/(p:ℝ) :=
      sum_le_sum (fun p hp => mrt_character_shifted_log_local χ t heps (hS p hp).1)
    _ = 2*∑ p ∈ S, Real.exp (-Real.log (p:ℝ)/Real.log (X:ℝ))/(p:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      rw [show -(1/Real.log (X:ℝ))*Real.log (p:ℝ)=
        -Real.log (p:ℝ)/Real.log (X:ℝ) by ring]
      ring
    _ ≤ 8+8*halaszMertensConstant := by
      have hh := mrt_character_prime_tail_bound hX S hS
      nlinarith

theorem mrt_character_LSeries_truncation {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {X : ℕ} (hX : 1≤Real.log (X:ℝ)) :
    |Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
      Real.log ‖mrtCharacterShiftedEuler χ t (1/Real.log (X:ℝ)) (primesUpTo X)‖| ≤
        8+8*halaszMertensConstant := by
  have heps : 0<1/Real.log (X:ℝ) := by positivity
  have hs : 1<(1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I).re := by
    simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]
    linarith
  have hn := χ.LSeries_ne_zero_of_one_lt_re hs
  have ht := mrt_character_shifted_euler_limit χ t heps
  have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr hn)).tendsto.comp ht.norm
  apply le_of_tendsto ((hlog.sub tendsto_const_nhds).abs)
  filter_upwards [eventually_ge_atTop X] with Y hXY
  exact mrt_character_shifted_finite_tail χ t hX hXY

theorem mrt_character_euler_LSeries_comparison {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {X : ℕ} (hX : 1≤Real.log (X:ℝ)) :
    |Real.log ‖mrtCharacterPrimeEuler χ t (primesUpTo X)‖-
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖| ≤
        10+10*halaszMertensConstant := by
  have hshift := mrt_character_euler_logarithmic_shift χ t hX (primesUpTo X) Subset.rfl
  have htail := mrt_character_LSeries_truncation χ t hX
  have hh := abs_sub_le (Real.log ‖mrtCharacterPrimeEuler χ t (primesUpTo X)‖)
    (Real.log ‖mrtCharacterShiftedEuler χ t (1/Real.log (X:ℝ)) (primesUpTo X)‖)
    (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖)
  rw [abs_sub_comm] at htail
  linarith

theorem mrt_character_prime_tail_LSeries_ratio {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {Y X : ℕ}
    (hY : 1≤Real.log (Y:ℝ)) (hX : 1≤Real.log (X:ℝ)) (hYX : Y≤X) :
    |(∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p/(p:ℂ)).re-
      (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
        Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (Y:ℝ):ℝ)-(t:ℂ)*Complex.I)‖)| ≤
        24+20*halaszMertensConstant := by
  have hsub : primesUpTo Y⊆primesUpTo X := by
    intro p hp
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hp).trans_le (by omega)),hprime⟩
  rw [sum_sdiff_eq_sub hsub,Complex.sub_re]
  have hEX := abs_le.mp (mrt_character_euler_log_error χ t X (primesUpTo X) Subset.rfl)
  have hEY := abs_le.mp (mrt_character_euler_log_error χ t Y (primesUpTo Y) Subset.rfl)
  have hLX := abs_le.mp (mrt_character_euler_LSeries_comparison χ t hX)
  have hLY := abs_le.mp (mrt_character_euler_LSeries_comparison χ t hY)
  apply abs_le.mpr
  constructor <;> linarith [hEX.1,hEX.2,hEY.1,hEY.2,hLX.1,hLX.2,hLY.1,hLY.2]

end TwoPointCorrelations

end OAI
end U37_10

section U37_11
namespace OAI

namespace TwoPointCorrelations

lemma minor_arc_parameter_bound (R H W q V : ℝ)
    (hR : 1 ≤ R) (hW : 1 ≤ W) (hWR : W ≤ R)
    (hWq : W ≤ q) (hqH : q ≤ H / W) (hRH : R ≤ H / W)
    (hV : 0 ≤ V) (hVR : V ≤ H / R) :
    2 * (3 * (4 * R + 1) / q + 1) * (2 * V + 4 * q * (1 + Real.log q)) ≤
      192 * H * (1 + Real.log H) / W := by
  have hR0 : 0 < R := by linarith
  have hW0 : 0 < W := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le hW0 hWq
  have hH1 : 1 ≤ H := by
    have hwq : W * q ≤ H := by nlinarith [(le_div_iff₀ hW0).mp hqH]
    nlinarith
  have hH0 : 0 < H := by linarith
  have hqH' : q ≤ H := by
    have hmul := (le_div_iff₀ hW0).mp hqH
    nlinarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (hW.trans hWq)
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hlog : Real.log q ≤ Real.log H := Real.log_le_log hq0 hqH'
  have hA : 4 * R + 1 ≤ 5 * R := by linarith
  have h₁ : 12 * (4 * R + 1) * V / q ≤ 60 * H / W := by
    calc
      _ ≤ 12 * (5 * R) * (H / R) / q := by gcongr
      _ = 60 * H / q := by field_simp; ring
      _ ≤ _ := by gcongr
  have h₂ : 24 * (4 * R + 1) * (1 + Real.log q) ≤
      120 * (H / W) * (1 + Real.log H) := by
    calc
      _ ≤ 24 * (5 * R) * (1 + Real.log H) := by gcongr
      _ = 120 * R * (1 + Real.log H) := by ring
      _ ≤ _ := by gcongr
  have h₃ : 4 * V ≤ 4 * H / W := by
    calc
      _ ≤ 4 * (H / R) := mul_le_mul_of_nonneg_left hVR (by norm_num)
      _ = 4 * H / R := by ring
      _ ≤ _ := by gcongr
  have h₄ : 8 * q * (1 + Real.log q) ≤ 8 * (H / W) * (1 + Real.log H) := by
    gcongr
  have hsmall : 64 * H / W ≤ 64 * (H / W) * (1 + Real.log H) := by
    have hnonneg : 0 ≤ 64 * (H / W) := by positivity
    calc
      64 * H / W = (64 * (H / W)) * 1 := by ring
      _ ≤ (64 * (H / W)) * (1 + Real.log H) :=
        mul_le_mul_of_nonneg_left (by linarith) hnonneg
  have he : 2 * (3 * (4 * R + 1) / q + 1) * (2 * V + 4 * q * (1 + Real.log q)) =
      12 * (4 * R + 1) * V / q + 24 * (4 * R + 1) * (1 + Real.log q) +
        4 * V + 8 * q * (1 + Real.log q) := by field_simp; ring
  rw [he]
  calc
    _ ≤ (60 * H / W + 120 * (H / W) * (1 + Real.log H)) +
        4 * H / W + 8 * (H / W) * (1 + Real.log H) := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
    _ = 64 * H / W + 128 * (H / W) * (1 + Real.log H) := by ring
    _ ≤ 64 * (H / W) * (1 + Real.log H) +
        128 * (H / W) * (1 + Real.log H) := add_le_add hsmall le_rfl
    _ = 192 * H * (1 + Real.log H) / W := by ring

end TwoPointCorrelations

end OAI
end U37_11

section U37_12
namespace OAI

namespace J970

section

open UniqueFactorizationMonoid
namespace ErdosComplexCurveFactors
open ErdosCriticalGeometry

noncomputable def complexPolynomialNormalization : StrongNormalizationMonoid (MV ℂ) :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

noncomputable local instance : StrongNormalizationMonoid (ErdosCriticalGeometry.MV ℂ) := complexPolynomialNormalization

theorem associated_constant {F G : MV ℂ} (h : Associated F G) :
    ∃ a : ℂ, a ≠ 0 ∧ G = MvPolynomial.C a * F := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,ha,hua⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨a,ha.ne_zero,by rw [← hu,hua,mul_comm]⟩

theorem associated_totalDegree {F G : MV ℂ} (h : Associated F G) : F.totalDegree = G.totalDegree := by
  obtain ⟨a,ha,rfl⟩ := associated_constant h
  exact (scalar_totalDegree a ha F).symm

theorem associated_squarePoints {F G : MV ℂ} (h : Associated F G) (S : ℝ) :
    complexSquarePoints F S = complexSquarePoints G S := by
  obtain ⟨a,ha,rfl⟩ := associated_constant h
  exact (complexSquare_scalar a ha F S).symm

theorem irreducible_totalDegree_pos {F : MV ℂ} (hF : Irreducible F) : 0 < F.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hd
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : F.coeff 0 ≠ 0 := by
    intro hc
    apply hF.ne_zero
    rw [he,hc,map_zero]
  apply hF.not_isUnit
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

theorem totalDegree_multiset_prod (s : Multiset (MV ℂ)) (hs : ∀ F ∈ s, F ≠ 0) :
    s.prod.totalDegree = (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons F s ih =>
      have hF := hs F (Multiset.mem_cons_self _ _)
      have hrest : ∀ G ∈ s, G ≠ 0 := fun G hG => hs G (Multiset.mem_cons_of_mem hG)
      have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hrest 0 h rfl)
      rw [Multiset.prod_cons,MvPolynomial.totalDegree_mul_of_isDomain hF hprod,
        Multiset.map_cons,Multiset.sum_cons,ih hrest]

theorem multiset_card_le_degree_sum (s : Multiset (MV ℂ)) (hs : ∀ F ∈ s, Irreducible F) :
    s.card ≤ (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons F s ih =>
      have hF := irreducible_totalDegree_pos (hs F (Multiset.mem_cons_self _ _))
      have hrest := ih (fun G hG => hs G (Multiset.mem_cons_of_mem hG))
      simp only [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
      omega

theorem normalizedFactors_card_le_degree (P : MV ℂ) (hP : P ≠ 0) :
    (normalizedFactors P).card ≤ P.totalDegree := by
  have hirr := irreducible_of_normalized_factor (a := P)
  have hsum := totalDegree_multiset_prod (normalizedFactors P) (fun F hF => (hirr F hF).ne_zero)
  have hassoc := associated_totalDegree (prod_normalizedFactors hP)
  rw [hsum] at hassoc
  exact (multiset_card_le_degree_sum (normalizedFactors P) hirr).trans hassoc.le

noncomputable def nonlinearFactors (P : MV ℂ) : Finset (MV ℂ) := by
  classical
  exact (normalizedFactors P).toFinset.filter (fun F => 1 < F.totalDegree)

theorem mem_nonlinearFactors (P F : MV ℂ) :
    F ∈ nonlinearFactors P ↔ F ∈ normalizedFactors P ∧ 1 < F.totalDegree := by
  classical
  simp only [nonlinearFactors,Finset.mem_filter,Multiset.mem_toFinset]

theorem nonlinearFactors_card_le_degree (P : MV ℂ) (hP : P ≠ 0) :
    (nonlinearFactors P).card ≤ P.totalDegree := by
  classical
  exact (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans (normalizedFactors_card_le_degree P hP))

theorem nonlinearFactor_degree_le {P F : MV ℂ} (hP : P ≠ 0) (hF : F ∈ nonlinearFactors P) :
    F.totalDegree ≤ P.totalDegree :=
  MvPolynomial.totalDegree_le_of_dvd_of_isDomain
    (dvd_of_mem_normalizedFactors ((mem_nonlinearFactors P F).mp hF).1) hP

end ErdosComplexCurveFactors

end

section

open Set UniqueFactorizationMonoid
namespace ErdosComplexCurveFactors
noncomputable local instance : StrongNormalizationMonoid (ErdosCriticalGeometry.MV ℂ) := complexPolynomialNormalization
open ErdosCriticalGeometry ErdosConvexGraph
open scoped Classical

def OnNonlinearComponent (P : MV ℂ) (p : ℤ × ℤ) : Prop :=
  ∃ F : MV ℂ, Irreducible F ∧ F ∣ P ∧ 1 < F.totalDegree ∧
    MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0

noncomputable def nonlinearSquarePoints (P : MV ℂ) (S : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) ⌊S⌋).product (Finset.Icc (0 : ℤ) ⌊S⌋)).filter (OnNonlinearComponent P)

theorem mem_nonlinearSquarePoints (P : MV ℂ) (S : ℝ) (p : ℤ × ℤ) :
    p ∈ nonlinearSquarePoints P S ↔ InSquare S p ∧ OnNonlinearComponent P p := by
  simp only [nonlinearSquarePoints,InSquare,Finset.mem_filter,Finset.product_eq_sprod,
    Finset.mem_product,Finset.mem_Icc,Int.le_floor,Int.cast_nonneg_iff]

theorem nonlinearSquare_eq_union (P : MV ℂ) (hP : P ≠ 0) (S : ℝ) :
    nonlinearSquarePoints P S = (nonlinearFactors P).biUnion (fun F => complexSquarePoints F S) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hs,F,hF,hdiv,hdeg,hzero⟩ := (mem_nonlinearSquarePoints P S p).mp hp
    obtain ⟨G,hG,hFG⟩ := exists_mem_normalizedFactors_of_dvd hP hF hdiv
    have hGdeg : 1 < G.totalDegree := by rwa [← associated_totalDegree hFG]
    have hpG : p ∈ complexSquarePoints G S := by
      rw [← associated_squarePoints hFG S]
      exact (mem_complexSquarePoints F S p).mpr ⟨hs,hzero⟩
    exact Finset.mem_biUnion.mpr ⟨G,(mem_nonlinearFactors P G).mpr ⟨hG,hGdeg⟩,hpG⟩
  · intro hp
    obtain ⟨F,hF,hpF⟩ := Finset.mem_biUnion.mp hp
    have hnorm := (mem_nonlinearFactors P F).mp hF
    have hpoint := (mem_complexSquarePoints F S p).mp hpF
    exact (mem_nonlinearSquarePoints P S p).mpr
      ⟨hpoint.1,F,irreducible_of_normalized_factor F hnorm.1,
        dvd_of_mem_normalizedFactors hnorm.1,hnorm.2,hpoint.2⟩

end ErdosComplexCurveFactors

end

section

open Set UniqueFactorizationMonoid
namespace ErdosComplexCurveFactors
noncomputable local instance : StrongNormalizationMonoid (ErdosCriticalGeometry.MV ℂ) := complexPolynomialNormalization
open ErdosCriticalGeometry

theorem nonlinear_square_degree_four_bound (P : MV ℂ) (hP : P ≠ 0) (S : ℝ) (hS : 0 ≤ S) :
    ((nonlinearSquarePoints P S).card : ℝ) ≤
      182*(P.totalDegree : ℝ)^4*(1+S^((2 : ℝ)/3)) := by
  classical
  have hbound (F : MV ℂ) (hF : F ∈ nonlinearFactors P) :
      ((complexSquarePoints F S).card : ℝ) ≤
        182*(P.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3)) := by
    have hm := (mem_nonlinearFactors P F).mp hF
    calc
      _ ≤ 182*(F.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3)) :=
        irreducible_complex_curve_bound F (irreducible_of_normalized_factor F hm.1) hm.2 S hS
      _ ≤ _ := by
        gcongr
        exact_mod_cast nonlinearFactor_degree_le hP hF
  have hc : (nonlinearSquarePoints P S).card ≤
      ∑ F ∈ nonlinearFactors P, (complexSquarePoints F S).card := by
    rw [nonlinearSquare_eq_union P hP S]
    exact Finset.card_biUnion_le
  calc
    ((nonlinearSquarePoints P S).card : ℝ) ≤
        ∑ F ∈ nonlinearFactors P, ((complexSquarePoints F S).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _F ∈ nonlinearFactors P, 182*(P.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3)) :=
      Finset.sum_le_sum hbound
    _ = ((nonlinearFactors P).card : ℝ)*(182*(P.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3))) := by simp
    _ ≤ (P.totalDegree : ℝ)*(182*(P.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast nonlinearFactors_card_le_degree P hP) (by positivity)
    _ = 182*(P.totalDegree : ℝ)^4*(1+S^((2 : ℝ)/3)) := by ring

theorem nonlinear_square_bound_of_degree_le (P : MV ℂ) (hP : P ≠ 0) (D : ℕ)
    (hD : P.totalDegree ≤ D) (S : ℝ) (hS : 0 ≤ S) :
    ((nonlinearSquarePoints P S).card : ℝ) ≤ 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3)) := by
  apply (nonlinear_square_degree_four_bound P hP S hS).trans
  gcongr

end ErdosComplexCurveFactors

end

section

open Set
namespace ErdosComplexCurveFactors
open ErdosCriticalGeometry ErdosConvexGraph

noncomputable def realNonlinearSquarePoints (P : MV ℝ) (S : ℝ) : Finset (ℤ × ℤ) :=
  nonlinearSquarePoints (complexify P) S

theorem mem_realNonlinearSquarePoints (P : MV ℝ) (S : ℝ) (p : ℤ × ℤ) :
    p ∈ realNonlinearSquarePoints P S ↔ InSquare S p ∧
      ∃ F : MV ℂ, Irreducible F ∧ F ∣ MvPolynomial.map (algebraMap ℝ ℂ) P ∧
        1 < F.totalDegree ∧ MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0 := by
  simp only [realNonlinearSquarePoints,mem_nonlinearSquarePoints,OnNonlinearComponent,complexify]

theorem complexify_ne_zero {P : MV ℝ} (hP : P ≠ 0) : complexify P ≠ 0 := by
  intro h
  apply hP
  apply MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  simpa only [complexify,map_zero] using h

theorem degree_uniform_nonlinear_lattice_bound (P : MV ℝ) (hP : P ≠ 0) (D : ℕ)
    (hD : P.totalDegree ≤ D) (S : ℝ) (hS : 0 ≤ S) :
    ((realNonlinearSquarePoints P S).card : ℝ) ≤ 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3)) :=
  nonlinear_square_bound_of_degree_le (complexify P) (complexify_ne_zero hP) D
    (by rwa [complexify_totalDegree]) S hS

theorem exists_absolute_nonlinear_bound : ∃ C : ℝ, 0 < C ∧
    ∀ P : MV ℝ, P ≠ 0 → ∀ D : ℕ, 1 ≤ D → P.totalDegree ≤ D →
      ∀ S : ℝ, 1 ≤ S → ((realNonlinearSquarePoints P S).card : ℝ) ≤
        C*(D : ℝ)^4*(1+S^((2 : ℝ)/3)) := by
  refine ⟨182,by norm_num,?_⟩
  intro P hP D _ hD S hS
  exact degree_uniform_nonlinear_lattice_bound P hP D hD S (le_trans zero_le_one hS)

end ErdosComplexCurveFactors

end

section

open UniqueFactorizationMonoid
namespace ErdosRichLine
open ErdosCriticalGeometry ErdosComplexCurveFactors ErdosConvexGraph
noncomputable local instance : StrongNormalizationMonoid (ErdosCriticalGeometry.MV ℂ) := complexPolynomialNormalization

noncomputable def linearFactors (P : MV ℂ) : Finset (MV ℂ) := by
  classical
  exact (normalizedFactors P).toFinset.filter (fun F => F.totalDegree = 1)

theorem mem_linearFactors (P F : MV ℂ) :
    F ∈ linearFactors P ↔ F ∈ normalizedFactors P ∧ F.totalDegree = 1 := by
  classical
  simp only [linearFactors,Finset.mem_filter,Multiset.mem_toFinset]

theorem linearFactors_card_le_degree (P : MV ℂ) (hP : P ≠ 0) :
    (linearFactors P).card ≤ P.totalDegree := by
  classical
  exact (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans (normalizedFactors_card_le_degree P hP))

theorem zero_mem_normalized_factor (P : MV ℂ) (hP : P ≠ 0) (p : ℤ × ℤ)
    (hp : MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] P = 0) :
    ∃ F ∈ normalizedFactors P, MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0 := by
  classical
  let ev := MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)]
  obtain ⟨a,ha,hprod⟩ := associated_constant (prod_normalizedFactors hP)
  have hz : ev (normalizedFactors P).prod = 0 := by
    have h := hp
    rw [hprod,map_mul,MvPolynomial.eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left ha
  rw [map_multiset_prod] at hz
  obtain ⟨F,hF,hzF⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  exact ⟨F,hF,hzF⟩

theorem square_zero_cover (P : MV ℂ) (hP : P ≠ 0) (S : ℝ) :
    complexSquarePoints P S ⊆ nonlinearSquarePoints P S ∪
      (linearFactors P).biUnion (fun F => complexSquarePoints F S) := by
  classical
  intro p hp
  obtain ⟨hs,hzero⟩ := (mem_complexSquarePoints P S p).mp hp
  obtain ⟨F,hF,hzF⟩ := zero_mem_normalized_factor P hP p hzero
  have hirr := irreducible_of_normalized_factor F hF
  have hpos := irreducible_totalDegree_pos hirr
  by_cases hdeg : F.totalDegree = 1
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨F,(mem_linearFactors P F).mpr ⟨hF,hdeg⟩,
        (mem_complexSquarePoints F S p).mpr ⟨hs,hzF⟩⟩)
  · exact Finset.mem_union_left _ ((mem_nonlinearSquarePoints P S p).mpr
      ⟨hs,F,hirr,dvd_of_mem_normalizedFactors hF,by omega,hzF⟩)

end ErdosRichLine

end

section

namespace ErdosRichLine
open ErdosCriticalGeometry ErdosComplexCurveFactors
noncomputable local instance : StrongNormalizationMonoid (ErdosCriticalGeometry.MV ℂ) := complexPolynomialNormalization

theorem selected_point_cover (P : MV ℂ) (hP : P ≠ 0) (S : ℝ) (X : Finset (ℤ × ℤ))
    (hX : X ⊆ complexSquarePoints P S) :
    X ⊆ nonlinearSquarePoints P S ∪
      (linearFactors P).biUnion (fun F => X ∩ complexSquarePoints F S) := by
  classical
  intro p hp
  rcases Finset.mem_union.mp (square_zero_cover P hP S (hX hp)) with hn | hl
  · exact Finset.mem_union_left _ hn
  · obtain ⟨F,hF,hpF⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F,hF,Finset.mem_inter.mpr ⟨hp,hpF⟩⟩)

theorem selected_count_bound (P : MV ℂ) (hP : P ≠ 0) (D : ℕ) (hD : P.totalDegree ≤ D)
    (S : ℝ) (hS : 0 ≤ S) (X : Finset (ℤ × ℤ)) (hX : X ⊆ complexSquarePoints P S)
    (M : ℝ) (hM : 0 ≤ M)
    (hsmall : ∀ F ∈ linearFactors P, ((X ∩ complexSquarePoints F S).card : ℝ) ≤ M) :
    (X.card : ℝ) ≤ 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3))+(D : ℝ)*M := by
  classical
  have hc : X.card ≤ (nonlinearSquarePoints P S).card+
      ∑ F ∈ linearFactors P, (X ∩ complexSquarePoints F S).card :=
    (Finset.card_le_card (selected_point_cover P hP S X hX)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hlines : ((linearFactors P).card : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (linearFactors_card_le_degree P hP).trans hD
  calc
    (X.card : ℝ) ≤ ((nonlinearSquarePoints P S).card : ℝ)+
        ∑ F ∈ linearFactors P, ((X ∩ complexSquarePoints F S).card : ℝ) := by exact_mod_cast hc
    _ ≤ 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3))+∑ _F ∈ linearFactors P, M := add_le_add (nonlinear_square_bound_of_degree_le P hP D hD S hS) (Finset.sum_le_sum hsmall)
    _ = 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3))+((linearFactors P).card : ℝ)*M := by simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hlines hM)

theorem exists_rich_linear_factor (P : MV ℂ) (hP : P ≠ 0) (D : ℕ) (hD : P.totalDegree ≤ D)
    (S : ℝ) (hS : 0 ≤ S) (X : Finset (ℤ × ℤ)) (hX : X ⊆ complexSquarePoints P S)
    (M : ℝ) (hM : 0 ≤ M)
    (hlarge : 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3))+(D : ℝ)*M < (X.card : ℝ)) :
    ∃ F : MV ℂ, Irreducible F ∧ F ∣ P ∧ F.totalDegree = 1 ∧
      M < ((X ∩ complexSquarePoints F S).card : ℝ) := by
  classical
  have hex : ∃ F ∈ linearFactors P, M < ((X ∩ complexSquarePoints F S).card : ℝ) := by
    by_contra h
    push Not at h
    exact (not_le_of_gt hlarge) (selected_count_bound P hP D hD S hS X hX M hM h)
  obtain ⟨F,hF,hcard⟩ := hex
  have hn := (mem_linearFactors P F).mp hF
  exact ⟨F,UniqueFactorizationMonoid.irreducible_of_normalized_factor F hn.1,
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hn.1,hn.2,hcard⟩

end ErdosRichLine

end

end J970

end OAI
end U37_12

section U37_13
namespace OAI

namespace TwoPointCorrelations

lemma modFiveLogDerivativeConstant_pos : 0 < modFiveLogDerivativeConstant := by
  have hl : 0 < Real.log ((15 / 16 : ℝ) / (7 / 8)) := Real.log_pos (by norm_num)
  unfold modFiveLogDerivativeConstant
  positivity

lemma modFive_log_height_pos (t : ℝ) : 0 < Real.log (|t| + 2) :=
  Real.log_pos (by linarith [abs_nonneg t])

lemma modFive_log_double_height (t : ℝ) :
    Real.log (|2 * t| + 2) ≤ 2 * Real.log (|t| + 2) := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ Real.log ((|t| + 2) ^ 2) := by
      apply Real.log_le_log (by positivity)
      nlinarith [abs_nonneg t, sq_nonneg (|t|)]
    _ = 2 * Real.log (|t| + 2) := by rw [Real.log_pow]; norm_num

lemma modFive_log_disk_growth (t : ℝ) :
    Real.log (8 * modFiveInverseConstant * (|t| + 4)) ≤
      (Real.log (16 * modFiveInverseConstant) / Real.log 2 + 1) *
        Real.log (|t| + 2) := by
  have hK : 1 ≤ modFiveInverseConstant := by
    unfold modFiveInverseConstant
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
  have hA : 0 < 16 * modFiveInverseConstant := by positivity
  have hlogA : 0 ≤ Real.log (16 * modFiveInverseConstant) :=
    Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hratio : Real.log (16 * modFiveInverseConstant) ≤
      (Real.log (16 * modFiveInverseConstant) / Real.log 2) * Real.log (|t| + 2) := by
    calc
      _ = (Real.log (16 * modFiveInverseConstant) / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hlogA hlog2.le)
  calc
    _ ≤ Real.log ((16 * modFiveInverseConstant) * (|t| + 2)) := by
      apply Real.log_le_log (by positivity)
      nlinarith [mul_nonneg modFiveInverseConstant_pos.le (abs_nonneg t)]
    _ = Real.log (16 * modFiveInverseConstant) + Real.log (|t| + 2) :=
      Real.log_mul hA.ne' (by positivity)
    _ ≤ _ := by nlinarith

theorem modFive_logderiv_growth_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t : ℝ) (σ : ℝ),
      1 < σ → σ ≤ 2 →
      (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
          C * Real.log (|t| + 2) ∧
      ∀ β : ℝ, 3 / 4 ≤ β → β ≤ 1 →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0 →
        (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
            C * Real.log (|t| + 2) - 1 / (σ - β) := by
  let C := (2 / 3 : ℝ) * modFiveLogDerivativeConstant *
    (Real.log (16 * modFiveInverseConstant) / Real.log 2 + 1)
  have hC : 0 < C := by
    have hD := modFiveLogDerivativeConstant_pos
    have hK := modFiveInverseConstant_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK1 : 1 ≤ modFiveInverseConstant := by
      unfold modFiveInverseConstant
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
    have hlogK : 0 ≤ Real.log (16 * modFiveInverseConstant) :=
      Real.log_nonneg (by linarith)
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro χ hχ t σ hσ hσ2
  have hE : (2 / 3 : ℝ) * modFiveLogDerivativeConstant *
      Real.log (8 * modFiveInverseConstant * (|t| + 4)) ≤ C * Real.log (|t| + 2) := by
    dsimp [C]
    calc
      _ ≤ ((2 / 3 : ℝ) * modFiveLogDerivativeConstant) *
          ((Real.log (16 * modFiveInverseConstant) / Real.log 2 + 1) *
            Real.log (|t| + 2)) :=
        mul_le_mul_of_nonneg_left (modFive_log_disk_growth t)
          (mul_nonneg (by norm_num) modFiveLogDerivativeConstant_pos.le)
      _ = _ := by ring
  refine ⟨(modFive_neg_logderiv_re_le χ hχ t hσ hσ2).trans hE, ?_⟩
  intro β hβ hβ1 hzero
  exact (modFive_neg_logderiv_re_le_of_zero χ hχ t hσ hσ2 hβ hβ1 hzero).trans
    (sub_le_sub_right hE _)

end TwoPointCorrelations

end OAI
end U37_13

section U37_14
namespace OAI

namespace TwoPointCorrelations

open Complex ArithmeticFunction Finset
open scoped BigOperators Classical

local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩

lemma modFive_principal_term_bound (n : ℕ) :
    ‖modFiveMangoldtTwist 1 n - (vonMangoldt n : ℂ)‖ ≤
      (if n = 5 then Real.log 5 else 0) +
        (vonMangoldt n - if n.Prime then Real.log n else 0) := by
  by_cases hp : n.Prime
  · by_cases hn : n = 5
    · subst n
      have hz : (1 : DirichletCharacter ℂ 5) (5 : ZMod 5) = 0 := by
        rw [show (5 : ZMod 5) = 0 by decide, MulChar.map_zero]
      rw [modFiveMangoldtTwist]
      simp only [Nat.cast_ofNat]
      rw [hz, zero_mul, zero_sub, norm_neg, vonMangoldt_apply_prime hp]
      simp only [hp, ↓reduceIte, Nat.cast_ofNat, sub_self, add_zero]
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))]
    · have hcop : n.Coprime 5 := hp.coprime_iff_not_dvd.mpr (by
        intro hd
        exact hn ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd))
      have hu : IsUnit (n : ZMod 5) := (ZMod.isUnit_iff_coprime n 5).mpr hcop
      have hone : (1 : DirichletCharacter ℂ 5) (n : ZMod 5) = 1 := MulChar.one_apply hu
      simp [modFiveMangoldtTwist, hone, hp, hn, vonMangoldt_apply_prime hp]
  · have hn : n ≠ 5 := by intro he; subst n; exact hp (by decide)
    by_cases hu : IsUnit (n : ZMod 5)
    · have hone : (1 : DirichletCharacter ℂ 5) (n : ZMod 5) = 1 := MulChar.one_apply hu
      simp [modFiveMangoldtTwist, hone, hp, hn, vonMangoldt_nonneg]
    · have hzero : (1 : DirichletCharacter ℂ 5) (n : ZMod 5) = 0 := MulChar.map_nonunit _ hu
      simp [modFiveMangoldtTwist, hzero, hp, hn, abs_of_nonneg vonMangoldt_nonneg]

lemma modFive_principal_psi_error {x : ℝ} (hx : 1 ≤ x) :
    ‖modFiveTwistedPsi 1 x - (Chebyshev.psi x : ℂ)‖ ≤
      Real.log 5 + 2 * Real.sqrt x * Real.log x := by
  have hid : modFiveTwistedPsi 1 x - (Chebyshev.psi x : ℂ) =
      ∑ n ∈ Icc 0 ⌊x⌋₊, (modFiveMangoldtTwist 1 n - (vonMangoldt n : ℂ)) := by
    rw [modFiveTwistedPsi_eq, Chebyshev.psi_eq_sum_Icc, Complex.ofReal_sum,
      sum_sub_distrib]
  have hfive : (∑ n ∈ Icc 0 ⌊x⌋₊, if n = 5 then Real.log 5 else 0) ≤ Real.log 5 := by
    by_cases h5 : 5 ∈ Icc 0 ⌊x⌋₊
    · simp [h5]
    · simp [h5, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)]
  have hrem : (∑ n ∈ Icc 0 ⌊x⌋₊,
      (vonMangoldt n - if n.Prime then Real.log n else 0)) =
      Chebyshev.psi x - Chebyshev.theta x := by
    rw [sum_sub_distrib, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, sum_filter]
  rw [hid]
  calc
    _ ≤ ∑ n ∈ Icc 0 ⌊x⌋₊, ‖modFiveMangoldtTwist 1 n - (vonMangoldt n : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 0 ⌊x⌋₊,
        ((if n = 5 then Real.log 5 else 0) +
          (vonMangoldt n - if n.Prime then Real.log n else 0)) :=
      sum_le_sum fun n _ => modFive_principal_term_bound n
    _ = (∑ n ∈ Icc 0 ⌊x⌋₊, if n = 5 then Real.log 5 else 0) +
        (Chebyshev.psi x - Chebyshev.theta x) := by rw [sum_add_distrib, hrem]
    _ ≤ _ := add_le_add hfive (Chebyshev.psi_sub_theta_le hx)

lemma modFive_chebyshevPsi_eq {x : ℝ} (hx : 0 ≤ x) :
    Erdos970.ChebyshevPsi x = Chebyshev.psi x := by
  rw [Erdos970.ChebyshevPsi, Nat.floor_add_one hx, Nat.range_succ_eq_Icc_zero,
    Chebyshev.psi_eq_sum_Icc]

end TwoPointCorrelations

end OAI
end U37_14

section U37_15
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_mangoldt_convolution_bound (a f : ℕ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n, ‖a n‖ ≤ c * ArithmeticFunction.vonMangoldt n) (hf : OneBounded f) (n : ℕ) :
    ‖LSeries.convolution a f n‖ ≤ c * Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [LSeries.convolution_def]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, c * ArithmeticFunction.vonMangoldt p.1 := by
      apply sum_le_sum
      intro p hp
      have hp0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).2
      rw [norm_mul]
      exact (mul_le_mul (ha p.1) (hf p.2 (Nat.pos_of_ne_zero hp0)) (norm_nonneg _)
        (mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg)).trans_eq (mul_one _)
    _ = c * Real.log (n : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal (fun a _ => c * ArithmeticFunction.vonMangoldt a),
        ← mul_sum, ArithmeticFunction.vonMangoldt_sum]

lemma halasz_triple_coefficient_bound (a b f : ℕ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n, ‖a n‖ ≤ c * ArithmeticFunction.vonMangoldt n)
    (hb : ∀ n, ‖b n‖ ≤ ArithmeticFunction.vonMangoldt n) (hf : OneBounded f) (n : ℕ) :
    ‖LSeries.convolution a (LSeries.convolution b f) n‖ ≤ c * (Real.log (n : ℝ)) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hnpos)
  have hinner (m : ℕ) : ‖LSeries.convolution b f m‖ ≤ Real.log (m : ℝ) := by
    simpa only [one_mul] using halasz_mangoldt_convolution_bound b f (c := 1)
      (by norm_num) (fun n => by simpa using hb n) hf m
  rw [LSeries.convolution_def]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal,
        c * ArithmeticFunction.vonMangoldt p.1 * Real.log (n : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hpmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hp0 := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
      have hp2pos := Nat.pos_of_ne_zero hp0.2
      have hp2le : p.2 ≤ n := by
        rw [← hpmul]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp0.1)
      have hlog : Real.log (p.2 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp2pos) (by exact_mod_cast hp2le)
      rw [norm_mul]
      exact (mul_le_mul (ha p.1) (hinner p.2) (norm_nonneg _)
        (mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg)).trans
        (mul_le_mul_of_nonneg_left hlog (mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg))
    _ = c * Real.log (n : ℝ) ^ 2 := by
      rw [Nat.sum_divisorsAntidiagonal
        (fun a _ => c * ArithmeticFunction.vonMangoldt a * Real.log (n : ℝ)),
        ← sum_mul, ← mul_sum, ArithmeticFunction.vonMangoldt_sum]
      ring

end TwoPointCorrelations

end OAI
end U37_15

section U37_16
namespace OAI

namespace TwoPointCorrelations

open Finset Complex

lemma halasz_distance_nonneg (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) (t : ℝ) :
    0 ≤ squaredDistance f (mrtArchimedeanTwist t) N := by
  unfold squaredDistance
  apply sum_nonneg
  intro p hp
  apply div_nonneg _ (Nat.cast_nonneg _)
  have hprime : p.Prime := (mem_filter.mp hp).2
  have hn : ‖f p * star (mrtArchimedeanTwist t p)‖ ≤ 1 := by
    simpa only [norm_mul, norm_star, mrtArchimedeanTwist_norm, mul_one] using hf p hprime.pos
  exact sub_nonneg.mpr ((Complex.re_le_norm _).trans hn)

lemma halasz_smooth_line_continuous (f : ℕ → ℂ) (hf1 : f 1 = 1)
    (hf : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hbound : OneBounded f) (N : ℕ) :
    Continuous (fun t : ℝ => LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)) := by
  have he (t : ℝ) : LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I) =
      ∏ p ∈ primesUpTo N, (1 - mrtPrimeEulerTerm f t p)⁻¹ := by
    rw [halasz_smooth_LSeries, (mrt_smooth_euler_product f hf1 hf hbound N t).2.tsum_eq]
  simp_rw [he]
  apply continuous_finsetProd
  intro p hp
  apply Continuous.inv₀
  · unfold mrtPrimeEulerTerm mrtArchimedeanTwist
    fun_prop
  · intro t ht
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hn := mrt_prime_euler_norm_lt_one f hbound t hprime
    have heq : mrtPrimeEulerTerm f t p = 1 := (sub_eq_zero.mp ht).symm
    rw [heq, norm_one] at hn
    exact lt_irrefl _ hn

theorem halasz_smooth_uniform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) → OneBounded f →
      ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ,
      ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ C * Real.log N := by
  obtain ⟨C, hC, hb⟩ := mrt_smooth_distance_bound
  refine ⟨C, hC, ?_⟩
  intro f hf1 hf hbound N hN t
  rw [halasz_smooth_LSeries]
  apply (hb f hf1 hf hbound N hN t).trans
  have hn := halasz_distance_nonneg f hbound N t
  have hexp : Real.exp (-squaredDistance f (mrtArchimedeanTwist t) N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le hlog)

end TwoPointCorrelations

end OAI
end U37_16

section U37_17
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical 

lemma halasz_convolution_prefix (a b : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, LSeries.convolution a b n) =
      ∑ p ∈ Icc 1 N, a p * ∑ m ∈ Icc 1 (N / p), b m := by
  simp_rw [LSeries.convolution_def]
  rw [halasz_sum_divisorsAntidiagonal (fun p m => a p * b m) N,
    halasz_hyperbola_rows (fun p m => a p * b m) N]
  exact sum_congr rfl (fun p _ => (mul_sum _ _ _).symm)

lemma halasz_finite_convolution_prefix (P : Finset ℕ) (a b : ℕ → ℂ) (N : ℕ)
    (hP : P ⊆ Icc 1 N) :
    (∑ n ∈ Icc 1 N, LSeries.convolution (halaszFiniteCoefficient P a) b n) =
      ∑ p ∈ P, a p * ∑ m ∈ Icc 1 (N / p), b m := by
  rw [halasz_convolution_prefix]
  rw [← sum_subset hP (fun p _ hp => by simp [halaszFiniteCoefficient, hp])]
  apply sum_congr rfl
  intro p hp
  simp [halaszFiniteCoefficient, hp]

lemma halasz_prime_smooth_prefix (f : ℕ → ℂ) (N M : ℕ) (hMN : M ≤ N)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q, q.Prime → q ≤ M → q ∈ Q) :
    (∑ n ∈ Icc 1 M,
      LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * f q))
        (halaszSmoothFunction f N) n) = halaszPrimeConvolution f M := by
  rw [halasz_convolution_prefix, halaszPrimeConvolution, sum_filter]
  apply sum_congr rfl
  intro p hp
  have hpM := (mem_Icc.mp hp).2
  have hs : (∑ m ∈ Icc 1 (M / p), halaszSmoothFunction f N m) =
      ∑ m ∈ Icc 1 (M / p), f m := by
    apply sum_congr rfl
    intro m hm
    exact halasz_smooth_function_eq (mem_Icc.mp hm).1
      (((mem_Icc.mp hm).2.trans (Nat.div_le_self M p)).trans hMN)
  rw [hs]
  by_cases hprime : p.Prime
  · simp [halaszFiniteCoefficient, hcover p hprime hpM, hprime]
  · have hpQ : p ∉ Q := fun h => hprime (hQ p h)
    simp [halaszFiniteCoefficient, hpQ, hprime]

theorem halasz_grouped_triple_prefix (f : ℕ → ℂ) (N : ℕ) (P Q : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ p ∈ P, ∀ q, q.Prime → q ≤ N / p → q ∈ Q) :
    (∑ n ∈ Icc 1 N,
      LSeries.convolution (halaszFiniteCoefficient P
          (fun p => (Real.log (p : ℝ) : ℂ) * f p / (Real.log ((N : ℝ) / p) : ℂ)))
        (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * f q))
          (halaszSmoothFunction f N)) n) =
      ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * f p *
        (halaszPrimeConvolution f (N / p) / (Real.log ((N : ℝ) / p) : ℂ)) := by
  rw [halasz_finite_convolution_prefix P _ _ N hP]
  apply sum_congr rfl
  intro p hp
  rw [halasz_prime_smooth_prefix f N (N / p) (Nat.div_le_self N p) Q hQ (hcover p hp)]
  ring

lemma halasz_smooth_oneBounded (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) :
    OneBounded (halaszSmoothFunction f N) := by
  intro n hn
  unfold halaszSmoothFunction
  split_ifs
  · exact hf n hn
  · simp

end TwoPointCorrelations

end OAI
end U37_17

section U37_18
namespace OAI

namespace TwoPointCorrelations

open Finset Complex

noncomputable def halaszTriangularSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ)

lemma halasz_triangle_scale (a : ℕ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * halaszTriangularSum a x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ) := by
  rw [halaszTriangularSum, mul_sum]
  apply sum_congr rfl
  intro n _
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast
  field_simp

lemma halasz_triangle_difference (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (((x + m : ℝ) : ℂ) * halaszTriangularSum a (x + m) -
      (x : ℂ) * halaszTriangularSum a x) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, a n) +
        ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), a n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
  rw [halasz_triangle_scale a (by positivity), halasz_triangle_scale a hx.ne',
    Nat.floor_add_natCast hx.le]
  have hsplit (f : ℕ → ℂ) :
      (∑ n ∈ Icc 1 (⌊x⌋₊ + m), f n) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, f n) + ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), f n := by
    simpa only [Ico_add_one_right_eq_Icc] using
      (sum_Ico_consecutive f (by omega : 1 ≤ ⌊x⌋₊ + 1)
        (by omega : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ + m) + 1)).symm
  rw [hsplit]
  have he : (∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((x + m - (n : ℝ) : ℝ) : ℂ)) -
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) =
      (m : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, a n := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  linear_combination he

lemma halasz_triangle_remainder (a : ℕ → ℂ) {x B : ℝ} (hx : 0 < x) (m : ℕ)
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), a n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
      B * (m : ℝ) ^ 2 := by
  have hp (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖a n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤ B * m := by
    obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
    have hnx : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hnlo)
    have hny : (n : ℝ) ≤ x + m := by
      have hf := Nat.floor_le hx.le
      have hn' : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast hnhi
      linarith
    have hw0 : 0 ≤ x + m - (n : ℝ) := by linarith
    have hwm : x + m - (n : ℝ) ≤ (m : ℝ) := by linarith
    have hBn := hB n (mem_Icc.mpr ⟨hnlo, hnhi⟩)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact mul_le_mul hBn hwm hw0 ((norm_nonneg _).trans hBn)
  have hc : #(Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) = m := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        ‖a n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), B * m := sum_le_sum hp
    _ = _ := by rw [sum_const, hc, nsmul_eq_mul]; ring

theorem halasz_unsmoothing_error (a : ℕ → ℂ) {x B : ℝ} (hx : 0 < x)
    (m : ℕ) (hm : 0 < m)
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖(((x + m : ℝ) : ℂ) * halaszTriangularSum a (x + m) -
        (x : ℂ) * halaszTriangularSum a x) / (m : ℂ) -
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n‖ ≤ B * m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  rw [halasz_triangle_difference a hx m, add_div, mul_div_cancel_left₀ _ hmC, add_sub_cancel_left, norm_div, Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right (halasz_triangle_remainder a hx m hB) hmR.le).trans_eq
    (by field_simp)

end TwoPointCorrelations

end OAI
end U37_18

section U37_19
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_difference_set_count {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (W : Finset (Fin k → ℤ)) :
    (univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W)).card≤
      W.card*halaszRepresentationCount f 0 := by
  have hsub : univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W) ⊆
      W.biUnion (fun w => univ.filter (fun xy : ι×ι => f xy.1-f xy.2=w)) := by
    intro xy hxy
    exact mem_biUnion.mpr ⟨f xy.1-f xy.2,(mem_filter.mp hxy).2,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ w∈W,(univ.filter (fun xy : ι×ι => f xy.1-f xy.2=w)).card := card_biUnion_le
    _ = ∑ w∈W,halaszRepresentationCount f w := rfl
    _ ≤ ∑ _w∈W,halaszRepresentationCount f 0 :=
      sum_le_sum (fun w _ => halasz_zero_representation_dominates f w)
    _ = _ := by simp

lemma halasz_vinogradov_difference_count (s k M : ℕ) (W : Finset (Fin k → ℤ)) :
    (univ.filter (fun xy : (Fin s → Fin M)×(Fin s → Fin M) =>
      halaszVinogradovFrequency k xy.1-halaszVinogradovFrequency k xy.2∈W)).card≤
        W.card*halaszVinogradovCount s k M := by
  have h := halasz_difference_set_count (halaszVinogradovFrequency (s := s) (N := M) k) W
  rw [← halasz_fiber_energy_representation,halasz_frequency_energy] at h
  exact h

end TwoPointCorrelations

end OAI
end U37_19

section U37_20
namespace OAI

namespace TwoPointCorrelations

theorem halasz_distinct_moment {s k n N ℓ : ℕ} (hs : 0<s) (hk : 2≤k)
    (hn : n+2=s+k) (L : Fin ℓ → Fin (n+2)) (hL : Function.Injective L)
    (hN : (4*(ℓ:ℝ)^2)^2<(N:ℝ)) :
    halaszVinogradovCount (n+2) k N ≤
      2*halaszFiberEnergy (halaszGoodLongTuples (N := N) L) (halaszVinogradovFrequency k) := by
  have hp := halasz_long_collision_partition (k := k) (N := N) L hL
  have hpR : (halaszVinogradovCount (n+2) k N:ℝ) ≤
      2*((ℓ:ℝ)^2*(halaszRepeatedCount n k N:ℝ)) +
        (halaszFiberEnergy (halaszGoodLongTuples (N := N) L)
          (halaszVinogradovFrequency k):ℝ) := by exact_mod_cast hp
  have hn' : n=s+k-2 := by omega
  have hr : (halaszRepeatedCount n k N:ℝ) ≤ halaszCollisionMoment s k N := by
    rw [hn']
    exact halasz_repeated_count_bound hk N
  have hc : 0≤4*(ℓ:ℝ)^2 := by positivity
  have hsmall := halasz_collision_moment_small hs hk hc hN
  rw [← hn] at hsmall
  have hbad := mul_le_mul_of_nonneg_left hr hc
  have he : (halaszVinogradovCount (n+2) k N:ℝ) <
      2*(halaszFiberEnergy (halaszGoodLongTuples (N := N) L)
        (halaszVinogradovFrequency k):ℝ) := by
    nlinarith only [hpR,hsmall,hbad]
  exact_mod_cast he.le

end TwoPointCorrelations

end OAI
end U37_20

section U37_21
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem halasz_double_holder {ι : Type*} (B : Finset ι) (k M r s : ℕ)
    (hr : 1≤r) (hs : 1≤s) (α : ι → Fin k → AddCircle (1:ℝ)) :
    ∃ ε : ι → ℂ, (∀ b, ‖ε b‖=1) ∧
    ‖∑ b∈B,halaszVinogradovPolynomial k M (α b)‖^(2*r*s) ≤
      (B.card:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*
        (halaszVinogradovCount r k M:ℝ)*
          ∑ c∈(univ : Finset (Fin r → Fin M)).image (halaszVinogradovFrequency k),
            ‖∑ b∈B,ε b*halaszVinogradovCharacter c (α b)‖^(2*s) := by
  let P := fun b => halaszVinogradovPolynomial k M (α b)
  choose ε hεnorm hεeq using (fun b : ι => Complex.exists_norm_eq_mul_self ((P b)^r))
  refine ⟨ε,hεnorm,?_⟩
  let V := fun c : Fin k → ℤ => ∑ b∈B,ε b*halaszVinogradovCharacter c (α b)
  have hnonneg : 0≤∑ b∈B,‖P b‖^r := sum_nonneg (fun _ _ => by positivity)
  have hexpand : ((∑ b∈B,‖P b‖^r:ℝ):ℂ)=∑ x : Fin r → Fin M,
      V (halaszVinogradovFrequency k x) := by
    push_cast
    simp_rw [show ∀ b, ((‖P b‖:ℝ):ℂ)^r=ε b*(P b)^r from fun b => by
      simpa only [norm_pow,Complex.ofReal_pow] using hεeq b]
    dsimp only [P]
    simp_rw [halasz_vinogradov_power_expand,mul_sum]
    exact sum_comm
  have hnorm : (∑ b∈B,‖P b‖^r:ℝ)=
      ‖∑ x : Fin r → Fin M,V (halaszVinogradovFrequency k x)‖ := by
    have hh := congrArg norm hexpand
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnonneg] using hh
  have h1 := halasz_complex_sum_power B P hr
  have hp := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) r) h1 (2*s)
  rw [mul_pow,← pow_mul,← pow_mul,hnorm] at hp
  have h2 := halasz_fiber_holder (univ : Finset (Fin r → Fin M))
    (halaszVinogradovFrequency k) V hs
  rw [halasz_frequency_energy] at h2
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← pow_mul] at h2
  have hh := mul_le_mul_of_nonneg_left h2
    (pow_nonneg (Nat.cast_nonneg B.card) ((r-1)*(2*s)))
  have he : r*(2*s)=2*r*s := by ring
  rw [he] at hp
  have himage (d : DecidableEq (Fin k → ℤ)) :
      @Finset.image (Fin r → Fin M) (Fin k → ℤ) d (halaszVinogradovFrequency k) univ =
      @Finset.image (Fin r → Fin M) (Fin k → ℤ)
        (fun a b => Fintype.decidablePiFintype a b) (halaszVinogradovFrequency k) univ := by
    ext c
    simp only [mem_image]
  rw [himage] at hh
  exact hp.trans (by simpa only [V,mul_assoc] using hh)

end TwoPointCorrelations

end OAI
end U37_21

section U37_22
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def majorArcDivisorWindow {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (q : ℕ) (hq : 0 < q) (r : ℤ)
    (d : {d : ℕ // d ∈ q.divisors}) (v H : ℕ) : ℂ := by
  letI : NeZero (q/d.val) := ⟨(major_arc_divisor_quotient_pos hq d).ne'⟩
  exact F d.val * ∑ χ : DirichletCharacter ℂ (q/d.val),
    mrtAdditiveCharacterCoefficient (q/d.val) r χ *
      shortExponentialSum (dilationSequence d.val (mrtTypicalCoefficient J P (twistByCharacter F χ))) H 0 v

lemma major_arc_divisor_window {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (q : ℕ) (hq : 0 < q) (r : ℤ)
    (d : {d : ℕ // d ∈ q.divisors}) (v H : ℕ) :
    (∑ n ∈ Icc (v+1) (v+H), majorArcDivisorTerm J P F q hq r d n) =
      majorArcDivisorWindow J P F q hq r d v H := by
  let : NeZero (q/d.val) := ⟨(major_arc_divisor_quotient_pos hq d).ne'⟩
  unfold majorArcDivisorTerm majorArcDivisorWindow
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro χ _
  rw [shortExponentialSum_at_nat]
  simp [additiveCharacter,mul_sum]

lemma major_arc_divisor_window_average {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    (q : ℕ) (hq : 0 < q) (r : ℤ) (d : {d : ℕ // d ∈ q.divisors}) (X H : ℕ)
    (A : ℝ) (hA : 0 ≤ A)
    (hshort : ∀ χ : DirichletCharacter ℂ (q/d.val),
      (d.val:ℝ)*shortExponentialIntegral (mrtTypicalCoefficient J P (twistByCharacter F χ))
        (X/d.val+1) (H/d.val+1) 0  ≤  A/(d.val:ℝ)) :
    (∑ v ∈ range X, ‖majorArcDivisorWindow J P F q hq r d v H‖)  ≤
      Real.sqrt ((q/d.val:ℕ):ℝ)*(A/(d.val:ℝ)+X) := by
  let : NeZero (q/d.val) := ⟨(major_arc_divisor_quotient_pos hq d).ne'⟩
  have hd : 0 < d.val := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.property).1 hq
  have hb : ∀ v : ℕ, ‖majorArcDivisorWindow J P F q hq r d v H‖  ≤
      ∑ χ : DirichletCharacter ℂ (q/d.val), ‖mrtAdditiveCharacterCoefficient (q/d.val) r χ‖*
        ‖shortExponentialSum (dilationSequence d.val
          (mrtTypicalCoefficient J P (twistByCharacter F χ))) H 0 v‖ := by
    intro v
    unfold majorArcDivisorWindow
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hF d.val hd)).trans
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl (fun χ _ => norm_mul _ _))
  calc
    _  ≤  ∑ v ∈ range X, ∑ χ : DirichletCharacter ℂ (q/d.val),
        ‖mrtAdditiveCharacterCoefficient (q/d.val) r χ‖*
          ‖shortExponentialSum (dilationSequence d.val
            (mrtTypicalCoefficient J P (twistByCharacter F χ))) H 0 v‖ := sum_le_sum (fun v _ => hb v)
    _ = ∑ χ : DirichletCharacter ℂ (q/d.val), ‖mrtAdditiveCharacterCoefficient (q/d.val) r χ‖*
        (∑ v ∈ range X, ‖shortExponentialSum (dilationSequence d.val
          (mrtTypicalCoefficient J P (twistByCharacter F χ))) H 0 v‖) := by
      rw [sum_comm]
      simp only [mul_sum]
    _  ≤  ∑ χ : DirichletCharacter ℂ (q/d.val),
        ‖mrtAdditiveCharacterCoefficient (q/d.val) r χ‖*(A/(d.val:ℝ)+X) := by
      apply sum_le_sum
      intro χ _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (major_arc_dilation_average _
        (mrtTypicalCoefficient_oneBounded J P _ (hF.twistByCharacter χ)) d.val X H hd).trans
          (add_le_add (hshort χ) le_rfl)
    _ = (∑ χ : DirichletCharacter ℂ (q/d.val),
        ‖mrtAdditiveCharacterCoefficient (q/d.val) r χ‖)*(A/(d.val:ℝ)+X) := (sum_mul _ _ _).symm
    _  ≤  _ := mul_le_mul_of_nonneg_right (mrt_additive_character_l1 (q/d.val) r) (by positivity)

theorem major_arc_typical_rational_sharp {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hFm : ∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) (hF : OneBounded F)
    (q : ℕ) (hq : 0 < q) (r : ℤ) (X H : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (havoid : ∀ d ∈ q.divisors, mrtPrimeAvoids (J.biUnion P) d)
    (hshort : ∀ d : {d : ℕ // d ∈ q.divisors}, ∀ χ : DirichletCharacter ℂ (q/d.val),
      (d.val:ℝ)*shortExponentialIntegral (mrtTypicalCoefficient J P (twistByCharacter F χ))
        (X/d.val+1) (H/d.val+1) 0  ≤  A/(d.val:ℝ)) :
    shortExponentialIntegral (mrtTypicalCoefficient J P F) X H ((r:ℝ)/q)  ≤
      Real.sqrt (q:ℝ)*((1+Real.log q)*A+(q:ℝ)*X) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hw (v : ℕ) : shortExponentialSum (mrtTypicalCoefficient J P F) H ((r:ℝ)/q) v =
      ∑ d : {d : ℕ // d ∈ q.divisors}, majorArcDivisorWindow J P F q hq r d v H := by
    rw [shortExponentialSum_at_nat]
    have he (n : ℕ) (hn : n ∈ Icc (v+1) (v+H)) :=
      major_arc_divisor_expansion J P hP F hFm q hq r havoid n
        (show 0 < n by have := (mem_Icc.mp hn).1; omega)
    calc
      _ = ∑ n∈Icc (v+1) (v+H), ∑ d : {d : ℕ // d∈q.divisors},
          majorArcDivisorTerm J P F q hq r d n := sum_congr rfl he
      _ = ∑ d : {d : ℕ // d∈q.divisors}, ∑ n∈Icc (v+1) (v+H),
          majorArcDivisorTerm J P F q hq r d n := sum_comm
      _ = _ := sum_congr rfl (fun d _ => major_arc_divisor_window J P F q hq r d v H)
  rw [shortExponentialIntegral_eq_sum]
  calc
    _  ≤  ∑ v ∈ range X, ∑ d : {d : ℕ // d ∈ q.divisors}, ‖majorArcDivisorWindow J P F q hq r d v H‖ := by
      apply sum_le_sum
      intro v _
      rw [hw]
      exact norm_sum_le _ _
    _ = ∑ d : {d : ℕ // d ∈ q.divisors}, ∑ v ∈ range X, ‖majorArcDivisorWindow J P F q hq r d v H‖ := sum_comm
    _  ≤  ∑ d : {d : ℕ // d ∈ q.divisors}, Real.sqrt ((q/d.val:ℕ):ℝ)*(A/(d.val:ℝ)+X) :=
      sum_le_sum (fun d _ => major_arc_divisor_window_average J P F hF q hq r d X H A hA (hshort d))
    _ = ∑ d ∈ q.divisors, Real.sqrt ((q/d:ℕ):ℝ)*(A/(d:ℝ)+X) := by
      exact Finset.sum_coe_sort q.divisors (fun d : ℕ => Real.sqrt ((q/d:ℕ):ℝ)*(A/(d:ℝ)+(X:ℝ)))
    _  ≤  _ := major_arc_divisor_weighted q hq A X hA (Nat.cast_nonneg X)

end TwoPointCorrelations

end OAI
end U37_22

section U37_23
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_subdivision_shift_le {H h j : ℕ} (hj : j ∈ range (H/h)) :
    j*h ≤ H-h := by
  have hs : (j+1)*h ≤ H :=
    (Nat.mul_le_mul_right h (Nat.succ_le_of_lt (mem_range.mp hj))).trans
      (Nat.div_mul_le_self H h)
  rw [Nat.add_mul,one_mul] at hs
  omega

theorem mrt_short_integral_subdivision_sharp (F : ℕ → ℂ) (hF : OneBounded F)
    (X H h : ℕ) (hh : 0 < h) (hhH : h ≤ H) (α : ℝ) :
    shortExponentialIntegral F X H α ≤
      (H/h:ℕ)*shortExponentialIntegral F (X+H-h) h α+(X:ℝ)*h := by
  have hshift (j : ℕ) (hj : j ∈ range (H/h)) :
      (∑ v ∈ range X, ‖shortExponentialSum F h α (v+j*h:ℕ)‖) ≤
        ∑ v ∈ range (X+H-h), ‖shortExponentialSum F h α v‖ := by
    have hle := mrt_subdivision_shift_le hj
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
      rw [sum_add_distrib,sum_comm]
      simp
    _ ≤ (∑ _j ∈ range (H/h), ∑ v ∈ range (X+H-h),
        ‖shortExponentialSum F h α v‖)+(X:ℝ)*h := add_le_add (sum_le_sum hshift) le_rfl
    _ = _ := by simp

theorem mrt_arc_subdivision_integral_sharp (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) (hHX : H ≤ X) {W ε : ℝ}
    (hW : 2 ≤ W) (hH : W^(250:ℕ) ≤ (H:ℝ)) (hε : 0 ≤ ε) (α : ℝ)
    (hshort : shortExponentialIntegral F (X+H-mrtArcSubdivisionLength H W)
      (mrtArcSubdivisionLength H W) α ≤
      ε*(X+H-mrtArcSubdivisionLength H W:ℕ)*(mrtArcSubdivisionLength H W:ℝ)) :
    shortExponentialIntegral F X H α ≤
      (X:ℝ)*H*(2*ε+W^(-(1/4:ℝ))) := by
  let h := mrtArcSubdivisionLength H W
  have hh : 0 < h := (mrt_arc_subdivision_bounds hW hH).1
  have hhH : h ≤ H := (mrt_arc_subdivision_bounds hW hH).2.1
  have hW0 : (0:ℝ) < W := by linarith
  have hH0 : (0:ℝ)<H := (by positivity : (0:ℝ) < W ^ (250 : ℕ)).trans_le hH
  have hcount : (H/h:ℕ)*(h:ℝ) ≤ H := by
    exact_mod_cast Nat.div_mul_le_self H h
  have hX : (X+H-h:ℕ) ≤ (2:ℝ)*X := by
    exact_mod_cast (by omega : X+H-h ≤ 2*X)
  have hmain : (H/h:ℕ)*shortExponentialIntegral F (X+H-h) h α ≤
      2*ε*X*H := by
    calc
      _ ≤ (H/h:ℕ)*(ε*(X+H-h:ℕ)*(h:ℝ)) :=
        mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg _)
      _ = (ε*(X+H-h:ℕ))*((H/h:ℕ)*(h:ℝ)) := by ring
      _ ≤ (ε*((2:ℝ)*X))*(H:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX hε) hcount
          (by positivity) (by positivity)
      _ = _ := by ring
  have hrem : (X:ℝ)*h ≤ (X:ℝ)*H*W^(-(1/4:ℝ)) := by
    have hb := (div_le_iff₀ hH0).mp (mrt_arc_subdivision_remainder hW hH)
    simpa only [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg X)
  calc
    _ ≤ (H/h:ℕ)*shortExponentialIntegral F (X+H-h) h α+(X:ℝ)*h :=
      mrt_short_integral_subdivision_sharp F hF X H h hh hhH α
    _ ≤ 2*ε*X*H+(X:ℝ)*H*W^(-(1/4:ℝ)) := add_le_add hmain hrem
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U37_23
