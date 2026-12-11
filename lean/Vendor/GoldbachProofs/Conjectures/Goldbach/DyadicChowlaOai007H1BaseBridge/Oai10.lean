import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai01
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai08
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai09
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai10: 19 source units.
-/

namespace DyadicChowlaOai007

section MBoundsObservedDesignationWeights
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]

lemma filtered_power_product (S : Finset ι) (θ : ι → ℝ) (e : ι → ℕ) :
    (∏ i ∈ S, θ i ^ e i) = ∏ i, θ i ^ (if i ∈ S then e i else 0) := by
  calc
    _ = ∏ i, if i ∈ S then θ i ^ e i else 1 := by
      rw [← prod_filter]
      simp
    _ = _ := by
      apply prod_congr rfl
      intro i _
      split_ifs <;> simp

theorem observed_designation_reciprocal_factor (label : τ → ι) (lit : τ → Bool)
    (p : ι → ℝ) :
    (∏ t ∈ nonsingletonUnlitSlots label lit, (p (label t))⁻¹) *
      (∏ i ∈ (nonsingletonLitSlots label lit).image label, (p i)⁻¹) *
      (∏ i ∈ singletonLabels label, (p i)⁻¹) =
        (∏ i ∈ univ.image label, (p i)⁻¹) *
          ∏ i ∈ nonsingletonLabels label, (p i)⁻¹ ^
            extraReciprocalExponent (litOccurrences label lit i).card
              (unlitOccurrences label lit i).card := by
  rw [designated_weight_exponents (nonsingletonLitSlots label lit)
    (nonsingletonUnlitSlots label lit) label (fun i => (p i)⁻¹)]
  have hs : (∏ i ∈ singletonLabels label, (p i)⁻¹) =
      ∏ i, (p i)⁻¹ ^ (if i ∈ singletonLabels label then 1 else 0) := by
    simpa only [pow_one] using
      filtered_power_product (singletonLabels label) (fun i => (p i)⁻¹) (fun _ => 1)
  rw [hs, label_image_product univ label (fun i => (p i)⁻¹),
    filtered_power_product (nonsingletonLabels label) (fun i => (p i)⁻¹)
      (fun i => extraReciprocalExponent (litOccurrences label lit i).card
        (unlitOccurrences label lit i).card), ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add, ← pow_add]
  congr 1
  rw [nonsingleton_lit_fiber, nonsingleton_unlit_fiber]
  by_cases hn : i ∈ nonsingletonLabels label
  · have hc := (mem_filter.mp hn).2
    have hm := lit_unlit_count label lit i
    have hp := litReciprocalExponent_pos (litOccurrences label lit i).card
      (unlitOccurrences label lit i).card (by omega)
    have hns : i ∉ singletonLabels label := by
      simp only [singletonLabels, mem_filter, mem_univ, true_and]
      omega
    simp only [ite_eq_left hn, ite_eq_right hns, add_zero,
      extraReciprocalExponent]
    have hz : (univ.filter (fun t => label t = i)).card ≠ 0 := by
      change (labelOccurrences label i).card ≠ 0
      omega
    simp only [ite_eq_right hz]
    omega
  · have hc : (labelOccurrences label i).card < 2 := by
      simpa only [nonsingletonLabels, mem_filter, mem_univ, true_and, not_le] using hn
    simp only [ite_eq_right hn, card_empty, litReciprocalExponent, ↓reduceIte, add_zero, zero_add]
    by_cases hzero : (labelOccurrences label i).card = 0
    · have hns : i ∉ singletonLabels label := by
        simp [singletonLabels, hzero]
      simp only [ite_eq_right hns]
      change 0 = if (labelOccurrences label i).card = 0 then 0 else 1
      rw [ite_eq_left hzero]
    · have hone : (labelOccurrences label i).card = 1 := by omega
      have hss : i ∈ singletonLabels label := by simp [singletonLabels, hone]
      simp only [ite_eq_left hss]
      change 1 = if (labelOccurrences label i).card = 0 then 0 else 1
      rw [ite_eq_right hzero]

theorem observed_designation_reciprocal_bound (label : τ → ι) (lit : τ → Bool)
    (p : ι → ℝ) (H : ℝ) (hH : 0 < H) (hp : ∀ i, H ≤ p i) :
    (∏ t ∈ nonsingletonUnlitSlots label lit, (p (label t))⁻¹) *
      (∏ i ∈ (nonsingletonLitSlots label lit).image label, (p i)⁻¹) *
      (∏ i ∈ singletonLabels label, (p i)⁻¹) ≤
        (∏ i ∈ univ.image label, (p i)⁻¹) * H⁻¹ ^
          (∑ i ∈ nonsingletonLabels label,
            extraReciprocalExponent (litOccurrences label lit i).card
              (unlitOccurrences label lit i).card) := by
  rw [observed_designation_reciprocal_factor, ← prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left
  · apply prod_le_prod₀
    · intro i _
      exact pow_nonneg (inv_nonneg.mpr (hH.trans_le (hp i)).le) _
    · intro i _
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hH.trans_le (hp i)).le)
        (inv_anti₀ hH (hp i)) _
  · exact prod_nonneg (fun i _ => inv_nonneg.mpr (hH.trans_le (hp i)).le)

noncomputable def designationLit (U : Finset τ) (t : τ) : Bool := decide (t ∉ U)

lemma designationLit_unlit (label : τ → ι) (U : Finset τ)
    (hU : U ⊆ nonsingletonSlots label) :
    nonsingletonUnlitSlots label (designationLit U) = U := by
  ext t
  simp only [nonsingletonUnlitSlots, mem_filter, mem_univ, true_and, designationLit,
    decide_eq_false_iff_not, not_not]
  constructor
  · exact And.right
  · intro ht
    exact ⟨(mem_filter.mp (hU ht)).2, ht⟩

lemma designationLit_lit (label : τ → ι) (U : Finset τ) :
    nonsingletonLitSlots label (designationLit U) = nonsingletonSlots label \ U := by
  ext t
  simp [nonsingletonLitSlots, nonsingletonSlots, designationLit, and_comm]

theorem full_word_designated_reciprocal_bound (label : τ → ι) (U : Finset τ)
    (hU : U ⊆ nonsingletonSlots label) (p : ι → ℕ) (H : ℝ)
    (hH : 0 < H) (hp : ∀ i, H ≤ p i) :
    designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label ≤
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^
        (∑ i ∈ nonsingletonLabels label,
          extraReciprocalExponent (litOccurrences label (designationLit U) i).card
            (unlitOccurrences label (designationLit U) i).card) := by
  simpa only [designationLit_unlit label U hU, designationLit_lit, designatedReciprocal]
    using observed_designation_reciprocal_bound label (designationLit U)
      (fun i => (p i : ℝ)) H hH hp

end TwoPointCorrelations
end MBoundsObservedDesignationWeights

section MBoundsObservedReciprocalBound
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma designation_sdiff_decidable {τ : Type*} (d₁ d₂ : DecidableEq τ) (S U : Finset τ) :
    @SDiff.sdiff (Finset τ) (@Finset.instSDiff τ d₁) S U =
      @SDiff.sdiff (Finset τ) (@Finset.instSDiff τ d₂) S U := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  cases hd
  rfl

theorem full_word_designated_reciprocal_bound_on_support {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (label : τ → ι) (U : Finset τ) (hU : U ⊆ nonsingletonSlots label)
    (p : ι → ℕ) (H : ℝ) (hH : 0 < H)
    (hp : ∀ i ∈ nonsingletonLabels label, H ≤ p i) :
    designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label ≤
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^
        (∑ i ∈ nonsingletonLabels label,
          extraReciprocalExponent (litOccurrences label (designationLit U) i).card
            (unlitOccurrences label (designationLit U) i).card) := by
  have he : designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label =
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) *
        ∏ i ∈ nonsingletonLabels label, (p i : ℝ)⁻¹ ^
          extraReciprocalExponent (litOccurrences label (designationLit U) i).card
            (unlitOccurrences label (designationLit U) i).card := by
    simpa only [designationLit_unlit label U hU, designationLit_lit, designatedReciprocal] using
      observed_designation_reciprocal_factor label (designationLit U) (fun i => (p i : ℝ))
  rw [he, ← prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply prod_le_prod₀
  · intro i _
    positivity
  · intro i hi
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hH (hp i hi)) _

end TwoPointCorrelations
end MBoundsObservedReciprocalBound

section MBoundsWeightedFourierIntegration
namespace TwoPointCorrelations

open Finset MeasureTheory Filter
open scoped Classical

theorem finite_two_integrals {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (A B : ι → ℝ → ℂ) (hA : ∀ i ∈ S, Integrable (A i))
    (hB : ∀ i ∈ S, Integrable (B i)) :
    (∑ i ∈ S, c i * (∫ t, A i t) * (∫ s, B i s)) =
      ∫ t, ∫ s, ∑ i ∈ S, c i * A i t * B i s := by
  symm
  calc
    _ = ∫ t, ∑ i ∈ S, (c i * A i t) * (∫ s, B i s) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => by
        dsimp only
        rw [integral_finsetSum _ (fun i hi => (hB i hi).const_mul (c i * A i t))]
        apply sum_congr rfl
        intro i _
        exact integral_const_mul _ _)
    _ = ∑ i ∈ S, ∫ t, (c i * A i t) * (∫ s, B i s) := by
      exact integral_finsetSum _ (fun i hi =>
        ((hA i hi).const_mul (c i)).mul_const (∫ s, B i s))
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [integral_mul_const, integral_const_mul]

theorem norm_two_weighted_integrals (w₁ w₂ : ℝ → ℂ)
    (hw₁ : Integrable w₁) (hw₂ : Integrable w₂)
    (F : ℝ → ℝ → ℂ) (E : ℝ)
    (hF : ∀ t s, ‖F t s‖ ≤ E) :
    ‖∫ t, ∫ s, w₁ t * w₂ s * F t s‖ ≤
      E * (∫ t, ‖w₁ t‖) * (∫ s, ‖w₂ s‖) := by
  have hinner (t : ℝ) : ‖∫ s, w₁ t * w₂ s * F t s‖ ≤
      (‖w₁ t‖ * E) * (∫ s, ‖w₂ s‖) := by
    calc
      _ ≤ ∫ s, (‖w₁ t‖ * E) * ‖w₂ s‖ := by
        apply norm_integral_le_of_norm_le (hw₂.norm.const_mul (‖w₁ t‖ * E))
        exact Eventually.of_forall (fun s => by
          rw [norm_mul, norm_mul]
          calc
            _ ≤ ‖w₁ t‖ * ‖w₂ s‖ * E :=
              mul_le_mul_of_nonneg_left (hF t s) (by positivity)
            _ = _ := by ring)
      _ = _ := integral_const_mul _ _
  calc
    _ ≤ ∫ t, (‖w₁ t‖ * E) * (∫ s, ‖w₂ s‖) := by
      apply norm_integral_le_of_norm_le
        ((hw₁.norm.mul_const E).mul_const (∫ s, ‖w₂ s‖))
      exact Eventually.of_forall hinner
    _ = _ := by rw [integral_mul_const, integral_mul_const]; ring

end TwoPointCorrelations
end MBoundsWeightedFourierIntegration

section MBoundsFourierPrimeCutoff
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical FourierTransform

noncomputable def primeCutoffKernel (P : Finset ℕ) (μ σ t : ℝ) (n : ℕ) : ℂ :=
  additiveCharacter (-t * μ / σ) 1 * finitePrimePhase P (t / σ) n

lemma norm_primeCutoffKernel (P : Finset ℕ) (μ σ t : ℝ) (n : ℕ) :
    ‖primeCutoffKernel P μ σ t n‖ = 1 := by
  simp only [primeCutoffKernel, norm_mul, norm_additiveCharacter,
    norm_finitePrimePhase, one_mul]

lemma primeCutoffKernel_eq_exp (P : Finset ℕ) (μ σ t : ℝ) (n : ℕ) :
    primeCutoffKernel P μ σ t n =
      Complex.exp (((2 * Real.pi * t *
        (((finitePrimeDivisorCount P n : ℝ) - μ) / σ) : ℝ) : ℂ) * Complex.I) := by
  unfold primeCutoffKernel finitePrimePhase additiveCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma continuous_primeCutoffKernel (P : Finset ℕ) (μ σ : ℝ) (n : ℕ) :
    Continuous (fun t => primeCutoffKernel P μ σ t n) := by
  simp_rw [primeCutoffKernel_eq_exp]
  fun_prop

lemma integrable_weighted_primeCutoffKernel (P : Finset ℕ) (μ σ : ℝ) (n : ℕ)
    {w : ℝ → ℂ} (hw : Integrable w) :
    Integrable (fun t => w t * primeCutoffKernel P μ σ t n) := by
  exact hw.mul_bdd (continuous_primeCutoffKernel P μ σ n).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => (norm_primeCutoffKernel P μ σ t n).le))

noncomputable def primeCountCutoff (P : Finset ℕ) (μ σ : ℝ)
    (w : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ t, w t * primeCutoffKernel P μ σ t n

lemma primeCountCutoff_eq_fourierInv (P : Finset ℕ) (μ σ : ℝ)
    (w : ℝ → ℂ) (n : ℕ) :
    primeCountCutoff P μ σ w n =
      𝓕⁻ w (((finitePrimeDivisorCount P n : ℝ) - μ) / σ) := by
  rw [Real.fourierInv_eq']
  unfold primeCountCutoff
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by
    dsimp only
    rw [primeCutoffKernel_eq_exp]
    simp only [smul_eq_mul, Real.inner_apply, mul_assoc]
    exact mul_comm _ _)

theorem primeCountCutoff_fourier (P : Finset ℕ) (μ σ : ℝ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) (hi : Integrable φ)
    (hFourier : Integrable (𝓕 φ)) (n : ℕ) :
    primeCountCutoff P μ σ (𝓕 φ) n =
      φ (((finitePrimeDivisorCount P n : ℝ) - μ) / σ) := by
  rw [primeCountCutoff_eq_fourierInv, hφ.fourierInv_fourier_eq hi hFourier]

theorem primeCountCutoff_pair_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (n m : ι → ℕ) (P Q : Finset ℕ) (μ σ ν τ : ℝ) (w₁ w₂ : ℝ → ℂ)
    (hw₁ : Integrable w₁) (hw₂ : Integrable w₂) :
    (∑ i ∈ S, c i * primeCountCutoff P μ σ w₁ (n i) *
      primeCountCutoff Q ν τ w₂ (m i)) =
      ∫ t, ∫ s, ∑ i ∈ S,
        c i * (w₁ t * primeCutoffKernel P μ σ t (n i)) *
          (w₂ s * primeCutoffKernel Q ν τ s (m i)) := by
  exact finite_two_integrals S c
    (fun i t => w₁ t * primeCutoffKernel P μ σ t (n i))
    (fun i s => w₂ s * primeCutoffKernel Q ν τ s (m i))
    (fun i _ => integrable_weighted_primeCutoffKernel P μ σ (n i) hw₁)
    (fun i _ => integrable_weighted_primeCutoffKernel Q ν τ (m i) hw₂)

theorem primeCountCutoff_twisted_pair_sum {ι : Type*} (S : Finset ι)
    (c : ι → ℂ) (n m : ι → ℕ) (f g : ℕ → ℂ) (P Q : Finset ℕ)
    (μ σ ν τ : ℝ) (w₁ w₂ : ℝ → ℂ)
    (hw₁ : Integrable w₁) (hw₂ : Integrable w₂) :
    (∑ i ∈ S, (c i * f (n i) * g (m i)) * primeCountCutoff P μ σ w₁ (n i) *
      primeCountCutoff Q ν τ w₂ (m i)) =
      ∫ t, ∫ s, w₁ t * w₂ s *
        (additiveCharacter (-t * μ / σ) 1 * additiveCharacter (-s * ν / τ) 1 *
          ∑ i ∈ S, c i * twistByPrimePhase f P (t / σ) (n i) *
            twistByPrimePhase g Q (s / τ) (m i)) := by
  rw [primeCountCutoff_pair_sum S (fun i => c i * f (n i) * g (m i))
    n m P Q μ σ ν τ w₁ w₂ hw₁ hw₂]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  dsimp only
  simp only [primeCutoffKernel, twistByPrimePhase, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem norm_primeCountCutoff_pair_sum_le {ι : Type*} (S : Finset ι)
    (c : ι → ℂ) (n m : ι → ℕ) (f g : ℕ → ℂ) (P Q : Finset ℕ)
    (μ σ ν τ : ℝ) (w₁ w₂ : ℝ → ℂ)
    (hw₁ : Integrable w₁) (hw₂ : Integrable w₂) (E : ℝ)
    (hbound : ∀ t s, ‖∑ i ∈ S, c i * twistByPrimePhase f P (t / σ) (n i) *
      twistByPrimePhase g Q (s / τ) (m i)‖ ≤ E) :
    ‖∑ i ∈ S, (c i * f (n i) * g (m i)) * primeCountCutoff P μ σ w₁ (n i) *
      primeCountCutoff Q ν τ w₂ (m i)‖ ≤
        E * (∫ t, ‖w₁ t‖) * (∫ s, ‖w₂ s‖) := by
  rw [primeCountCutoff_twisted_pair_sum S c n m f g P Q μ σ ν τ w₁ w₂ hw₁ hw₂]
  apply norm_two_weighted_integrals w₁ w₂ hw₁ hw₂
  intro t s
  simpa only [norm_mul, norm_additiveCharacter, one_mul] using hbound t s

end TwoPointCorrelations
end MBoundsFourierPrimeCutoff

section MBoundsPrimeCountDilation
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma finitePrimeDivisorCount_mul_of_avoids (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (u n : ℕ) (hu : ∀ p ∈ P, ¬p ∣ u) :
    finitePrimeDivisorCount P (u * n) = finitePrimeDivisorCount P n := by
  unfold finitePrimeDivisorCount
  apply sum_congr rfl
  intro p hp
  simp only [(hP p hp).dvd_mul, hu p hp, false_or]

lemma finitePrimeDivisorCount_filter_mul (C : Finset ℕ)
    (hC : ∀ p ∈ C, Nat.Prime p) (u n : ℕ) :
    finitePrimeDivisorCount (C.filter (fun p => ¬p ∣ u)) (u * n) =
      finitePrimeDivisorCount (C.filter (fun p => ¬p ∣ u)) n := by
  apply finitePrimeDivisorCount_mul_of_avoids
  · intro p hp
    exact hC p (mem_filter.mp hp).1
  · intro p hp
    exact (mem_filter.mp hp).2

lemma finitePrimeDivisorCount_same_core_factors (C : Finset ℕ)
    (hC : ∀ p ∈ C, Nat.Prime p) (d u n : ℕ)
    (hcore : ∀ p ∈ C, p ∣ d ↔ p ∣ u) :
    finitePrimeDivisorCount (C.filter (fun p => ¬p ∣ d)) (u * n) =
      finitePrimeDivisorCount (C.filter (fun p => ¬p ∣ u)) n := by
  have heq : C.filter (fun p => ¬p ∣ d) = C.filter (fun p => ¬p ∣ u) := by
    ext p
    by_cases hp : p ∈ C
    · simp only [mem_filter, hp, true_and, hcore p hp]
    · simp only [mem_filter, hp, false_and]
  rw [heq, finitePrimeDivisorCount_filter_mul C hC u n]

lemma primeCountCutoff_same_core_factors (C : Finset ℕ)
    (hC : ∀ p ∈ C, Nat.Prime p) (d u n : ℕ)
    (hcore : ∀ p ∈ C, p ∣ d ↔ p ∣ u) (μ σ : ℝ) (w : ℝ → ℂ) :
    primeCountCutoff (C.filter (fun p => ¬p ∣ d)) μ σ w (u * n) =
      primeCountCutoff (C.filter (fun p => ¬p ∣ u)) μ σ w n := by
  rw [primeCountCutoff_eq_fourierInv, primeCountCutoff_eq_fourierInv,
    finitePrimeDivisorCount_same_core_factors C hC d u n hcore]

end TwoPointCorrelations
end MBoundsPrimeCountDilation

section MBoundsWeightedMatrixTest
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma weighted_matrix_test_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℂ) (g R : V → ℝ) (hg : ∀ i, 0 < g i)
    (v : EuclideanSpace ℂ V) (hv : ∀ i, ‖v i‖ ≤ g i)
    (hrow : ∀ i, v i ≠ 0 → ∑ j, ‖A i j‖ * g j / g i ≤ R i) :
    ‖inner ℂ v (matrixOperator A v)‖ ≤
      ∑ i, if v i = 0 then 0 else R i * (g i) ^ 2 := by
  rw [PiLp.inner_apply]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  by_cases hi : v i = 0
  · simp [hi]
  · rw [ite_eq_right hi]
    calc
      ‖inner ℂ (v i) (matrixOperator A v i)‖ ≤ ‖v i‖ * ‖matrixOperator A v i‖ :=
        norm_inner_le_norm _ _
      _ ≤ g i * (∑ j, ‖A i j‖ * g j) := by
        apply mul_le_mul (hv i) _ (norm_nonneg _) (hg i).le
        rw [matrixOperator_apply]
        apply (norm_sum_le _ _).trans
        exact sum_le_sum (fun j _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _))
      _ = (∑ j, ‖A i j‖ * g j / g i) * (g i) ^ 2 := by
        rw [← sum_div]
        field_simp [(hg i).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)

lemma weighted_matrix_test_uniform {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℂ) (g : V → ℝ) (R G : ℝ)
    (hg : ∀ i, 0 < g i) (hR : 0 ≤ R) (hGnonneg : 0 ≤ G)
    (v : EuclideanSpace ℂ V) (hv : ∀ i, ‖v i‖ ≤ g i)
    (hrow : ∀ i, v i ≠ 0 → ∑ j, ‖A i j‖ * g j / g i ≤ R)
    (hG : ∀ i, v i ≠ 0 → (g i) ^ 2 ≤ G) :
    ‖inner ℂ v (matrixOperator A v)‖ ≤ Fintype.card V * R * G := by
  apply (weighted_matrix_test_le A g (fun _ => R) hg v hv hrow).trans
  calc
    (∑ i, if v i = 0 then 0 else R * (g i) ^ 2) ≤ ∑ _i : V, R * G := by
      apply sum_le_sum
      intro i _
      by_cases hi : v i = 0
      · rw [ite_eq_left hi]
        exact mul_nonneg hR hGnonneg
      · rw [ite_eq_right hi]
        exact mul_le_mul_of_nonneg_left (hG i hi) hR
    _ = _ := by simp; ring

end TwoPointCorrelations
end MBoundsWeightedMatrixTest

section MBoundsWeightedRoughFourier
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped ComplexConjugate Classical

noncomputable def weightedRoughFourier (Z : Finset ℕ) (c : ℕ → ℂ) (h : ℕ) :
    AddCircle (1 : ℝ) → ℂ :=
  fourierPolynomial Z (fun z => (h : ℤ) * z) (fun z => c z / (z : ℂ))

lemma rough_coefficient_norm_le (Z : Finset ℕ) (c : ℕ → ℂ) (D : ℝ)
    (hD : 0 < D) (hZ : ∀ z ∈ Z, D ≤ (z : ℝ)) (hc : ∀ z ∈ Z, ‖c z‖ ≤ 1)
    (z : ℕ) (hz : z ∈ Z) : ‖c z / (z : ℂ)‖ ≤ D⁻¹ := by
  rw [norm_div, Complex.norm_natCast]
  calc
    _ ≤ 1 / (z : ℝ) := div_le_div_of_nonneg_right (hc z hz) (Nat.cast_nonneg _)
    _ ≤ _ := by simpa only [one_div] using inv_anti₀ hD (hZ z hz)

theorem norm_weightedRoughFourier_le (Z : Finset ℕ) (c : ℕ → ℂ) (h : ℕ)
    (D : ℝ) (hD : 0 < D) (hZ : ∀ z ∈ Z, D ≤ (z : ℝ))
    (hc : ∀ z ∈ Z, ‖c z‖ ≤ 1) (θ : AddCircle (1 : ℝ)) :
    ‖weightedRoughFourier Z c h θ‖ ≤ Z.card / D := by
  apply (norm_fourierPolynomial_le Z _ _ θ).trans
  calc
    _ ≤ ∑ _z ∈ Z, D⁻¹ := sum_le_sum (rough_coefficient_norm_le Z c D hD hZ hc)
    _ = _ := by simp [div_eq_mul_inv]

theorem weightedRoughFourier_fourth_le (Z : Finset ℕ) (c : ℕ → ℂ) (h : ℕ)
    (hh : 0 < h) (D : ℝ) (hD : 0 < D) (hZ : ∀ z ∈ Z, D ≤ (z : ℝ))
    (hc : ∀ z ∈ Z, ‖c z‖ ≤ 1) :
    (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
      (additiveQuadruples Z).card * (D⁻¹) ^ 4 := by
  have hrel (q : (ℕ × ℕ) × (ℕ × ℕ)) :
      (h : ℤ) * q.1.1 + (h : ℤ) * q.1.2 =
        (h : ℤ) * q.2.1 + (h : ℤ) * q.2.2 ↔
      q.1.1 + q.1.2 = q.2.1 + q.2.2 := by
    rw [← mul_add, ← mul_add,
      mul_right_inj' (show (h : ℤ) ≠ 0 by exact_mod_cast hh.ne')]
    exact_mod_cast Iff.rfl
  rw [weightedRoughFourier, integral_norm_fourierPolynomial_fourth]
  simp_rw [hrel]
  rw [← sum_filter]
  calc
    _ ≤ ∑ _q ∈ additiveQuadruples Z, (D⁻¹) ^ 4 := by
      apply sum_le_sum
      intro q hq
      have hm := mem_additiveQuadruples hq
      have h₁ := rough_coefficient_norm_le Z c D hD hZ hc q.1.1 hm.1
      have h₂ := rough_coefficient_norm_le Z c D hD hZ hc q.1.2 hm.2.1
      have h₃ := rough_coefficient_norm_le Z c D hD hZ hc q.2.1 hm.2.2.1
      have h₄ := rough_coefficient_norm_le Z c D hD hZ hc q.2.2 hm.2.2.2.1
      calc
        _ ≤ ‖c q.1.1 / (q.1.1 : ℂ) * (c q.1.2 / (q.1.2 : ℂ)) *
            conj (c q.2.1 / (q.2.1 : ℂ) * (c q.2.2 / (q.2.2 : ℂ)))‖ :=
          Complex.re_le_norm _
        _ ≤ D⁻¹ * D⁻¹ * (D⁻¹ * D⁻¹) := by
          simp only [Complex.norm_conj, norm_mul]
          gcongr
        _ = _ := by ring
    _ = _ := by simp

theorem weightedRoughFourier_bounds_of_sieve (P Z : Finset ℕ) (c : ℕ → ℂ)
    (D h : ℕ) [NeZero D] (hh : 0 < h) (A B : ℝ)
    (hZ : ∀ z ∈ Z, D ≤ z ∧ z < D + D ∧ avoidsPrimeSet P z)
    (hc : ∀ z ∈ Z, ‖c z‖ ≤ 1)
    (h₁ : (uniformFiniteLaw (Fin D)).probability
      (fun j => avoidsPrimeSet P (D + j.val)) ≤ A)
    (h₄ : (uniformFiniteLaw (Fin D × Fin D × Fin D)).probability
      (fun j => fourFormsAvoidPrimeSet P
        (D + j.1.val, D + j.2.1.val, D + j.2.2.val)) ≤ B) :
    (∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ A) ∧
      (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤ B / D := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hzr (z : ℕ) (hz : z ∈ Z) : (D : ℝ) ≤ z := by exact_mod_cast (hZ z hz).1
  have hcard : (Z.card : ℝ) ≤ (D : ℝ) * A := by
    calc
      _ ≤ ((roughIntervalSamples P D D).card : ℝ) := by
        exact_mod_cast rough_subset_card_le P Z D D hZ
      _ = _ := roughIntervalSamples_probability P D D
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hD.le
  have hquad : ((additiveQuadruples Z).card : ℝ) ≤ (D : ℝ) ^ 3 * B := by
    calc
      _ ≤ ((roughCubeSamples P (D, D, D) D).card : ℝ) := by
        exact_mod_cast rough_additiveQuadruples_card_le P Z D D hZ
      _ = _ := roughCubeSamples_probability P (D, D, D) D
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)
  constructor
  · intro θ
    apply (norm_weightedRoughFourier_le Z c h (D : ℝ) hD hzr hc θ).trans
    exact (div_le_iff₀ hD).mpr (by nlinarith only [hcard])
  · calc
      _ ≤ ((additiveQuadruples Z).card : ℝ) * ((D : ℝ)⁻¹) ^ 4 :=
        weightedRoughFourier_fourth_le Z c h hh (D : ℝ) hD hzr hc
      _ ≤ ((D : ℝ) ^ 3 * B) * ((D : ℝ)⁻¹) ^ 4 :=
        mul_le_mul_of_nonneg_right hquad (by positivity)
      _ = _ := by field_simp

end TwoPointCorrelations
end MBoundsWeightedRoughFourier

section MBoundsQualitativeRoughFourier
namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

lemma rpow_neg_hundred_le_qualitative_rate (B : ℝ) (hB : 1 ≤ B)
    (hlog : 1 ≤ Real.log B) (k : ℕ) (hk : k ≤ 100) :
    B ^ (-100 : ℝ) ≤ (Real.log B / B ^ (9999 / 10000 : ℝ)) ^ k := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hA : 0 < B ^ (9999 / 10000 : ℝ) := Real.rpow_pos_of_pos hBp _
  have hAB : B ^ (9999 / 10000 : ℝ) ≤ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB
      (show (9999 / 10000 : ℝ) ≤ 1 by norm_num)
  have hi : B⁻¹ ≤ Real.log B / B ^ (9999 / 10000 : ℝ) := by
    calc
      _ ≤ (B ^ (9999 / 10000 : ℝ))⁻¹ := inv_anti₀ hA hAB
      _ ≤ _ := by
        change (B ^ (9999 / 10000 : ℝ))⁻¹ ≤
          Real.log B * (B ^ (9999 / 10000 : ℝ))⁻¹
        nlinarith only [hlog, inv_pos.mpr hA]
  calc
    _ ≤ B ^ (-(k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hB (by
      have hk' : (k : ℝ) ≤ 100 := by exact_mod_cast hk
      linarith only [hk'])
    _ = (B⁻¹) ^ k := by
      rw [show -(k : ℝ) = (-1 : ℝ) * k by ring,
        Real.rpow_mul_natCast hBp.le, Real.rpow_neg_one]
    _ ≤ _ := pow_le_pow_left₀ (inv_nonneg.mpr hBp.le) hi k

theorem PrimeReciprocalInput.qualitative_rough_fourier (hM : PrimeReciprocalInput) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (D h : ℕ), (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ D → 0 < h →
      ∀ (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      (∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤
        U * (Real.log B / B ^ (9999 / 10000 : ℝ))) ∧
      (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
        V / (D : ℝ) * (Real.log B / B ^ (9999 / 10000 : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hprime⟩ := hM.qualitative_scale
  let U := Real.exp C * 100300 + 2
  let V := Real.exp (4 * C + 6) * 100300 ^ 4 + 2
  refine ⟨U, V, by dsimp [U]; positivity, by dsimp [V]; positivity, ?_⟩
  filter_upwards [hprime, eventually_qualitativeSieveParameters,
    eventually_ge_atTop (Real.exp 1)] with B hp hpar hB
  intro D h hD hh Z c hZ hc
  have hB₁ : 1 ≤ B := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hB
  have hBp : 0 < B := zero_lt_one.trans_le hB₁
  have hDp : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  let : NeZero D := ⟨by exact_mod_cast hDp.ne'⟩
  let P := qualitativeSievePrimes B
  let X := qualitativeSieveLogCutoff B
  let Y := Real.exp X
  let r := qualitativeSieveHalfOrder B
  let q := Real.log B / B ^ (9999 / 10000 : ℝ)
  have hX : 0 < X := zero_lt_one.trans_le hpar.cutoff_one
  have hY : 0 ≤ Y := (Real.exp_pos _).le
  have hP (p : ℕ) (hp : p ∈ P) : Nat.Prime p := sievePrimesUpTo_prime Y p hp
  have hmax (p : ℕ) (hp : p ∈ P) : (p : ℝ) ≤ Y := sievePrimesUpTo_le Y hY p hp
  have hcard : (P.card : ℝ) ≤ Y := sievePrimesUpTo_card_le Y hY
  have hlo : Real.log X - C ≤ ∑ p ∈ P, 1 / (p : ℝ) := by
    have ht := (abs_le.mp hp.1).1
    change -C ≤ (∑ p ∈ P, 1 / (p : ℝ)) - Real.log X at ht
    linarith only [ht]
  have hup : (∑ p ∈ P, 1 / (p : ℝ)) ≤ 5 * Real.log B := by
    have ht := hp.2
    change (∑ p ∈ P, 1 / (p : ℝ)) ≤ (5 / 4 : ℝ) * Real.log B at ht
    linarith [hpar.log_one]
  have he₁ := qualitative_sieve_boundary_cost B hpar hBp 1 Y P.card D
    zero_le_one (by norm_num) hY (Nat.cast_nonneg _) hcard le_rfl hD
  have he₃ := qualitative_sieve_boundary_cost B hpar hBp 3 Y P.card D
    (by norm_num) le_rfl hY (Nat.cast_nonneg _) hcard le_rfl hD
  have hprob₁ := rough_interval_probability_cutoff P hP D D r B C X Y hB₁ hX hY
    hmax hlo hup hpar.nextOrder_large
  have hprob₄ := rough_cube_probability_cutoff P hP (D, D, D) D r B C X Y hB₁ hX hY
    hmax hlo hp.2 hpar.nextOrder_large
  have hsmall₁ : B ^ (-100 : ℝ) ≤ q := by
    simpa only [pow_one] using rpow_neg_hundred_le_qualitative_rate B hB₁ hpar.log_one 1 (by norm_num)
  have hsmall₄ : B ^ (-100 : ℝ) ≤ q ^ 4 :=
    rpow_neg_hundred_le_qualitative_rate B hB₁ hpar.log_one 4 (by norm_num)
  have hinv : 1 / X ≤ 100300 * q := by
    calc
      _ ≤ 100300 * Real.log B / B ^ (9999 / 10000 : ℝ) := hpar.inverse_cutoff
      _ = _ := by dsimp [q]; ring
  have hmain₁ : Real.exp C / X ≤ (Real.exp C * 100300) * q := by
    convert mul_le_mul_of_nonneg_left hinv (Real.exp_pos C).le using 1 <;> ring
  have hmain₄ : Real.exp (4 * C + 6) / X ^ 4 ≤
      (Real.exp (4 * C + 6) * 100300 ^ 4) * q ^ 4 := by
    have ht := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1 / X) hinv 4) (Real.exp_pos (4 * C + 6)).le
    convert ht using 1 <;> ring
  have hzsmall : ∀ z ∈ Z, D ≤ z ∧ z < D + D ∧ avoidsPrimeSet P z := by
    intro z hz
    exact ⟨(hZ z hz).1, (hZ z hz).2.1,
      (hZ z hz).2.2.qualitativeSieve hBp⟩
  have hb := weightedRoughFourier_bounds_of_sieve P Z c D h hh (U * q) (V * q ^ 4)
    hzsmall hc (hprob₁.trans (by dsimp [U]; nlinarith only [hmain₁, he₁, hsmall₁]))
    (hprob₄.trans (by dsimp [V]; nlinarith only [hmain₄, he₃, hsmall₄]))
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  ring

end TwoPointCorrelations
end MBoundsQualitativeRoughFourier

section MBoundsWeightedRows
namespace TwoPointCorrelations

open Finset

variable {ι δ : Type*} [Fintype ι] [Fintype δ]

lemma weighted_row_square (B : ι → ι → ℝ) (g a : ι → ℝ) (c : ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hg : ∀ i, 0 < g i)
    (hrow : ∀ i, ∑ j, B i j * g j / g i ≤ c * a i)
    (v : ι → ℝ) (i : ι) :
    (∑ j, B i j * v j) ^ 2 ≤
      (c * a i) * ∑ j, B i j * g i / g j * (v j) ^ 2 := by
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun j => B i j * g j / g i)
    (g := fun j => B i j * g i / g j * (v j) ^ 2)
    (r := fun j => B i j * v j)
    (fun j _ => div_nonneg (mul_nonneg (hB i j) (hg j).le) (hg i).le)
    (fun j _ => mul_nonneg (div_nonneg (mul_nonneg (hB i j) (hg i).le) (hg j).le) (sq_nonneg _))
    (fun j _ => le_of_eq (by field_simp [(hg i).ne', (hg j).ne']))
  exact hcs.trans (mul_le_mul_of_nonneg_right (hrow i)
    (sum_nonneg (fun j _ => mul_nonneg
      (div_nonneg (mul_nonneg (hB i j) (hg i).le) (hg j).le) (sq_nonneg _))))

lemma weighted_column_bound (B : ι → ι → ℝ) (g a : ι → ℝ) (c : ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hsymm : ∀ i j, B i j = B j i)
    (hlevel : ∀ i j, B i j ≠ 0 → a i = a j)
    (hrow : ∀ i, ∑ j, B i j * g j / g i ≤ c * a i) (j : ι) :
    ∑ i, a i * B i j * g i / g j ≤ c * (a j) ^ 2 := by
  have heq : (∑ i, a i * B i j * g i / g j) =
      a j * ∑ i, B j i * g i / g j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hij : B i j = 0
    · simp [hij, ← hsymm i j]
    · rw [hlevel i j hij, hsymm i j]
      ring
  rw [heq]
  calc
    _ ≤ a j * (c * a j) := mul_le_mul_of_nonneg_left (hrow j) (ha j)
    _ = _ := by ring

theorem weighted_kernel_localized_square (B : ι → ι → ℝ)
    (g a : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hB : ∀ i j, 0 ≤ B i j) (hg : ∀ i, 0 < g i) (ha : ∀ i, 0 ≤ a i)
    (hsymm : ∀ i j, B i j = B j i)
    (hlevel : ∀ i j, B i j ≠ 0 → a i = a j)
    (hrow : ∀ i, ∑ j, B i j * g j / g i ≤ c * a i)
    (v : ι → ℝ) :
    ∑ i, (∑ j, B i j * v j) ^ 2 ≤ c ^ 2 * ∑ i, (a i) ^ 2 * (v i) ^ 2 := by
  calc
    _ ≤ ∑ i, (c * a i) * ∑ j, B i j * g i / g j * (v j) ^ 2 :=
      sum_le_sum (fun i _ => weighted_row_square B g a c hB hg hrow v i)
    _ = c * ∑ j, (∑ i, a i * B i j * g i / g j) * (v j) ^ 2 := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ c * ∑ j, (c * (a j) ^ 2) * (v j) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right
        (weighted_column_bound B g a c ha hsymm hlevel hrow j) (sq_nonneg _)
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro j _
      ring

theorem weighted_matrix_localized_square (A : ι → ι → ℂ)
    (g a : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ i, 0 < g i) (ha : ∀ i, 0 ≤ a i)
    (hsymm : ∀ i j, ‖A i j‖ = ‖A j i‖)
    (hlevel : ∀ i j, A i j ≠ 0 → a i = a j)
    (hrow : ∀ i, ∑ j, ‖A i j‖ * g j / g i ≤ c * a i)
    (v : ι → ℂ) :
    ∑ i, ‖∑ j, A i j * v j‖ ^ 2 ≤ c ^ 2 * ∑ i, (a i) ^ 2 * ‖v i‖ ^ 2 := by
  apply le_trans _ (weighted_kernel_localized_square (fun i j => ‖A i j‖) g a c hc
    (fun i j => norm_nonneg _) hg ha hsymm
    (fun i j hij => hlevel i j (fun hz => hij (by simp [hz]))) hrow (fun i => ‖v i‖))
  apply sum_le_sum
  intro i _
  apply (sq_le_sq₀ (norm_nonneg _)
    (sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr
  simpa only [norm_mul] using norm_sum_le univ (fun j => A i j * v j)

theorem localized_square_sum (A : δ → ι → ι → ℂ) (a : δ → ι → ℝ)
    (c M : ℝ) (v : ι → ℂ)
    (hlocal : ∀ d, ∑ i, ‖∑ j, A d i j * v j‖ ^ 2 ≤
      c ^ 2 * ∑ i, (a d i) ^ 2 * ‖v i‖ ^ 2)
    (hdegree : ∀ i, v i ≠ 0 → ∑ d, (a d i) ^ 2 ≤ M) :
    ∑ d, ∑ i, ‖∑ j, A d i j * v j‖ ^ 2 ≤ c ^ 2 * M * ∑ i, ‖v i‖ ^ 2 := by
  calc
    _ ≤ ∑ d, c ^ 2 * ∑ i, (a d i) ^ 2 * ‖v i‖ ^ 2 := sum_le_sum (fun d _ => hlocal d)
    _ = c ^ 2 * ∑ i, (∑ d, (a d i) ^ 2) * ‖v i‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
      simp only [sum_mul]
    _ ≤ c ^ 2 * ∑ i, M * ‖v i‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum
      intro i _
      by_cases hi : v i = 0
      · simp [hi]
      · exact mul_le_mul_of_nonneg_right (hdegree i hi) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, mul_assoc]

theorem weighted_operator_norm_le
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (A : ι → ι → ℂ) (hT : ∀ v i, T v i = ∑ j, A i j * v j)
    (g a : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ i, 0 < g i) (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hsymm : ∀ i j, ‖A i j‖ = ‖A j i‖)
    (hlevel : ∀ i j, A i j ≠ 0 → a i = a j)
    (hrow : ∀ i, ∑ j, ‖A i j‖ * g j / g i ≤ c * a i) : ‖T‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  have hlocal := weighted_matrix_localized_square A g a c hc hg ha hsymm hlevel hrow
    (fun i => v i)
  have hsum : (∑ i, (a i) ^ 2 * ‖v i‖ ^ 2) ≤ ∑ i, ‖v i‖ ^ 2 := by
    apply sum_le_sum
    intro i _
    have hi : (a i) ^ 2 ≤ 1 := by nlinarith [ha i, ha1 i]
    exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans_eq (one_mul _)
  have hs : ‖T v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa only [hT] using hlocal.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  have hn : 0 ≤ c * ‖v‖ := mul_nonneg hc (norm_nonneg _)
  nlinarith [norm_nonneg (T v)]

end TwoPointCorrelations
end MBoundsWeightedRows

section MBoundsIntegerEdges
namespace TwoPointCorrelations

open Finset

noncomputable def centeredTuple (P : Finset ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ P, ((if (p : ℤ) ∣ n then 1 else 0) - (p : ℝ)⁻¹)

lemma centeredTuple_add (P : Finset ℕ) (n t : ℤ)
    (ht : ∀ p ∈ P, (p : ℤ) ∣ t) : centeredTuple P (n + t) = centeredTuple P n := by
  unfold centeredTuple
  apply prod_congr rfl
  intro p hp
  simp only [dvd_add_left (ht p hp)]

lemma centeredTuple_abs (P : Finset ℕ) (n : ℤ) :
    |centeredTuple P n| =
      ∏ p ∈ P, centerMagnitude (p : ℝ)⁻¹ (decide ((p : ℤ) ∣ n)) := by
  simp [centeredTuple, abs_prod, centerMagnitude]

noncomputable def paddingDensity (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ) : ℝ := by
  classical
  exact (∑ q ∈ Q, if eligible q ∧ (q : ℤ) ∣ n then u q else 0) / (g n) ^ 2

noncomputable def integerEdgeKeep (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ) : Prop :=
  paddingDensity Q u eligible g n ≤ K / L ∧ extra n

noncomputable def directedIntegerEdge (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ) : ℝ := by
  classical
  exact if q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
      integerEdgeKeep Q u eligible g L K extra n ∧
      integerEdgeKeep Q u eligible g L K extra m
    then L * u q * center n / (g n * g m) else 0

noncomputable def integerEdgeMatrix {ι : Type*} [Fintype ι]
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d : ℕ) (i j : ι) : ℝ :=
  ∑ q ∈ Q, (directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j) +
    directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i))

lemma integerEdgeMatrix_symmetric {ι : Type*} [Fintype ι]
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d : ℕ) (i j : ι) :
    integerEdgeMatrix site Q u eligible g center L K extra h d i j =
      integerEdgeMatrix site Q u eligible g center L K extra h d j i := by
  simp only [integerEdgeMatrix, add_comm]

lemma sum_indicator_site_le {ι : Type*} [Fintype ι]
    (site : ι → ℤ) (hinj : Function.Injective site) (n : ℤ)
    (C : ℝ) (hC : 0 ≤ C) : (∑ i, if site i = n then C else 0) ≤ C := by
  classical
  by_cases hex : ∃ i, site i = n
  · obtain ⟨i, hi⟩ := hex
    have heq (j : ι) : site j = n ↔ j = i := by
      constructor
      · intro hj
        exact hinj (hj.trans hi.symm)
      · rintro rfl
        exact hi
    simp [heq]
  · have hn (i : ι) : site i ≠ n := fun hi => hex ⟨i, hi⟩
    simpa [hn] using hC

lemma padding_dvd_along_edge (h q d : ℕ) (n m : ℤ)
    (hm : m = n + (h * q * d : ℕ)) : (q : ℤ) ∣ m ↔ (q : ℤ) ∣ n := by
  rw [hm]
  apply dvd_add_left
  norm_cast
  exact dvd_mul_of_dvd_left (dvd_mul_left q h) d

noncomputable def retainedPaddingAtom (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (q : ℕ) : ℝ := by
  classical
  exact if eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n
    then L * u q / (g n) ^ 2 else 0

lemma retainedPaddingAtom_nonneg (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (q : ℕ) (hL : 0 ≤ L) (hu : 0 ≤ u q) :
    0 ≤ retainedPaddingAtom Q u eligible g L K extra n q := by
  unfold retainedPaddingAtom
  split_ifs
  · exact div_nonneg (mul_nonneg hL hu) (sq_nonneg _)
  · exact le_rfl

lemma retainedPaddingAtom_sum_le (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (hL : 0 < L) (hK : 0 ≤ K) :
    ∑ q ∈ Q, retainedPaddingAtom Q u eligible g L K extra n q ≤ K := by
  classical
  by_cases hk : integerEdgeKeep Q u eligible g L K extra n
  · have heq : (∑ q ∈ Q, retainedPaddingAtom Q u eligible g L K extra n q) =
        L * paddingDensity Q u eligible g n := by
      simp only [retainedPaddingAtom, paddingDensity]
      rw [← mul_div_assoc, mul_sum, sum_div]
      apply sum_congr rfl
      intro q _
      by_cases hq : eligible q ∧ (q : ℤ) ∣ n
      · simp [hq.1, hq.2, hk]
      · simp only [show ¬(eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n) from
          fun hh => hq ⟨hh.1, hh.2.1⟩, hq, ite_false, mul_zero, zero_div]
    rw [heq]
    calc
      _ ≤ L * (K / L) := mul_le_mul_of_nonneg_left hk.1 hL.le
      _ = K := by field_simp
  · simpa [retainedPaddingAtom, hk] using hK

lemma centeredTuple_padding_periodic (P : Finset ℕ) (h d : ℕ)
    (hd : ∀ p ∈ P, p ∣ d) (q : ℕ) (n : ℤ) :
    centeredTuple P (n + (h * q * d : ℕ)) = centeredTuple P n := by
  apply centeredTuple_add
  intro p hp
  exact_mod_cast dvd_mul_of_dvd_right (hd p hp) (h * q)

lemma centeredTuple_abs_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℤ) :
    |centeredTuple P n| ≤ 1 := by
  rw [centeredTuple_abs]
  apply prod_le_one₀
  · intro p _
    exact centerMagnitude_nonneg _ _
  · intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_lt.le
    apply centerMagnitude_le_one
    · positivity
    · exact (inv_le_one₀ (by positivity)).mpr hp1

end TwoPointCorrelations
end MBoundsIntegerEdges

section MBoundsIntegerEdgeRows
namespace TwoPointCorrelations

open Finset

variable (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
  (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)

lemma directedIntegerEdge_forward_bound
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (q : ℕ) (hq : q ∈ Q) (n m : ℤ) :
    |directedIntegerEdge Q u eligible g center L K extra h d q n m| * g m / g n ≤
      if m = n + (h * q * d : ℕ) then
        |center n| * retainedPaddingAtom Q u eligible g L K extra n q else 0 := by
  classical
  unfold directedIntegerEdge
  by_cases he : q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
      integerEdgeKeep Q u eligible g L K extra n ∧ integerEdgeKeep Q u eligible g L K extra m
  · rw [ite_eq_left he]
    have hkeep : eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n :=
      ⟨he.2.2.1, he.2.2.2.1, he.2.2.2.2.1⟩
    rw [ite_eq_left he.2.1, retainedPaddingAtom, ite_eq_left hkeep]
    simp only [abs_div, abs_mul, abs_of_nonneg hL, abs_of_nonneg (hu q hq),
      abs_of_pos (hg n), abs_of_pos (hg m)]
    apply le_of_eq
    field_simp [(hg n).ne', (hg m).ne']
  · rw [ite_eq_right he, abs_zero, zero_mul, zero_div]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (retainedPaddingAtom_nonneg Q u eligible g L K extra n q hL (hu q hq))
    · exact le_rfl

lemma directedIntegerEdge_backward_bound
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (q : ℕ) (hq : q ∈ Q) (n m : ℤ) :
    |directedIntegerEdge Q u eligible g center L K extra h d q m n| * g m / g n ≤
      if m = n - (h * q * d : ℕ) then
        |center n| * retainedPaddingAtom Q u eligible g L K extra n q else 0 := by
  classical
  unfold directedIntegerEdge
  by_cases he : q ∈ Q ∧ n = m + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ m ∧
      integerEdgeKeep Q u eligible g L K extra m ∧ integerEdgeKeep Q u eligible g L K extra n
  · rw [ite_eq_left he]
    have hm : m = n - (h * q * d : ℕ) := by omega
    have hdiv : (q : ℤ) ∣ n := (padding_dvd_along_edge h q d m n he.2.1).mpr he.2.2.2.1
    have hkeep : eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n :=
      ⟨he.2.2.1, hdiv, he.2.2.2.2.2⟩
    have hc : center m = center n := by rw [he.2.1, hperiod q hq m]
    rw [ite_eq_left hm, retainedPaddingAtom, ite_eq_left hkeep, hc]
    simp only [abs_div, abs_mul, abs_of_nonneg hL, abs_of_nonneg (hu q hq),
      abs_of_pos (hg n), abs_of_pos (hg m)]
    apply le_of_eq
    field_simp [(hg n).ne', (hg m).ne']
  · rw [ite_eq_right he, abs_zero, zero_mul, zero_div]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (retainedPaddingAtom_nonneg Q u eligible g L K extra n q hL (hu q hq))
    · exact le_rfl

lemma directedIntegerEdge_forward_row
    {ι : Type*} [Fintype ι] (site : ι → ℤ) (hinj : Function.Injective site)
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (q : ℕ) (hq : q ∈ Q) (i : ι) :
    (∑ j, |directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| *
      g (site j) / g (site i)) ≤
      |center (site i)| * retainedPaddingAtom Q u eligible g L K extra (site i) q := by
  apply le_trans (sum_le_sum (fun j _ =>
    directedIntegerEdge_forward_bound Q u eligible g center L K extra h d hL hu hg q hq _ _))
  exact sum_indicator_site_le site hinj _ _ (mul_nonneg (abs_nonneg _)
    (retainedPaddingAtom_nonneg Q u eligible g L K extra _ q hL (hu q hq)))

lemma directedIntegerEdge_backward_row
    {ι : Type*} [Fintype ι] (site : ι → ℤ) (hinj : Function.Injective site)
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (q : ℕ) (hq : q ∈ Q) (i : ι) :
    (∑ j, |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)| *
      g (site j) / g (site i)) ≤
      |center (site i)| * retainedPaddingAtom Q u eligible g L K extra (site i) q := by
  apply le_trans (sum_le_sum (fun j _ =>
    directedIntegerEdge_backward_bound Q u eligible g center L K extra h d hL hu hg hperiod q hq _ _))
  exact sum_indicator_site_le site hinj _ _ (mul_nonneg (abs_nonneg _)
    (retainedPaddingAtom_nonneg Q u eligible g L K extra _ q hL (hu q hq)))

theorem integerEdgeMatrix_weighted_row
    {ι : Type*} [Fintype ι] (site : ι → ℤ) (hinj : Function.Injective site)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (i : ι) :
    ∑ j, |integerEdgeMatrix site Q u eligible g center L K extra h d i j| *
      g (site j) / g (site i) ≤ 2 * K * |center (site i)| := by
  have habs (j : ι) : |integerEdgeMatrix site Q u eligible g center L K extra h d i j| ≤
      ∑ q ∈ Q, (|directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| +
        |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)|) := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun q _ => abs_add_le _ _)
  calc
    _ ≤ ∑ j, (∑ q ∈ Q, (|directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| +
        |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)|)) *
        g (site j) / g (site i) := by
      apply sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (habs j) (hg _).le) (hg _).le
    _ = ∑ q ∈ Q, ∑ j, (|directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| +
        |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)|) *
        g (site j) / g (site i) := by
      simp only [sum_mul, sum_div]
      rw [sum_comm]
    _ = ∑ q ∈ Q,
        ((∑ j, |directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| * g (site j) / g (site i)) +
          ∑ j, |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)| * g (site j) / g (site i)) := by
      simp only [add_mul, add_div, sum_add_distrib]
    _ ≤ ∑ q ∈ Q, 2 * |center (site i)| * retainedPaddingAtom Q u eligible g L K extra (site i) q := by
      apply sum_le_sum
      intro q hq
      have hf := directedIntegerEdge_forward_row Q u eligible g center L K extra h d site hinj hL.le hu hg q hq i
      have hb := directedIntegerEdge_backward_row Q u eligible g center L K extra h d site hinj hL.le hu hg hperiod q hq i
      exact (add_le_add hf hb).trans_eq (by ring)
    _ = 2 * |center (site i)| * (∑ q ∈ Q, retainedPaddingAtom Q u eligible g L K extra (site i) q) :=
      (mul_sum ..).symm
    _ ≤ 2 * |center (site i)| * K := mul_le_mul_of_nonneg_left
      (retainedPaddingAtom_sum_le Q u eligible g L K extra _ hL hK) (by positivity)
    _ = _ := by ring

lemma integerEdgeMatrix_center_invariant
    {ι : Type*} [Fintype ι] (site : ι → ℤ)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (i j : ι)
    (hA : integerEdgeMatrix site Q u eligible g center L K extra h d i j ≠ 0) :
    center (site i) = center (site j) := by
  classical
  by_contra hc
  apply hA
  unfold integerEdgeMatrix
  apply sum_eq_zero
  intro q hq
  have hf : directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j) = 0 := by
    unfold directedIntegerEdge
    split_ifs with he
    · exact False.elim (hc (by rw [he.2.1, hperiod q hq (site i)]))
    · rfl
  have hb : directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i) = 0 := by
    unfold directedIntegerEdge
    split_ifs with he
    · exact False.elim (hc (by rw [he.2.1, hperiod q hq (site j)]))
    · rfl
  simp only [hf, hb, add_zero]

end TwoPointCorrelations
end MBoundsIntegerEdgeRows

section MBoundsIntegerEdgeOperators
namespace TwoPointCorrelations

open Finset

variable {ι : Type*} [Fintype ι]

theorem integerEdgeMatrix_localized_square
    (site : ι → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (v : ι → ℂ) :
    (∑ i, ‖∑ j, (integerEdgeMatrix site Q u eligible g center L K extra h d i j : ℂ) * v j‖ ^ 2) ≤
      4 * K ^ 2 * ∑ i, |center (site i)| ^ 2 * ‖v i‖ ^ 2 := by
  have hbound := weighted_matrix_localized_square
    (fun i j => (integerEdgeMatrix site Q u eligible g center L K extra h d i j : ℂ))
    (fun i => g (site i)) (fun i => |center (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _)
    (fun i j => by rw [integerEdgeMatrix_symmetric site Q u eligible g center L K extra h d i j])
    (fun i j hij => congrArg abs (integerEdgeMatrix_center_invariant Q u eligible g center L K extra h d
      site hperiod i j (fun hz => hij (by simp [hz]))))
    (fun i => by simpa only [Complex.norm_real, Real.norm_eq_abs] using
      integerEdgeMatrix_weighted_row Q u eligible g center L K extra h d site hinj hL hK hu hg hperiod i) v
  convert hbound using 1
  ring

theorem centeredIntegerEdge_operator_norm_le
    (site : ι → ℤ) (hinj : Function.Injective site)
    (Q P : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hP : ∀ p ∈ P, p.Prime) (hd : ∀ p ∈ P, p ∣ d)
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hT : ∀ v i, T v i = ∑ j,
      (integerEdgeMatrix site Q u eligible g (centeredTuple P) L K extra h d i j : ℂ) * v j) :
    ‖T‖ ≤ 2 * K := by
  have hperiod : ∀ q ∈ Q, ∀ n, centeredTuple P (n + (h * q * d : ℕ)) = centeredTuple P n :=
    fun q _ n => centeredTuple_padding_periodic P h d hd q n
  apply weighted_operator_norm_le T
    (fun i j => (integerEdgeMatrix site Q u eligible g (centeredTuple P) L K extra h d i j : ℂ))
    hT (fun i => g (site i)) (fun i => |centeredTuple P (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _) (fun i => centeredTuple_abs_le_one P hP _)
  · intro i j
    rw [integerEdgeMatrix_symmetric site Q u eligible g (centeredTuple P) L K extra h d i j]
  · intro i j hij
    exact congrArg abs (integerEdgeMatrix_center_invariant Q u eligible g (centeredTuple P) L K extra h d
      site hperiod i j (fun hz => hij (by simp [hz])))
  · intro i
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      integerEdgeMatrix_weighted_row Q u eligible g (centeredTuple P) L K extra h d
        site hinj hL hK hu hg hperiod i

end TwoPointCorrelations
end MBoundsIntegerEdgeOperators

section MBoundsIntegerLiouville
namespace TwoPointCorrelations

open scoped Classical

noncomputable def integerLiouville (n : ℤ) : ℂ := liouville n.toNat

lemma liouville_norm_le_one (n : ℕ) : ‖liouville n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [liouville]
  · exact liouville_oneBounded n (Nat.pos_of_ne_zero hn)

lemma integerLiouville_norm_le_one (n : ℤ) : ‖integerLiouville n‖ ≤ 1 :=
  liouville_norm_le_one _

lemma integerLiouville_natCast (n : ℕ) : integerLiouville n = liouville n := by
  simp [integerLiouville]

lemma star_integerLiouville (n : ℤ) : star (integerLiouville n) = integerLiouville n := by
  simp [integerLiouville, liouville]

lemma directedEdge_liouville_test (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ)
    (hg : ∀ z, g z ≠ 0) :
    star ((g n : ℂ) * integerLiouville n) *
        (directedIntegerEdge Q u eligible g center L K extra h d q n m : ℂ) *
        ((g m : ℂ) * integerLiouville m) =
      if q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
        integerEdgeKeep Q u eligible g L K extra n ∧
        integerEdgeKeep Q u eligible g L K extra m then
          (L * u q * center n : ℝ) * integerLiouville n * integerLiouville m else 0 := by
  unfold directedIntegerEdge
  split_ifs with he
  · simp only [star_mul, Complex.star_def, Complex.conj_ofReal, star_integerLiouville,
      Complex.ofReal_div, Complex.ofReal_mul]
    have hn : (g n : ℂ) ≠ 0 := by exact_mod_cast hg n
    have hm : (g m : ℂ) ≠ 0 := by exact_mod_cast hg m
    field_simp
  · simp

end TwoPointCorrelations
end MBoundsIntegerLiouville

section MBoundsMaskedRows
namespace TwoPointCorrelations

open Finset

variable {ι : Type*} [Fintype ι]

noncomputable def maskMatrix (gate : ι → ι → Prop) (A : ι → ι → ℂ) (i j : ι) : ℂ := by
  classical
  exact if gate i j then A i j else 0

omit [Fintype ι] in
lemma maskMatrix_norm_le (gate : ι → ι → Prop) (A : ι → ι → ℂ) (i j : ι) :
    ‖maskMatrix gate A i j‖ ≤ ‖A i j‖ := by
  classical
  unfold maskMatrix
  split_ifs
  · exact le_rfl
  · simp

omit [Fintype ι] in
lemma maskMatrix_norm_symmetric (gate : ι → ι → Prop) (A : ι → ι → ℂ)
    (hgate : ∀ i j, gate i j ↔ gate j i)
    (hA : ∀ i j, ‖A i j‖ = ‖A j i‖) (i j : ι) :
    ‖maskMatrix gate A i j‖ = ‖maskMatrix gate A j i‖ := by
  classical
  simp only [maskMatrix, hgate i j]
  split_ifs
  · exact hA i j
  · rfl

omit [Fintype ι] in
lemma maskMatrix_level (gate : ι → ι → Prop) (A : ι → ι → ℂ) (a : ι → ℝ)
    (hlevel : ∀ i j, A i j ≠ 0 → a i = a j) (i j : ι)
    (hij : maskMatrix gate A i j ≠ 0) : a i = a j := by
  classical
  apply hlevel i j
  intro hz
  exact hij (by simp [maskMatrix, hz])

lemma maskMatrix_weighted_row (gate : ι → ι → Prop) (A : ι → ι → ℂ)
    (g a : ι → ℝ) (c : ℝ) (hg : ∀ i, 0 < g i)
    (hrow : ∀ i, ∑ j, ‖A i j‖ * g j / g i ≤ c * a i) (i : ι) :
    ∑ j, ‖maskMatrix gate A i j‖ * g j / g i ≤ c * a i := by
  apply le_trans _ (hrow i)
  apply sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (maskMatrix_norm_le gate A i j) (hg j).le) (hg i).le

end TwoPointCorrelations
end MBoundsMaskedRows

section MBoundsMaskedIntegerEdges
namespace TwoPointCorrelations

open Finset

variable {ι : Type*} [Fintype ι]

noncomputable def maskedIntegerEdgeMatrix
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : ι → ι → Prop) : ι → ι → ℂ :=
  maskMatrix gate (fun i j => (integerEdgeMatrix site Q u eligible g center L K extra h d i j : ℂ))

lemma maskedIntegerEdgeMatrix_symmetric
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : ι → ι → Prop) (hgate : ∀ i j, gate i j ↔ gate j i) (i j : ι) :
    maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate i j =
      star (maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate j i) := by
  classical
  simp only [maskedIntegerEdgeMatrix, maskMatrix, hgate i j]
  split_ifs
  · simp only [Complex.star_def, Complex.conj_ofReal]
    rw [integerEdgeMatrix_symmetric site Q u eligible g center L K extra h d i j]
  · simp

lemma maskedIntegerEdgeMatrix_weighted_row
    (site : ι → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : ι → ι → Prop)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n) (i : ι) :
    ∑ j, ‖maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate i j‖ *
      g (site j) / g (site i) ≤ 2 * K * |center (site i)| := by
  apply maskMatrix_weighted_row gate _ (fun i => g (site i)) (fun i => |center (site i)|)
    (2 * K) (fun i => hg _)
  intro k
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    integerEdgeMatrix_weighted_row Q u eligible g center L K extra h d site hinj hL hK hu hg hperiod k

lemma maskedIntegerEdgeMatrix_level
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : ι → ι → Prop)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n) (i j : ι)
    (hij : maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate i j ≠ 0) :
    |center (site i)| = |center (site j)| := by
  apply maskMatrix_level gate _ (fun i => |center (site i)|) _ i j hij
  intro k m hkm
  exact congrArg abs (integerEdgeMatrix_center_invariant Q u eligible g center L K extra h d
    site hperiod k m (fun hz => hkm (by simp [hz])))

theorem maskedIntegerEdgeMatrix_localized_square
    (site : ι → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : ι → ι → Prop) (hgate : ∀ i j, gate i j ↔ gate j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (v : ι → ℂ) :
    (∑ i, ‖∑ j, maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate i j * v j‖ ^ 2) ≤
      4 * K ^ 2 * ∑ i, |center (site i)| ^ 2 * ‖v i‖ ^ 2 := by
  have hs := weighted_matrix_localized_square
    (maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate)
    (fun i => g (site i)) (fun i => |center (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _)
    (fun i j => by rw [maskedIntegerEdgeMatrix_symmetric site Q u eligible g center L K extra h d gate hgate i j, norm_star])
    (maskedIntegerEdgeMatrix_level site Q u eligible g center L K extra h d gate hperiod)
    (maskedIntegerEdgeMatrix_weighted_row site hinj Q u eligible g center L K extra h d gate hL hK hu hg hperiod) v
  convert hs using 1
  ring

end TwoPointCorrelations
end MBoundsMaskedIntegerEdges

section MBoundsMatrixMomentNorm
namespace TwoPointCorrelations

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma real_matrix_row_square (A : Matrix V V ℝ) (v : V → ℂ) (i : V) :
    ‖∑ j, (A i j : ℂ) * v j‖ ^ 2 ≤
      (∑ j, (A i j) ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
  have htri : ‖∑ j, (A i j : ℂ) * v j‖ ≤ ∑ j, |A i j| * ‖v j‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_sum_le univ (fun j => (A i j : ℂ) * v j)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun j => |A i j|) (fun j => ‖v j‖)
  have hsq := (sq_le_sq₀ (norm_nonneg _)
    (sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)))).mpr htri
  exact hsq.trans (by simpa only [sq_abs] using hcs)

theorem real_matrix_operator_norm_le (A : Matrix V V ℝ) :
    ‖matrixOperator (fun i j => (A i j : ℂ))‖ ≤ Real.sqrt (matrixFrobeniusSq A) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hsum : ‖matrixOperator (fun i j => (A i j : ℂ)) v‖ ^ 2 ≤
      matrixFrobeniusSq A * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [matrixOperator_apply]
    calc
      _ ≤ ∑ i, (∑ j, (A i j) ^ 2) * ∑ j, ‖v j‖ ^ 2 :=
        sum_le_sum (fun i _ => real_matrix_row_square A (fun j => v j) i)
      _ = _ := by rw [← sum_mul]; rfl
  have hroot := Real.sq_sqrt (matrixFrobeniusSq_nonneg A)
  have hn := norm_nonneg (matrixOperator (fun i j => (A i j : ℂ)) v)
  have hprod : 0 ≤ Real.sqrt (matrixFrobeniusSq A) * ‖v‖ := by positivity
  nlinarith

lemma matrixOperator_mul (A B : Matrix V V ℂ) :
    matrixOperator (A * B) = matrixOperator A * matrixOperator B := by
  ext v i
  change (∑ j, (A * B) i j * v j) =
    ∑ j, A i j * (∑ k, B j k * v k)
  simp only [Matrix.mul_apply]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

lemma matrixOperator_one : matrixOperator (1 : Matrix V V ℂ) = 1 := by
  ext v i
  change (∑ j, (1 : Matrix V V ℂ) i j * v j) = v i
  simp [Matrix.one_apply]

lemma matrixOperator_pow (A : Matrix V V ℂ) (k : ℕ) :
    matrixOperator (A ^ k) = matrixOperator A ^ k := by
  induction k with
  | zero => simp only [pow_zero, matrixOperator_one]
  | succ k ih => rw [pow_succ, matrixOperator_mul, ih, pow_succ]

def complexifyMatrix (A : Matrix V V ℝ) : Matrix V V ℂ := A.map Complex.ofReal

omit [DecidableEq V] in
lemma real_matrix_cast_mul (A B : Matrix V V ℝ) :
    complexifyMatrix (A * B) = complexifyMatrix A * complexifyMatrix B := by
  ext i j
  change ((∑ x, A i x * B x j : ℝ) : ℂ) = ∑ x, (A i x : ℂ) * (B x j : ℂ)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]

lemma real_matrix_cast_pow (A : Matrix V V ℝ) (k : ℕ) :
    complexifyMatrix (A ^ k) = complexifyMatrix A ^ k := by
  induction k with
  | zero =>
      ext i j
      change (((1 : Matrix V V ℝ) i j : ℝ) : ℂ) = (1 : Matrix V V ℂ) i j
      simp only [Matrix.one_apply]
      split_ifs <;> simp
  | succ k ih => rw [pow_succ, real_matrix_cast_mul, ih, pow_succ]

theorem real_matrix_operator_power_norm_le (A : Matrix V V ℝ) (k : ℕ) :
    ‖matrixOperator (fun i j => (A i j : ℂ)) ^ k‖ ≤
      Real.sqrt (matrixFrobeniusSq (A ^ k)) := by
  have hpow := matrixOperator_pow (complexifyMatrix A) k
  have hcast := congrArg matrixOperator (real_matrix_cast_pow A k)
  calc
    _ = ‖matrixOperator (fun i j => ((A ^ k) i j : ℂ))‖ :=
      congrArg norm (hpow.symm.trans hcast.symm)
    _ ≤ _ := real_matrix_operator_norm_le (A ^ k)

end TwoPointCorrelations
end MBoundsMatrixMomentNorm

section MBoundsMatrixSpectralTail
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def realMatrixSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : ℝ :=
  (spectralRadius ℂ (matrixOperator (fun i j => (A i j : ℂ)))).toReal

lemma real_matrix_spectral_power_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (k : ℕ) (hk : 0 < k) :
    realMatrixSpectralRadius A ^ (2 * k) ≤ matrixFrobeniusSq (A ^ k) := by
  let T := matrixOperator (fun i j => (A i j : ℂ))
  have hp := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) T k (by omega)).trans
    (spectralRadius_le_nnnorm (𝕜 := ℂ) (T ^ k))
  have hr : realMatrixSpectralRadius A ^ k ≤ ‖T ^ k‖ := by
    have ht := ENNReal.toReal_mono (by exact ENNReal.coe_ne_top) hp
    simpa only [realMatrixSpectralRadius, ENNReal.toReal_pow, ENNReal.coe_toReal,
      coe_nnnorm] using ht
  have hm := hr.trans (real_matrix_operator_power_norm_le A k)
  have hnonneg : 0 ≤ realMatrixSpectralRadius A ^ k := pow_nonneg ENNReal.toReal_nonneg _
  have hs := (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mpr hm
  rw [Real.sq_sqrt (matrixFrobeniusSq_nonneg _)] at hs
  simpa only [Nat.mul_comm 2 k, pow_mul] using hs

theorem FiniteLaw.matrix_spectral_tail {V Ω : Type*}
    [Fintype V] [DecidableEq V] [Fintype Ω]
    (μ : FiniteLaw Ω) (A : Ω → Matrix V V ℝ) (k : ℕ) (hk : 0 < k)
    (B : ℝ) (hB : 0 < B)
    (hmoment : μ.average (fun x => matrixFrobeniusSq (A x ^ k)) ≤ B ^ (2 * k)) :
    μ.probability (fun x => Real.exp 1 * B < realMatrixSpectralRadius (A x)) ≤
      Real.exp (-(2 * k : ℕ)) := by
  have hden : 0 < (Real.exp 1 * B) ^ (2 * k) := pow_pos (mul_pos (Real.exp_pos _) hB) _
  calc
    _ ≤ μ.average (fun x => matrixFrobeniusSq (A x ^ k) / (Real.exp 1 * B) ^ (2 * k)) := by
      apply μ.average_mono
      intro x
      by_cases hx : Real.exp 1 * B < realMatrixSpectralRadius (A x)
      · rw [ite_eq_left hx]
        apply (one_le_div hden).mpr
        exact (pow_le_pow_left₀ (by positivity) hx.le _).trans
          (real_matrix_spectral_power_le (A x) k hk)
      · rw [ite_eq_right hx]
        exact div_nonneg (matrixFrobeniusSq_nonneg _) hden.le
    _ = μ.average (fun x => matrixFrobeniusSq (A x ^ k)) / (Real.exp 1 * B) ^ (2 * k) := by
      simp only [div_eq_mul_inv, μ.average_mul_const]
    _ ≤ B ^ (2 * k) / (Real.exp 1 * B) ^ (2 * k) :=
      div_le_div_of_nonneg_right hmoment hden.le
    _ = ((Real.exp 1) ^ (2 * k))⁻¹ := by
      rw [mul_pow]
      field_simp
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      simp

lemma trace_moment_add_one_le (B : ℝ) (hB : 1 ≤ B) (n : ℕ) (hn : 0 < n) :
    B ^ n + 1 ≤ (2 * B) ^ n := by
  have hb : 1 ≤ B ^ n := one_le_pow₀ hB
  have ht : (2 : ℝ) ≤ 2 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ]
    nlinarith [(one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2 ^ m)]
  rw [mul_pow]
  nlinarith

theorem FiniteLaw.matrix_spectral_tail_add_one {V Ω : Type*}
    [Fintype V] [DecidableEq V] [Fintype Ω]
    (μ : FiniteLaw Ω) (A : Ω → Matrix V V ℝ) (k : ℕ) (hk : 0 < k)
    (B : ℝ) (hB : 1 ≤ B)
    (hmoment : μ.average (fun x => matrixFrobeniusSq (A x ^ k)) ≤ B ^ (2 * k) + 1) :
    μ.probability (fun x => Real.exp 1 * (2 * B) < realMatrixSpectralRadius (A x)) ≤
      Real.exp (-(2 * k : ℕ)) := by
  exact μ.matrix_spectral_tail A k hk (2 * B) (by linarith)
    (hmoment.trans (trace_moment_add_one_le B hB (2 * k) (by omega)))

end TwoPointCorrelations
end MBoundsMatrixSpectralTail

section MBoundsPrimeFamilyWeights
namespace TwoPointCorrelations

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : α → Type*} [∀ i, Fintype (P i)]

noncomputable def familyCenter (value : (i : α) → P i → ℕ)
    (offset : (i : α) → P i → ℤ) (x : (i : α) → P i) (n : ℤ) : ℝ :=
  ∏ i, ((if (value i (x i) : ℤ) ∣ offset i (x i) + n then 1 else 0) - (value i (x i) : ℝ)⁻¹)

noncomputable def familyTuple (value : (i : α) → P i → ℕ) (x : (i : α) → P i) : ℕ :=
  ∏ i, value i (x i)

omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma familyCenter_abs (value : (i : α) → P i → ℕ)
    (offset : (i : α) → P i → ℤ) (x : (i : α) → P i) (n : ℤ) :
    |familyCenter value offset x n| =
      ∏ i, centerMagnitude (value i (x i) : ℝ)⁻¹ (decide ((value i (x i) : ℤ) ∣ offset i (x i) + n)) := by
  simp [familyCenter, abs_prod, centerMagnitude]

omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma familyCenter_abs_le_one (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime)
    (offset : (i : α) → P i → ℤ) (x : (i : α) → P i) (n : ℤ) :
    |familyCenter value offset x n| ≤ 1 := by
  rw [familyCenter_abs]
  apply prod_le_one₀
  · intro i _
    exact centerMagnitude_nonneg _ _
  · intro i _
    have hp : (1 : ℝ) ≤ value i (x i) := by exact_mod_cast (hprime i (x i)).one_lt.le
    exact centerMagnitude_le_one _ _ (by positivity) ((inv_le_one₀ (by positivity)).mpr hp)

omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma familyCenter_padding_periodic (value : (i : α) → P i → ℕ)
    (offset : (i : α) → P i → ℤ) (x : (i : α) → P i) (h q : ℕ) (n : ℤ) :
    familyCenter value offset x (n + (h * q * familyTuple value x : ℕ)) =
      familyCenter value offset x n := by
  unfold familyCenter
  apply prod_congr rfl
  intro i _
  have hdiv : value i (x i) ∣ h * q * familyTuple value x :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => value i (x i)) (mem_univ i)) (h * q)
  have hdivInt : (value i (x i) : ℤ) ∣ (h * q * familyTuple value x : ℕ) := by exact_mod_cast hdiv
  simp only [← add_assoc, dvd_add_left hdivInt]

theorem familyCenter_square_sum_le (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime)
    (offset : (i : α) → P i → ℤ) (n : ℤ) (W : ℝ)
    (hV : ∀ i, ∑ p, (value i p : ℝ)⁻¹ ≤ 2 * W)
    (hdegree : (∑ i, ∑ p : P i, if (value i p : ℤ) ∣ offset i p + n then (1 : ℝ) else 0) ≤
      6 * W * Fintype.card α) :
    (∑ x : (i : α) → P i, |familyCenter value offset x n| ^ 2) ≤
      (8 * W) ^ Fintype.card α := by
  simp only [familyCenter_abs]
  apply squared_center_products_le (fun i p => (value i p : ℝ)⁻¹)
    (fun i p => decide ((value i p : ℤ) ∣ offset i p + n)) W
  · intro i p
    positivity
  · intro i p
    have hp : (1 : ℝ) ≤ value i p := by exact_mod_cast (hprime i p).one_lt.le
    exact (inv_le_one₀ (by positivity)).mpr hp
  · exact hV
  · simpa using hdegree

omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma familyTuple_primeFactors (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime) (x : (i : α) → P i)
    (hinj : Function.Injective (fun i => value i (x i))) :
    (familyTuple value x).primeFactors = univ.image (fun i => value i (x i)) := by
  classical
  have hprod : (∏ p ∈ univ.image (fun i => value i (x i)), p) = familyTuple value x := by
    rw [prod_image]
    · rfl
    · exact fun i _ j _ hij => hinj hij
  rw [← hprod]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact hprime i (x i)

omit [DecidableEq α] [∀ i, Fintype (P i)] in

lemma familyCenter_zero_eq_centeredTuple (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime) (x : (i : α) → P i)
    (hinj : Function.Injective (fun i => value i (x i))) (n : ℤ) :
    familyCenter value (fun _ _ => 0) x n = centeredTuple (familyTuple value x).primeFactors n := by
  classical
  rw [familyTuple_primeFactors value hprime x hinj, centeredTuple, prod_image]
  · simp only [familyCenter, zero_add]
  · exact fun i _ j _ hij => hinj hij

end TwoPointCorrelations
end MBoundsPrimeFamilyWeights

section MBoundsPrimeFamilyGraph
namespace TwoPointCorrelations

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
  {P : α → Type*} [∀ i, Fintype (P i)]

noncomputable def primeFamilyGraphOperator
    (value : (i : α) → P i → ℕ) (offset : (i : α) → P i → ℤ)
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ι → ι → Prop) (x : (i : α) → P i) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  matrixOperator (maskedIntegerEdgeMatrix site Q u (eligible (familyTuple value x))
    g (familyCenter value offset x) L K (extra (familyTuple value x)) h
    (familyTuple value x) (gate (familyTuple value x)))

omit [DecidableEq α] [∀ i, Fintype (P i)] in
theorem primeFamilyGraphOperator_selfAdjoint
    (value : (i : α) → P i → ℕ) (offset : (i : α) → P i → ℤ)
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ι → ι → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (x : (i : α) → P i) :
    IsSelfAdjoint (primeFamilyGraphOperator value offset site Q u eligible g L K extra h gate x) := by
  apply matrixOperator_selfAdjoint
  exact maskedIntegerEdgeMatrix_symmetric site Q u (eligible (familyTuple value x))
    g (familyCenter value offset x) L K (extra (familyTuple value x)) h
    (familyTuple value x) (gate (familyTuple value x)) (hgate _)

omit [DecidableEq α] [∀ i, Fintype (P i)] in

theorem primeFamilyGraphOperator_norm_le
    (value : (i : α) → P i → ℕ) (hprime : ∀ i p, (value i p).Prime)
    (offset : (i : α) → P i → ℤ) (site : ι → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ι → ι → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (x : (i : α) → P i) :
    ‖primeFamilyGraphOperator value offset site Q u eligible g L K extra h gate x‖ ≤ 2 * K := by
  let d := familyTuple value x
  let center := familyCenter value offset x
  let A := maskedIntegerEdgeMatrix site Q u (eligible d) g center L K (extra d) h d (gate d)
  have hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n :=
    fun q _ n => familyCenter_padding_periodic value offset x h q n
  change ‖matrixOperator A‖ ≤ _
  apply weighted_operator_norm_le (matrixOperator A) A (matrixOperator_apply A)
    (fun i => g (site i)) (fun i => |center (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _) (fun i => familyCenter_abs_le_one value hprime offset x _)
  · intro i j
    dsimp [A]
    rw [maskedIntegerEdgeMatrix_symmetric site Q u (eligible d) g center L K (extra d) h d (gate d) (hgate d) i j, norm_star]
  · exact maskedIntegerEdgeMatrix_level site Q u (eligible d) g center L K (extra d) h d (gate d) hperiod
  · exact maskedIntegerEdgeMatrix_weighted_row site hinj Q u (eligible d) g center L K (extra d) h d (gate d) hL hK hu hg hperiod

theorem primeFamilyGraphOperator_square_sum
    (value : (i : α) → P i → ℕ) (hprime : ∀ i p, (value i p).Prime)
    (offset : (i : α) → P i → ℤ) (site : ι → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ι → ι → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ i, ∑ p, (value i p : ℝ)⁻¹ ≤ 2 * W)
    (v : EuclideanSpace ℂ ι)
    (hdegree : ∀ k, v k ≠ 0 →
      (∑ i, ∑ p : P i, if (value i p : ℤ) ∣ offset i p + site k then (1 : ℝ) else 0) ≤
        6 * W * Fintype.card α) :
    (∑ x, ‖primeFamilyGraphOperator value offset site Q u eligible g L K extra h gate x v‖ ^ 2) ≤
      4 * K ^ 2 * (8 * W) ^ Fintype.card α * ‖v‖ ^ 2 := by
  let A (x : (i : α) → P i) := maskedIntegerEdgeMatrix site Q u (eligible (familyTuple value x))
    g (familyCenter value offset x) L K (extra (familyTuple value x)) h
    (familyTuple value x) (gate (familyTuple value x))
  have hlocal (x : (i : α) → P i) :
      (∑ i, ‖∑ j, A x i j * v j‖ ^ 2) ≤
        (2 * K) ^ 2 * ∑ i, |familyCenter value offset x (site i)| ^ 2 * ‖v i‖ ^ 2 := by
    have hh := maskedIntegerEdgeMatrix_localized_square site hinj Q u (eligible (familyTuple value x))
      g (familyCenter value offset x) L K (extra (familyTuple value x)) h (familyTuple value x)
      (gate (familyTuple value x)) (hgate _) hL hK hu hg
      (fun q _ n => familyCenter_padding_periodic value offset x h q n) (fun i => v i)
    convert hh using 1
    ring
  have hs := localized_square_sum A (fun x i => |familyCenter value offset x (site i)|)
    (2 * K) ((8 * W) ^ Fintype.card α) (fun i => v i) hlocal
    (fun i hi => familyCenter_square_sum_le value hprime offset (site i) W hV (hdegree i hi))
  calc
    _ = ∑ x, ∑ i, ‖∑ j, A x i j * v j‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, primeFamilyGraphOperator, matrixOperator_apply, A]
    _ ≤ (2 * K) ^ 2 * (8 * W) ^ Fintype.card α * ∑ i, ‖v i‖ ^ 2 := hs
    _ = _ := by rw [EuclideanSpace.norm_sq_eq]; ring

end TwoPointCorrelations
end MBoundsPrimeFamilyGraph

end DyadicChowlaOai007
