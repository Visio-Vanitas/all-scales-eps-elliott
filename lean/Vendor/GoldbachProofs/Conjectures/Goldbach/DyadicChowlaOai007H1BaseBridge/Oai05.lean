import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai01
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai05: 14 source units.
-/

namespace DyadicChowlaOai007

section MBoundsSampleDensity
namespace TwoPointCorrelations

open Finset

noncomputable def sampleDensity {α : Type*} [Fintype α] {n : ℕ}
    (sample : α → BooleanCube n) (x : BooleanCube n) : ℝ :=
  (Fintype.card (BooleanCube n) : ℝ) / Fintype.card α *
    ∑ a, if sample a = x then 1 else 0

lemma sampleDensity_nonneg {α : Type*} [Fintype α] {n : ℕ}
    (sample : α → BooleanCube n) (x : BooleanCube n) : 0 ≤ sampleDensity sample x := by
  unfold sampleDensity
  positivity

lemma sampleDensity_expectation {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → BooleanCube n) (F : BooleanCube n → ℝ) :
    cubeAverage (fun x => sampleDensity sample x * F x) =
      uniformAverage (fun a => F (sample a)) := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcube : (Fintype.card (BooleanCube n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ x : BooleanCube n,
      (∑ a, if sample a = x then (1 : ℝ) else 0) * F x) = ∑ a, F (sample a) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp
  unfold cubeAverage sampleDensity uniformAverage
  calc
    _ = ((Fintype.card (BooleanCube n) : ℝ) / Fintype.card α *
        (∑ x : BooleanCube n, (∑ a, if sample a = x then (1 : ℝ) else 0) * F x)) /
          Fintype.card (BooleanCube n) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [hsum]; field_simp

lemma sampleDensity_mean {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → BooleanCube n) : cubeAverage (sampleDensity sample) = 1 := by
  simpa using sampleDensity_expectation sample (fun _ => 1)

lemma sampleDensity_walshCoefficient {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → BooleanCube n) (S : Finset (Fin n)) :
    walshCoefficient (sampleDensity sample) S = uniformAverage (fun a => walsh S (sample a)) :=
  sampleDensity_expectation sample (walsh S)

end TwoPointCorrelations
end MBoundsSampleDensity

section MBoundsEncodedCoefficients
namespace TwoPointCorrelations

open Finset

lemma finiteRandomKernel_expectation {α β J : Type*} [Fintype β] [DecidableEq β]
    [Fintype J] (F : α → J → β) (u : β → ℝ) (x : α) :
    (∑ y, finiteRandomKernel F x y * u y) = uniformAverage (fun j => u (F x j)) := by
  unfold finiteRandomKernel uniformAverage
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp

lemma kernelTransport_expectation {α β : Type*} [Fintype α] [Fintype β]
    (K : α → β → ℝ) (p : α → ℝ) (u : β → ℝ) :
    (∑ y, kernelTransport K p y * u y) = ∑ x, p x * ∑ y, K x y * u y := by
  unfold kernelTransport
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma crtJitterBits_uniformAverage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ)
    (u : (ι → BooleanCube B) → ℝ) :
    uniformAverage (fun r : ∀ i, ZMod (s i) =>
      uniformAverage (fun j : ι → Fin (2 ^ B) => u (crtJitterBits s B r j))) =
        uniformAverage u := by
  rw [← crtUniform_expectation s]
  simp_rw [← finiteRandomKernel_expectation (crtJitterBits s B) u]
  rw [← kernelTransport_expectation]
  simp_rw [crtJitterBits_uniform]
  unfold uniformAverage
  rw [← Finset.mul_sum]
  ring

def flattenBitBlocks (m B : ℕ) : (Fin m → BooleanCube B) ≃ BooleanCube (m * B) :=
  (Equiv.curry (Fin m) (Fin B) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

@[simp] lemma flattenBitBlocks_apply {m B : ℕ} (z : Fin m → BooleanCube B)
    (k : Fin (m * B)) : flattenBitBlocks m B z k = z k.divNat k.modNat := rfl

def bitSources {m B : ℕ} (S : Finset (Fin (m * B))) : Finset (Fin m) :=
  S.image (fun k => k.divNat)

lemma card_bitSources_le {m B : ℕ} (S : Finset (Fin (m * B))) :
    (bitSources S).card ≤ S.card := Finset.card_image_le

lemma bitSource_mem {m B : ℕ} (S : Finset (Fin (m * B))) {k : Fin (m * B)} (hk : k ∈ S) :
    k.divNat ∈ bitSources S := Finset.mem_image_of_mem _ hk

def extendBitBlocks {m B : ℕ} (C : Finset (Fin m)) (z : C → BooleanCube B) : Fin m → BooleanCube B :=
  fun i => if h : i ∈ C then z ⟨i, h⟩ else fun _ => false

noncomputable def selectedWalsh {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : bitSources S → BooleanCube B) : ℝ :=
  walsh S (flattenBitBlocks m B (extendBitBlocks (bitSources S) z))

lemma selectedWalsh_restrict {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : Fin m → BooleanCube B) :
    selectedWalsh S (fun i : bitSources S => z i) = walsh S (flattenBitBlocks m B z) := by
  unfold selectedWalsh walsh
  apply Finset.prod_congr rfl
  intro k hk
  simp only [flattenBitBlocks_apply, extendBitBlocks, dite_eq_left (bitSource_mem S hk)]

lemma abs_selectedWalsh {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : bitSources S → BooleanCube B) : |selectedWalsh S z| = 1 := abs_walsh _ _

noncomputable def integerBitSample {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a : ℕ) {N : ℕ} (x : Fin N × (Fin m → Fin (2 ^ B))) : BooleanCube (m * B) :=
  flattenBitBlocks m B (crtJitterBits s B (fun i => (a + x.1.val : ZMod (s i))) x.2)

noncomputable def integerBitDensity {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) : BooleanCube (m * B) → ℝ :=
  sampleDensity (@integerBitSample m s _ B a N)

lemma integerBitDensity_nonneg {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) (x : BooleanCube (m * B)) : 0 ≤ integerBitDensity s B a N x :=
  sampleDensity_nonneg _ x

lemma integerBitDensity_mean {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) (hN : 0 < N) : cubeAverage (integerBitDensity s B a N) = 1 := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  exact sampleDensity_mean _

noncomputable def selectedWalshMean {m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (S : Finset (Fin (m * B)))
    (r : ∀ i : bitSources S, ZMod (s i)) : ℝ :=
  uniformAverage (fun j : bitSources S → Fin (2 ^ B) =>
    selectedWalsh S (crtJitterBits (fun i : bitSources S => s i) B r j))

lemma abs_selectedWalshMean_le_one {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (r : ∀ i : bitSources S, ZMod (s i)) :
    |selectedWalshMean s S r| ≤ 1 := by
  apply abs_uniformAverage_le_one
  intro j
  exact (abs_selectedWalsh _ _).le

lemma crtJitterBits_restrict {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (C : Finset (Fin m)) (r : ∀ i, ZMod (s i)) (j : Fin m → Fin (2 ^ B)) :
    (fun i : C => crtJitterBits s B r j i) =
      crtJitterBits (fun i : C => s i) B (fun i : C => r i) (fun i : C => j i) := rfl

lemma selectedWalshMean_eq_full {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (r : ∀ i, ZMod (s i)) :
    selectedWalshMean s S (fun i : bitSources S => r i) =
      uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        walsh S (flattenBitBlocks m B (crtJitterBits s B r j))) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [selectedWalshMean, ← uniformAverage_restrict (fun _ : Fin m => Fin (2 ^ B)) (bitSources S)]
  apply congrArg uniformAverage
  funext j
  rw [← crtJitterBits_restrict, selectedWalsh_restrict]

lemma selectedWalshMean_average_zero {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (hS : S.Nonempty) : uniformAverage (selectedWalshMean s S) = 0 := by
  rw [← uniformAverage_restrict (fun i : Fin m => ZMod (s i)) (bitSources S)]
  simp_rw [selectedWalshMean_eq_full]
  rw [crtJitterBits_uniformAverage s B (fun z => walsh S (flattenBitBlocks m B z))]
  have heq := uniformAverage_equiv (flattenBitBlocks m B) (walsh S)
  rw [heq]
  exact cubeAverage_walsh hS

lemma integerBitDensity_coefficient {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (a N : ℕ) (hN : 0 < N) (S : Finset (Fin (m * B))) :
    walshCoefficient (integerBitDensity s B a N) S =
      uniformAverage (fun j : Fin N =>
        selectedWalshMean s S (fun i : bitSources S => (a + j.val : ZMod (s i)))) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [integerBitDensity, sampleDensity_walshCoefficient,
    uniformAverage_prod (fun (j : Fin N) (noise : Fin m → Fin (2 ^ B)) =>
      walsh S (integerBitSample s B a (j, noise)))]
  apply congrArg uniformAverage
  funext j
  change uniformAverage (fun noise : Fin m → Fin (2 ^ B) =>
      walsh S (flattenBitBlocks m B
        (crtJitterBits s B (fun i => (a + j.val : ZMod (s i))) noise))) = _
  exact (selectedWalshMean_eq_full s S (fun i => (a + j.val : ZMod (s i)))).symm

theorem integerBitDensity_coefficient_bound {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (a N : ℕ) (hN : 0 < N) (S : Finset (Fin (m * B))) (hS : S.Nonempty) :
    |walshCoefficient (integerBitDensity s B a N) S| ≤
      (∏ i : bitSources S, s i : ℕ) / (N : ℝ) := by
  have hcopS : Pairwise (fun i j : bitSources S => (s i).Coprime (s j)) := by
    intro i j hij
    exact hcop (fun h => hij (Subtype.ext h))
  have h := crt_observable_difference (fun i : bitSources S => s i) hcopS
    (a : ZMod (∏ i : bitSources S, s i)) N hN (selectedWalshMean s S)
    (abs_selectedWalshMean_le_one s S)
  have hvec (j : Fin N) :
      ZMod.prodEquivPi (fun i : bitSources S => s i) hcopS
          ((a : ZMod (∏ i : bitSources S, s i)) + (j.val : ZMod (∏ i : bitSources S, s i))) =
        (fun i : bitSources S => (a + j.val : ZMod (s i))) := by
    funext i
    simp only [ZMod.prodEquivPi_apply, map_add, map_natCast]
  simp_rw [hvec, selectedWalshMean_average_zero s S hS, sub_zero] at h
  rw [integerBitDensity_coefficient s a N hN S]
  exact h

lemma selected_modulus_product_le {m B : ℕ} (s : Fin m → ℕ)
    (S : Finset (Fin (m * B))) (M : ℝ) (hM : 1 ≤ M)
    (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) (ht : S.card ≤ t) :
    ((∏ i : bitSources S, s i : ℕ) : ℝ) ≤ M ^ t := by
  calc
    ((∏ i : bitSources S, s i : ℕ) : ℝ) = ∏ i : bitSources S, (s i : ℝ) := by push_cast; rfl
    _ ≤ ∏ _i : bitSources S, M :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hs i)
    _ = M ^ (bitSources S).card := by simp
    _ ≤ M ^ t := pow_le_pow_right₀ hM ((card_bitSources_le S).trans ht)

lemma integerBitDensity_low_coefficients {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (a N : ℕ) (hN : 0 < N) (M : ℝ) (hM : 1 ≤ M) (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) :
    ∀ S ∈ lowWalshSets (m * B) t,
      |walshCoefficient (integerBitDensity s B a N) S| ≤ M ^ t / (N : ℝ) := by
  intro S hS
  have hdata := (Finset.mem_filter.mp hS).2
  exact (integerBitDensity_coefficient_bound s hcop a N hN S hdata.1).trans
    (div_le_div_of_nonneg_right (selected_modulus_product_le s S M hM hs t hdata.2)
      (Nat.cast_nonneg N))

theorem BravermanDepth22Input.encoded_interval_comparison (hBraverman : BravermanDepth22Input) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (c : AC0Circuit (m * B)), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (a N : ℕ), 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
              c.indicator (integerBitSample s B a x)) - cubeAverage c.indicator| ≤
            3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman.coefficient_comparison
  refine ⟨K, C, hK, hC, ?_⟩
  intro m B hn s _hpos hcop c hc ε hε hεmax t ht a N hN M A hM hs hA
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := hbound (m * B) hn c hc ε hε hεmax t ht (integerBitDensity s B a N)
    (M ^ t / (N : ℝ)) A (integerBitDensity_nonneg s B a N)
    (integerBitDensity_mean s B a N hN) (by positivity)
    (integerBitDensity_low_coefficients s hcop a N hN M hM hs t) hA
  simpa only [integerBitDensity, sampleDensity_expectation] using h

end TwoPointCorrelations
end MBoundsEncodedCoefficients

section MBoundsDecoderComparison
namespace TwoPointCorrelations

open Finset

lemma uniformAverage_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : uniformAverage f ≤ uniformAverage g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

lemma uniformAverage_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    uniformAverage (fun x => ∑ i, f i x) = ∑ i, uniformAverage (f i) := by
  unfold uniformAverage
  rw [Finset.sum_comm, Finset.sum_div]

lemma abs_uniformAverage_sub_le {α : Type*} [Fintype α] (f g h : α → ℝ)
    (hfg : ∀ x, |f x - g x| ≤ h x) :
    |uniformAverage f - uniformAverage g| ≤ uniformAverage h := by
  unfold uniformAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    show |(Fintype.card α : ℝ)| = (Fintype.card α : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => hfg x))

lemma uniformAverage_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (i : ι)
    (f : β i → ℝ) :
    uniformAverage (fun x : ∀ j, β j => f (x i)) = uniformAverage f := by
  let e := Equiv.piSplitAt i β
  calc
    _ = uniformAverage (fun x : β i × (∀ j : {j // j ≠ i}, β j) => f x.1) :=
      uniformAverage_equiv e (fun x => f x.1)
    _ = _ := by
      rw [uniformAverage_prod (fun (x : β i) (_y : ∀ j : {j // j ≠ i}, β j) => f x)]
      simp only [uniformAverage_const]

noncomputable def decodedResidues {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B : ℕ) (x : Fin m → BooleanCube B) : ∀ i, ZMod (s i) :=
  fun i => ZMod.finEquiv (s i) (decodeBits (NeZero.pos (s i)) (x i))

lemma decodedResidues_jitter {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (r : ∀ i, ZMod (s i)) (j : Fin m → Fin (2 ^ B)) (i : Fin m) :
    decodedResidues s B (crtJitterBits s B r j) i =
      ZMod.finEquiv (s i) (jitterDecode (NeZero.pos (s i)) (by positivity)
        (jitterCode ((ZMod.finEquiv (s i)).symm (r i)) (j i))) := by
  change ZMod.finEquiv (s i) (decodeBits (NeZero.pos (s i))
    (jitterBits ((ZMod.finEquiv (s i)).symm (r i)) (j i))) = _
  rw [decode_jitterBits]

lemma decoded_coordinate_error {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (r : ∀ i, ZMod (s i)) (i : Fin m) :
    uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      if decodedResidues s B (crtJitterBits s B r j) i ≠ r i then (1 : ℝ) else 0) ≤
        (s i : ℝ) / (2 ^ B : ℕ) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  simp_rw [decodedResidues_jitter]
  rw [uniformAverage_coordinate (fun _ : Fin m => Fin (2 ^ B)) i
    (fun j => if ZMod.finEquiv (s i) (jitterDecode (NeZero.pos (s i)) (by positivity)
      (jitterCode ((ZMod.finEquiv (s i)).symm (r i)) j)) ≠ r i then (1 : ℝ) else 0)]
  have heq (j : Fin (2 ^ B)) :
      (ZMod.finEquiv (s i) (jitterDecode (NeZero.pos (s i)) (by positivity)
        (jitterCode ((ZMod.finEquiv (s i)).symm (r i)) j)) ≠ r i) ↔
      jitterDecode (NeZero.pos (s i)) (by positivity)
        (jitterCode ((ZMod.finEquiv (s i)).symm (r i)) j) ≠
          (ZMod.finEquiv (s i)).symm (r i) := by
    exact not_congr (ZMod.finEquiv (s i)).toEquiv.eq_symm_apply.symm
  simp_rw [heq]
  simpa only [uniformAverage, Fintype.card_fin] using
    jitterDecode_error (NeZero.pos (s i)) (by positivity) ((ZMod.finEquiv (s i)).symm (r i))

noncomputable def eventIndicator {α : Type*} (E : α → Bool) (x : α) : ℝ := if E x then 1 else 0

lemma eventIndicator_difference_le_coordinate_errors {m : ℕ} (s : Fin m → ℕ)
    (E : (∀ i, ZMod (s i)) → Bool) (r d : ∀ i, ZMod (s i)) :
    |eventIndicator E r - eventIndicator E d| ≤
      ∑ i : Fin m, if d i ≠ r i then (1 : ℝ) else 0 := by
  by_cases heq : d = r
  · subst d
    simp
  · have hex : ∃ i, d i ≠ r i := by
      by_contra h
      push Not at h
      exact heq (funext h)
    obtain ⟨i, hi⟩ := hex
    have hsum : (1 : ℝ) ≤ ∑ j : Fin m, if d j ≠ r j then (1 : ℝ) else 0 := by
      have h := Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin m))) (a := i)
        (f := fun j => if d j ≠ r j then (1 : ℝ) else 0)
        (by intro j _; split_ifs <;> norm_num) (Finset.mem_univ i)
      change (if d i ≠ r i then (1 : ℝ) else 0) ≤ _ at h
      rw [ite_eq_left hi] at h
      exact h
    have hdiff : |eventIndicator E r - eventIndicator E d| ≤ 1 := by
      cases hr : E r <;> cases hd : E d <;> norm_num [eventIndicator, hr, hd]
    exact hdiff.trans hsum

theorem decoder_event_error {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (E : (∀ i, ZMod (s i)) → Bool) (r : ∀ i, ZMod (s i)) :
    |eventIndicator E r - uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator E (decodedResidues s B (crtJitterBits s B r j)))| ≤
        ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := abs_uniformAverage_sub_le
    (fun _j : Fin m → Fin (2 ^ B) => eventIndicator E r)
    (fun j => eventIndicator E (decodedResidues s B (crtJitterBits s B r j)))
    (fun j => ∑ i : Fin m,
      if decodedResidues s B (crtJitterBits s B r j) i ≠ r i then (1 : ℝ) else 0)
    (fun _ => eventIndicator_difference_le_coordinate_errors s E r _)
  rw [uniformAverage_const, uniformAverage_sum] at h
  exact h.trans (Finset.sum_le_sum (fun i _ => decoded_coordinate_error s r i))

theorem decoder_event_error_averaged {α : Type*} [Fintype α] [Nonempty α]
    {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (E : (∀ i, ZMod (s i)) → Bool) (r : α → ∀ i, ZMod (s i)) :
    |uniformAverage (fun x => eventIndicator E (r x)) -
      uniformAverage (fun x => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        eventIndicator E (decodedResidues s B (crtJitterBits s B (r x) j))))| ≤
      ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ) := by
  have h := abs_uniformAverage_sub_le
    (fun x => eventIndicator E (r x))
    (fun x => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator E (decodedResidues s B (crtJitterBits s B (r x) j))))
    (fun _x : α => ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ))
    (fun x => decoder_event_error s E (r x))
  simpa only [uniformAverage_const] using h

end TwoPointCorrelations
end MBoundsDecoderComparison

section MBoundsFiniteResidueComparison
namespace TwoPointCorrelations

open Finset

lemma abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))

def residueCircuitInputs {n m : ℕ} (s : Fin m → ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (r : ∀ j, ZMod (s j)) : BooleanCube n :=
  fun i => test i (r (coord i))

def residueCircuitEvent {n m : ℕ} (s : Fin m → ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (r : ∀ j, ZMod (s j)) : Bool := c.eval (residueCircuitInputs s coord test r)

noncomputable def encodeResidueCircuit {n m : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (B : ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) : AC0Circuit (m * B) :=
  AC0Circuit.encodeInputs (fun i j => finProdFinEquiv (coord i, j))
    (fun i z => test i (ZMod.finEquiv (s (coord i))
      (decodeBits (NeZero.pos (s (coord i))) z))) c

lemma flattenBitBlocks_block {m B : ℕ} (z : Fin m → BooleanCube B) (i : Fin m) :
    (fun j => flattenBitBlocks m B z (finProdFinEquiv (i, j))) = z i := by
  funext j
  exact congrArg (fun p : Fin m × Fin B => z p.1 p.2)
    (finProdFinEquiv.symm_apply_apply (i, j))

lemma encodeResidueCircuit_eval {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (z : Fin m → BooleanCube B) :
    (encodeResidueCircuit s B coord test c).eval (flattenBitBlocks m B z) =
      residueCircuitEvent s coord test c (decodedResidues s B z) := by
  unfold encodeResidueCircuit
  rw [AC0Circuit.encodeInputs_eval]
  simp only [flattenBitBlocks_block]
  rfl

lemma encodeResidueCircuit_indicator {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (z : Fin m → BooleanCube B) :
    (encodeResidueCircuit s B coord test c).indicator (flattenBitBlocks m B z) =
      eventIndicator (residueCircuitEvent s coord test c) (decodedResidues s B z) := by
  simp only [AC0Circuit.indicator, eventIndicator, encodeResidueCircuit_eval]

lemma encodeResidueCircuit_depth {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    (encodeResidueCircuit s B coord test c).depth ≤ c.depth + 2 :=
  AC0Circuit.encodeInputs_depth _ _ c

lemma encodeResidueCircuit_size {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    (encodeResidueCircuit s B coord test c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  AC0Circuit.encodeInputs_size _ _ c

lemma encodeResidueCircuit_interval_average {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) (a N : ℕ) :
    uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
      (encodeResidueCircuit s B coord test c).indicator (integerBitSample s B a x)) =
    uniformAverage (fun x : Fin N => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator (residueCircuitEvent s coord test c)
        (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j)))) := by
  change uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
    (encodeResidueCircuit s B coord test c).indicator
      (flattenBitBlocks m B (crtJitterBits s B (fun i => (a + x.1.val : ZMod (s i))) x.2))) = _
  simp_rw [encodeResidueCircuit_indicator]
  exact uniformAverage_prod (fun (x : Fin N) (j : Fin m → Fin (2 ^ B)) =>
    eventIndicator (residueCircuitEvent s coord test c)
      (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j)))

lemma encodeResidueCircuit_uniform_average {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    cubeAverage (encodeResidueCircuit s B coord test c).indicator =
    uniformAverage (fun r : ∀ i, ZMod (s i) =>
      uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        eventIndicator (residueCircuitEvent s coord test c)
          (decodedResidues s B (crtJitterBits s B r j)))) := by
  calc
    _ = uniformAverage (fun z : Fin m → BooleanCube B =>
        (encodeResidueCircuit s B coord test c).indicator (flattenBitBlocks m B z)) :=
      (uniformAverage_equiv (flattenBitBlocks m B)
        (encodeResidueCircuit s B coord test c).indicator).symm
    _ = uniformAverage (fun r : ∀ i, ZMod (s i) =>
        uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
          (encodeResidueCircuit s B coord test c).indicator
            (flattenBitBlocks m B (crtJitterBits s B r j)))) :=
      (crtJitterBits_uniformAverage s B _).symm
    _ = _ := by simp_rw [encodeResidueCircuit_indicator]

theorem BravermanDepth22Input.finite_residue_comparison (hBraverman : BravermanDepth22Input) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n), c.depth ≤ 20 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log
          (((encodeResidueCircuit s B coord test c).size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (a N : ℕ), 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |uniformAverage (fun x : Fin N =>
              eventIndicator (residueCircuitEvent s coord test c)
                (fun i => (a + x.val : ZMod (s i)))) -
            uniformAverage (eventIndicator (residueCircuitEvent s coord test c))| ≤
              2 * (∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ)) + 3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hcompare⟩ := hBraverman.encoded_interval_comparison
  refine ⟨K, C, hK, hC, ?_⟩
  intro m B hn s _hpos hcop n coord test c hc ε hε hεmax t ht a N hN M A hM hs hA
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hdepth : (encodeResidueCircuit s B coord test c).depth ≤ 22 :=
    (encodeResidueCircuit_depth (B := B) s coord test c).trans (by omega)
  have hmiddle := hcompare m B hn s hcop (encodeResidueCircuit s B coord test c)
    hdepth ε hε hεmax t ht a N hN M A hM hs hA
  rw [encodeResidueCircuit_interval_average, encodeResidueCircuit_uniform_average] at hmiddle
  have hleft := decoder_event_error_averaged (B := B) s (residueCircuitEvent s coord test c)
    (fun x : Fin N => fun i => (a + x.val : ZMod (s i)))
  have hright := decoder_event_error_averaged (B := B) s (residueCircuitEvent s coord test c)
    (fun r : ∀ i, ZMod (s i) => r)
  let I := uniformAverage (fun x : Fin N =>
    eventIndicator (residueCircuitEvent s coord test c) (fun i => (a + x.val : ZMod (s i))))
  let J := uniformAverage (fun x : Fin N => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
    eventIndicator (residueCircuitEvent s coord test c)
      (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j))))
  let U := uniformAverage (fun r : ∀ i, ZMod (s i) =>
    uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator (residueCircuitEvent s coord test c)
        (decodedResidues s B (crtJitterBits s B r j))))
  let V := uniformAverage (eventIndicator (residueCircuitEvent s coord test c))
  change |I - J| ≤ _ at hleft
  change |J - U| ≤ _ at hmiddle
  change |V - U| ≤ _ at hright
  change |I - V| ≤ _
  have htriangle : |I - V| ≤ |I - J| + |J - U| + |U - V| := by
    calc
      _ = |(I - J) + (J - U) + (U - V)| := by congr 1; ring
      _ ≤ _ := abs_add_three (I - J) (J - U) (U - V)
  rw [abs_sub_comm] at hright
  linarith

end TwoPointCorrelations
end MBoundsFiniteResidueComparison

section MBoundsFiniteLawParameters
namespace TwoPointCorrelations

open Filter Finset

lemma eventually_const_mul_pow_le (p q : ℕ) (hpq : p < q) (c : ℝ) :
    ∀ᶠ L : ℝ in atTop, c * L ^ p ≤ L ^ q := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop c] with L hL hc
  calc
    c * L ^ p ≤ L * L ^ p := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) _)
    _ = L ^ (p + 1) := by rw [pow_succ]; ring
    _ ≤ L ^ q := pow_le_pow_right₀ hL hpq

lemma ceil_pow_bounds {L : ℝ} (hL : 1 ≤ L) (k : ℕ) :
    L ^ k ≤ (⌈L ^ k⌉₊ : ℝ) ∧ (⌈L ^ k⌉₊ : ℝ) ≤ 2 * L ^ k := by
  have hp : 1 ≤ L ^ k := one_le_pow₀ hL
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ k)).le.trans (by linarith)⟩

lemma eventually_encoded_size_bound :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℕ, B = ⌈L ^ 15⌉₊ →
      ∀ S : ℝ, S ≤ Real.exp (L ^ 6) →
      (1 + (2 : ℝ) ^ B * (1 + B)) * S ≤ Real.exp (L ^ 17) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_const_mul_pow_le 15 17 (by norm_num) 7] with L hL hpow B hB S hS
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have hBbound : (B : ℝ) ≤ 2 * L ^ 15 := by simpa only [hB] using (ceil_pow_bounds hL 15).2
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpowB : (2 : ℝ) ^ B ≤ Real.exp (B : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ B := pow_le_pow_left₀ (by norm_num) htwo B
      _ = Real.exp (B : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have honeB : 1 + (B : ℝ) ≤ Real.exp (B : ℝ) := by
    simpa [add_comm] using Real.add_one_le_exp (B : ℝ)
  have hfac : 1 + (2 : ℝ) ^ B * (1 + B) ≤ Real.exp (1 + 2 * (B : ℝ)) := by
    calc
      _ ≤ 1 + Real.exp (B : ℝ) * Real.exp (B : ℝ) := add_le_add (le_refl 1) (mul_le_mul hpowB honeB (by positivity) (by positivity))
      _ = 1 + Real.exp (2 * (B : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (2 * (B : ℝ)) := by
        have := Real.one_le_exp_iff.mpr (show 0 ≤ 2 * (B : ℝ) by positivity)
        linarith
      _ ≤ Real.exp 1 * Real.exp (2 * (B : ℝ)) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hsmall : L ^ 6 ≤ L ^ 15 := pow_le_pow_right₀ hL (by norm_num)
  calc
    _ ≤ (1 + (2 : ℝ) ^ B * (1 + B)) * Real.exp (L ^ 6) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ Real.exp (1 + 2 * (B : ℝ)) * Real.exp (L ^ 6) :=
      mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    _ = Real.exp (1 + 2 * (B : ℝ) + L ^ 6) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (7 * L ^ 15) := by
      apply Real.exp_le_exp.mpr
      have hp : 1 ≤ L ^ 15 := one_le_pow₀ hL
      nlinarith
    _ ≤ _ := Real.exp_le_exp.mpr hpow

lemma eventually_bit_count_bound :
    ∀ᶠ L : ℝ in atTop, ∀ m B : ℕ, (m : ℝ) ≤ Real.exp L + 1 → B = ⌈L ^ 15⌉₊ →
      ((m * B : ℕ) : ℝ) ≤ Real.exp (2 * L) := by
  have h := (Real.isLittleO_pow_exp_atTop (n := 15)).bound (show 0 < (1 / 4 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop 1, h] with L hL hpow m B hm hB
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have hp : 0 ≤ L ^ 15 := pow_nonneg hLp _
  have h4 : 4 * L ^ 15 ≤ Real.exp L := by
    rw [Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hpow
    linarith
  have hm' : (m : ℝ) ≤ 2 * Real.exp L := by
    have := Real.one_le_exp_iff.mpr hLp
    linarith
  have hB' : (B : ℝ) ≤ 2 * L ^ 15 := by simpa only [hB] using (ceil_pow_bounds hL 15).2
  calc
    ((m * B : ℕ) : ℝ) = (m : ℝ) * (B : ℝ) := by push_cast; rfl
    _ ≤ (2 * Real.exp L) * (2 * L ^ 15) := mul_le_mul hm' hB' (by positivity) (by positivity)
    _ = Real.exp L * (4 * L ^ 15) := by ring
    _ ≤ Real.exp L * Real.exp L := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma eventually_braverman_budget (K C : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ S : ℝ, 1 ≤ S → S ≤ Real.exp (L ^ 17) →
      (K : ℝ) * (Real.log (S / Real.exp (-(L ^ 11)))) ^ C ≤
        (⌈L ^ (17 * C + 1)⌉₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_const_mul_pow_le (17 * C) (17 * C + 1) (by omega) ((K : ℝ) * 2 ^ C)]
    with L hL hpow S hS hlo
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hlog : Real.log (S / Real.exp (-(L ^ 11))) ≤ 2 * L ^ 17 := by
    rw [Real.log_div hSpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hl := Real.log_le_log hSpos hlo
    rw [Real.log_exp] at hl
    have hsmall : L ^ 11 ≤ L ^ 17 := pow_le_pow_right₀ hL (by norm_num)
    linarith
  have hlogpos : 0 ≤ Real.log (S / Real.exp (-(L ^ 11))) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have he : Real.exp (-(L ^ 11)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (le_trans zero_le_one hL) _))
    simpa using he.trans hS
  calc
    _ ≤ (K : ℝ) * (2 * L ^ 17) ^ C :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogpos hlog C) (Nat.cast_nonneg _)
    _ = ((K : ℝ) * 2 ^ C) * L ^ (17 * C) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ L ^ (17 * C + 1) := hpow
    _ ≤ _ := Nat.le_ceil _

lemma eventually_fourier_budget (T A : ℕ) (hT : 10 ≤ T) (hA : T + 1 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ t n N : ℕ, t = ⌈L ^ T⌉₊ →
      (n : ℝ) ≤ Real.exp (2 * L) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ((Real.exp L) ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤
        Real.exp (-(L ^ 11)) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_const_mul_pow_le (T + 1) A hA 20] with L hL hpower t n N ht hn hN
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have htbound : (t : ℝ) ≤ 2 * L ^ T := by simpa only [ht] using (ceil_pow_bounds hL T).2
  have htp : 1 ≤ L ^ T := one_le_pow₀ hL
  have htadd : (t : ℝ) + 1 ≤ 3 * L ^ T := by linarith
  have hNt : 0 < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN
  have htExp : ((t + 1 : ℕ) : ℝ) ≤ Real.exp ((t : ℝ) + 1) := by
    push_cast
    have h := Real.add_one_le_exp ((t : ℝ) + 1)
    linarith
  have hcalc : (((Real.exp L) ^ t / Real.exp (L ^ A / 2)) *
      Real.exp ((t : ℝ) + 1)) * (Real.exp (2 * L)) ^ t =
      Real.exp (3 * L * (t : ℝ) + ((t : ℝ) + 1) - L ^ A / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hsmall : L ^ T ≤ L ^ (T + 1) := pow_le_pow_right₀ hL (by omega)
  have h11 : L ^ 11 ≤ L ^ (T + 1) := pow_le_pow_right₀ hL (by omega)
  have hterm : L * (t : ℝ) ≤ 2 * L ^ (T + 1) := by
    have h := mul_le_mul_of_nonneg_left htbound hLp
    rw [pow_succ]
    nlinarith
  calc
    _ ≤ (((Real.exp L) ^ t / Real.exp (L ^ A / 2)) *
        Real.exp ((t : ℝ) + 1)) * (Real.exp (2 * L)) ^ t := by
      gcongr
    _ = _ := hcalc
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      linarith

lemma eventually_total_comparison_error :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℕ, B = ⌈L ^ 15⌉₊ → ∀ D : ℝ,
      D ≤ Real.exp (3 * L) →
      2 * D / (2 : ℝ) ^ B + 3 * Real.exp (-(L ^ 11)) / 2 +
        Real.exp (-(L ^ 11)) ≤ Real.exp (-(L ^ 10)) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 4,
    eventually_const_mul_pow_le 11 15 (by norm_num) (6 / Real.log (2 : ℝ))]
    with L hL4 hpower B hB D hD
  have hL : 1 ≤ L := by linarith
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have hBbound : L ^ 15 ≤ (B : ℝ) := by simpa only [hB] using (ceil_pow_bounds hL 15).1
  have hdom : 6 * L ^ 11 ≤ L ^ 15 * Real.log (2 : ℝ) := by
    apply (div_le_iff₀ hlog).mp
    convert hpower using 1; ring
  have hlogmax : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  have h11one : 1 ≤ L ^ 11 := one_le_pow₀ hL
  have hL11 : L ≤ L ^ 11 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ (11 : ℕ) by norm_num)
  have hmul : L ^ 15 * Real.log (2 : ℝ) ≤ (B : ℝ) * Real.log (2 : ℝ) :=
    mul_le_mul_of_nonneg_right hBbound hlog.le
  have hdecodeExp : Real.log (2 : ℝ) + 3 * L - (B : ℝ) * Real.log (2 : ℝ) ≤ -(L ^ 11) := by
    linarith
  have hpowB : (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log (2 : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (show 0 < (2 : ℝ) by norm_num)]
  have hdecode : 2 * D / (2 : ℝ) ^ B ≤ Real.exp (-(L ^ 11)) := by
    calc
      _ ≤ 2 * Real.exp (3 * L) / (2 : ℝ) ^ B := by gcongr
      _ = Real.exp (Real.log (2 : ℝ) + 3 * L - (B : ℝ) * Real.log (2 : ℝ)) := by
        rw [hpowB, Real.exp_sub, Real.exp_add,
          Real.exp_log (show 0 < (2 : ℝ) by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr hdecodeExp
  have h10one : 1 ≤ L ^ 10 := one_le_pow₀ hL
  have h11grow : 4 * L ^ 10 ≤ L ^ 11 := by
    calc
      4 * L ^ 10 ≤ L * L ^ 10 := mul_le_mul_of_nonneg_right hL4 (pow_nonneg hLp 10)
      _ = L ^ 11 := by ring
  have hfour : (4 : ℝ) ≤ Real.exp 3 := by
    linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    _ ≤ 4 * Real.exp (-(L ^ 11)) := by linarith [Real.exp_pos (-(L ^ 11))]
    _ ≤ Real.exp 3 * Real.exp (-(L ^ 11)) :=
      mul_le_mul_of_nonneg_right hfour (Real.exp_pos _).le
    _ = Real.exp (3 - L ^ 11) := by rw [← Real.exp_add]; rfl
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

lemma eventually_scalar_error (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 5) * Real.exp (-(L ^ 10)) ≤ Real.exp (-(L ^ 9)) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_const_mul_pow_le 9 10 (by norm_num) (C + 1)] with L hL hpower
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsmall : L ^ 5 ≤ L ^ 9 := pow_le_pow_right₀ hL (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsmall hC
  nlinarith

end TwoPointCorrelations
end MBoundsFiniteLawParameters

section MBoundsPrimeLiteralEncoding
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def primeResidueModuli (P : Finset ℕ) : Fin (Fintype.card P) → ℕ :=
  fun i => ((Fintype.equivFin P).symm i).val

noncomputable def primeLiteralCoordinate (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) : Fin n → Fin (Fintype.card P) :=
  fun i => (Fintype.equivFin P) (literal i).1

noncomputable def primeLiteralTest (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (i : Fin n)
    (z : ZMod (primeResidueModuli P (primeLiteralCoordinate P literal i))) : Bool :=
  decide (z = -((literal i).2 : ZMod (primeResidueModuli P (primeLiteralCoordinate P literal i))))

lemma primeResidueModuli_coordinate (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (i : Fin n) :
    primeResidueModuli P (primeLiteralCoordinate P literal i) = (literal i).1.val := by
  simp [primeResidueModuli, primeLiteralCoordinate]

lemma primeLiteral_integer_input (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (a : ℤ) (i : Fin n) :
    residueCircuitInputs (primeResidueModuli P) (primeLiteralCoordinate P literal)
      (primeLiteralTest P literal) (fun j => (a : ZMod (primeResidueModuli P j))) i =
      decide (((literal i).1.val : ℤ) ∣ a + (literal i).2) := by
  change decide ((a : ZMod (primeResidueModuli P (primeLiteralCoordinate P literal i))) =
    -((literal i).2 : ZMod (primeResidueModuli P (primeLiteralCoordinate P literal i)))) = _
  apply Bool.decide_congr
  exact (residue_offset_divisibility
    (a : ZMod (primeResidueModuli P (primeLiteralCoordinate P literal i)))
    a (literal i).2 rfl).symm.trans (by rw [primeResidueModuli_coordinate])

lemma primeResidueModuli_prime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (i : Fin (Fintype.card P)) : (primeResidueModuli P i).Prime :=
  hP _ ((Fintype.equivFin P).symm i).property

lemma primeResidueModuli_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Pairwise (fun i j => (primeResidueModuli P i).Coprime (primeResidueModuli P j)) := by
  intro i j hij
  apply (Nat.coprime_primes (primeResidueModuli_prime P hP i)
    (primeResidueModuli_prime P hP j)).mpr
  intro he
  apply hij
  apply (Fintype.equivFin P).symm.injective
  exact Subtype.ext he

lemma primeResidueModuli_bound (P : Finset ℕ) (B : ℝ)
    (hP : ∀ p ∈ P, (p : ℝ) ≤ B) (i : Fin (Fintype.card P)) :
    (primeResidueModuli P i : ℝ) ≤ B := hP _ ((Fintype.equivFin P).symm i).property

lemma primePool_card_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (B : ℕ) (hB : ∀ p ∈ P, p ≤ B) : P.card ≤ B := by
  let f : P → Fin B := fun p => ⟨p.val - 1, by have := (hP _ p.property).pos; have := hB _ p.property; omega⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    have he : p.val - 1 = q.val - 1 := congrArg Fin.val hpq
    have hp := (hP _ p.property).pos
    have hq := (hP _ q.property).pos
    omega
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

end TwoPointCorrelations
end MBoundsPrimeLiteralEncoding

section MBoundsScalarComparison
namespace TwoPointCorrelations

open Finset

lemma uniformAverage_mul_const {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformAverage (fun x => c * f x) = c * uniformAverage f := by
  unfold uniformAverage
  rw [← Finset.mul_sum]
  ring

theorem scalar_average_comparison {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (c error : ι → ℝ)
    (h : ∀ i, |uniformAverage (f i) - uniformAverage (g i)| ≤ error i) :
    |uniformAverage (fun x => ∑ i, c i * f i x) -
      uniformAverage (fun y => ∑ i, c i * g i y)| ≤ ∑ i, |c i| * error i := by
  simp_rw [uniformAverage_sum, uniformAverage_mul_const]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |c i * uniformAverage (f i) - c i * uniformAverage (g i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |uniformAverage (f i) - uniformAverage (g i)| := by
      simp_rw [← mul_sub, abs_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))

theorem scalar_average_comparison_uniform {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (c : ι → ℝ) (error : ℝ)
    (h : ∀ i, |uniformAverage (f i) - uniformAverage (g i)| ≤ error) :
    |uniformAverage (fun x => ∑ i, c i * f i x) -
      uniformAverage (fun y => ∑ i, c i * g i y)| ≤ (∑ i, |c i|) * error := by
  simpa only [Finset.sum_mul] using scalar_average_comparison f g c (fun _ => error) h

end TwoPointCorrelations
end MBoundsScalarComparison

section MBoundsActiveStateExpansion
namespace TwoPointCorrelations

open Finset
open scoped Classical

def activeState {n : ℕ} (x : BooleanCube n) : Finset (Fin n) :=
  univ.filter (fun i => x i = true)

def boundedActiveStates (n M : ℕ) : Finset (Finset (Fin n)) :=
  univ.powerset.filter (fun S => S.card ≤ M)

lemma mem_boundedActiveStates {n M : ℕ} {S : Finset (Fin n)} :
    S ∈ boundedActiveStates n M ↔ S.card ≤ M := by
  simp only [boundedActiveStates, mem_filter, mem_powerset, subset_univ, true_and]

lemma boundedActiveStates_card (n M : ℕ) :
    (boundedActiveStates n M).card ≤ (M + 1) * (n + 1) ^ M := by
  have he : boundedActiveStates n M =
      (range (M + 1)).biUnion (fun r => univ.powersetCard r) := by
    ext S
    simp only [mem_boundedActiveStates, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ, true_and]
    constructor
    · intro hS
      exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨r, hr, he⟩
      omega
  rw [he]
  apply (card_biUnion_le).trans
  calc
    (∑ r ∈ range (M + 1), (univ.powersetCard r : Finset (Finset (Fin n))).card) =
        ∑ r ∈ range (M + 1), n.choose r := by
      simp only [card_powersetCard, card_univ, Fintype.card_fin]
    _ ≤ ∑ _r ∈ range (M + 1), (n + 1) ^ M := by
      apply sum_le_sum
      intro r hr
      exact (Nat.choose_le_pow n r).trans
        ((Nat.pow_le_pow_left (Nat.le_succ n) r).trans
          (Nat.pow_le_pow_right (by omega) (by simp only [mem_range] at hr; omega)))
    _ = _ := by simp

def activeStateCircuit {n : ℕ} (S : Finset (Fin n)) : AC0Circuit n :=
  .andGate (fun i : Fin n => .literal i (decide (i ∈ S)))

lemma activeStateCircuit_eval {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    (activeStateCircuit S).eval x = true ↔ activeState x = S := by
  simp only [activeStateCircuit, AC0Circuit.eval, decide_eq_true_eq]
  constructor
  · intro h
    ext i
    have hi := h i
    by_cases hs : i ∈ S <;> cases hx : x i <;>
      simp_all [activeState]
  · intro h i
    have hi : x i = true ↔ i ∈ S := by
      rw [← h]
      simp only [activeState, mem_filter, mem_univ, true_and]
    by_cases hs : i ∈ S <;> cases hx : x i <;>
      simp_all [activeState]

lemma activeStateCircuit_depth {n : ℕ} (S : Finset (Fin n)) :
    (activeStateCircuit S).depth ≤ 1 := by
  simp [activeStateCircuit, AC0Circuit.depth]

lemma activeStateCircuit_size {n : ℕ} (S : Finset (Fin n)) :
    (activeStateCircuit S).size = 1 + n := by
  simp [activeStateCircuit, AC0Circuit.size]

theorem activeState_scalar_expansion {n : ℕ} (M : ℕ)
    (f : Finset (Fin n) → ℝ) (x : BooleanCube n) :
    (if (activeState x).card ≤ M then f (activeState x) else 0) =
      ∑ S ∈ boundedActiveStates n M, f S * (activeStateCircuit S).indicator x := by
  simp only [AC0Circuit.indicator]
  have hval (S : Finset (Fin n)) :
      (if (activeStateCircuit S).eval x = true then (1 : ℝ) else 0) =
        if activeState x = S then 1 else 0 := by
    simp only [activeStateCircuit_eval]
  simp only [hval, mul_ite, mul_one, mul_zero]
  by_cases hx : (activeState x).card ≤ M
  · rw [ite_eq_left hx, sum_eq_single_of_mem (activeState x) (mem_boundedActiveStates.mpr hx)]
    · simp
    · intro S _ hS
      exact ite_eq_right (Ne.symm hS)
  · rw [ite_eq_right hx]
    symm
    apply sum_eq_zero
    intro S hS
    apply ite_eq_right
    intro he
    exact hx (he.symm ▸ mem_boundedActiveStates.mp hS)

lemma activeState_coefficient_mass {n M : ℕ} (f : Finset (Fin n) → ℝ) (C : ℝ)
    (hf : ∀ S ∈ boundedActiveStates n M, |f S| ≤ C) :
    ∑ S ∈ boundedActiveStates n M, |f S| ≤ ((M + 1) * (n + 1) ^ M : ℕ) * C := by
  by_cases hC : 0 ≤ C
  · calc
      _ ≤ ∑ _S ∈ boundedActiveStates n M, C := sum_le_sum hf
      _ = ((boundedActiveStates n M).card : ℝ) * C := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast boundedActiveStates_card n M) hC
  · have hz : ∅ ∈ boundedActiveStates n M := mem_boundedActiveStates.mpr (by simp)
    exact False.elim (hC ((abs_nonneg (f ∅)).trans (hf ∅ hz)))

theorem activeState_average_comparison {n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (M : ℕ) (f : Finset (Fin n) → ℝ) (x : α → BooleanCube n) (y : β → BooleanCube n)
    (C ε : ℝ) (hε : 0 ≤ ε)
    (hf : ∀ S ∈ boundedActiveStates n M, |f S| ≤ C)
    (hcompare : ∀ S ∈ boundedActiveStates n M,
      |uniformAverage (fun a => (activeStateCircuit S).indicator (x a)) -
        uniformAverage (fun b => (activeStateCircuit S).indicator (y b))| ≤ ε) :
    |uniformAverage (fun a => if (activeState (x a)).card ≤ M then f (activeState (x a)) else 0) -
      uniformAverage (fun b => if (activeState (y b)).card ≤ M then f (activeState (y b)) else 0)| ≤
        (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) * C * ε := by
  let S := boundedActiveStates n M
  have hrep (z : BooleanCube n) :
      (if (activeState z).card ≤ M then f (activeState z) else 0) =
        ∑ t : S, f t.val * (activeStateCircuit t.val).indicator z := by
    rw [activeState_scalar_expansion]
    exact (sum_coe_sort S (fun t => f t * (activeStateCircuit t).indicator z)).symm
  simp_rw [hrep]
  have hb := scalar_average_comparison_uniform
    (fun (t : S) a => (activeStateCircuit t.val).indicator (x a))
    (fun (t : S) b => (activeStateCircuit t.val).indicator (y b))
    (fun t : S => f t.val) ε (fun t => hcompare t.val t.property)
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ hε
  change (∑ t : boundedActiveStates n M, |f t.val|) ≤ _
  calc
    _ = ∑ t ∈ boundedActiveStates n M, |f t| :=
      sum_coe_sort (boundedActiveStates n M) (fun t => |f t|)
    _ ≤ _ := activeState_coefficient_mass f C hf

end TwoPointCorrelations
end MBoundsActiveStateExpansion

section MBoundsActiveStateBudget
namespace TwoPointCorrelations

lemma active_state_family_cost (L : ℝ) (n M R : ℕ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) (hR : (R : ℝ) ≤ 4 * L) :
    (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ^ R ≤ Real.exp (L ^ 4) := by
  have hLp : 0 ≤ L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hexp : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hn' : (n : ℝ) + 1 ≤ Real.exp (2 * L) := by
    have he : Real.exp (2 * L) = Real.exp L * Real.exp L := by
      rw [show 2 * L = L + L by ring, Real.exp_add]
    rw [he]
    nlinarith
  have hM' : (M : ℝ) + 1 ≤ Real.exp (400 * Real.log L) := by
    linarith [Real.add_one_le_exp (400 * Real.log L)]
  have hbase : (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ≤
      Real.exp (1200 * L * Real.log L) := by
    push_cast
    calc
      _ ≤ Real.exp (400 * Real.log L) * (Real.exp (2 * L)) ^ M :=
        mul_le_mul hM' (pow_le_pow_left₀ (by positivity) hn' M) (by positivity) (by positivity)
      _ = Real.exp (400 * Real.log L + M * (2 * L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right hM (show 0 ≤ 2 * L by positivity)
        have hl := mul_le_mul_of_nonneg_right (show 1 ≤ L by linarith) hlog
        nlinarith
  have hlogL : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc
    _ ≤ (Real.exp (1200 * L * Real.log L)) ^ R :=
      pow_le_pow_left₀ (by positivity) hbase R
    _ = Real.exp (R * (1200 * L * Real.log L)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (4800 * L ^ 3) := by
      apply Real.exp_le_exp.mpr
      have hr := mul_le_mul_of_nonneg_right hR
        (show 0 ≤ 1200 * L * Real.log L by positivity)
      have hl := mul_le_mul_of_nonneg_left hlogL (show 0 ≤ 4800 * L ^ 2 by positivity)
      nlinarith
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0 ≤ L - 4800 by linarith) (pow_nonneg hLp 3)]

end TwoPointCorrelations
end MBoundsActiveStateBudget

section MBoundsActiveStateVectors
namespace TwoPointCorrelations

open Finset
open scoped Classical

def activeStateVectorCircuit {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) : AC0Circuit m :=
  .andGate (fun r => .andGate (fun i => .literal (index r i) (decide (i ∈ S r))))

lemma activeStateVectorCircuit_eval {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) (x : BooleanCube m) :
    (activeStateVectorCircuit index S).eval x = true ↔
      ∀ r, activeState (fun i => x (index r i)) = S r := by
  change (decide (∀ r, (activeStateCircuit (S r)).eval (fun i => x (index r i)) = true) = true) ↔ _
  simp only [decide_eq_true_eq, activeStateCircuit_eval]

lemma activeStateVectorCircuit_depth {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) : (activeStateVectorCircuit index S).depth ≤ 2 := by
  change 1 + (univ.sup fun r : Fin R => (activeStateCircuit (S r)).depth) ≤ 2
  have hh : (univ.sup fun r : Fin R => (activeStateCircuit (S r)).depth) ≤ 1 :=
    Finset.sup_le (fun r _ => activeStateCircuit_depth (S r))
  omega

lemma activeStateVectorCircuit_size {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) :
    (activeStateVectorCircuit index S).size = 1 + R * (1 + n) := by
  simp [activeStateVectorCircuit, AC0Circuit.size]

theorem activeStateVector_scalar_expansion {R n m : ℕ} (M : ℕ)
    (index : Fin R → Fin n → Fin m) (f : (Fin R → Finset (Fin n)) → ℝ)
    (x : BooleanCube m) :
    (if ∀ r, (activeState (fun i => x (index r i))).card ≤ M
      then f (fun r => activeState (fun i => x (index r i))) else 0) =
      ∑ b : Fin R → boundedActiveStates n M,
        f (fun r => (b r).val) *
          (activeStateVectorCircuit index (fun r => (b r).val)).indicator x := by
  by_cases hx : ∀ r, (activeState (fun i => x (index r i))).card ≤ M
  · let b₀ : Fin R → boundedActiveStates n M := fun r =>
      ⟨activeState (fun i => x (index r i)), mem_boundedActiveStates.mpr (hx r)⟩
    rw [ite_eq_left hx, sum_eq_single b₀]
    · have he : (activeStateVectorCircuit index (fun r => (b₀ r).val)).eval x = true :=
        (activeStateVectorCircuit_eval index _ x).mpr (fun _ => rfl)
      simp only [AC0Circuit.indicator, he, ite_true, mul_one]
      rfl
    · intro b _ hb
      have he : (activeStateVectorCircuit index (fun r => (b r).val)).eval x ≠ true := by
        intro he
        have hs := (activeStateVectorCircuit_eval index _ x).mp he
        apply hb
        funext r
        exact Subtype.ext (hs r).symm
      simp [AC0Circuit.indicator, he]
    · simp
  · rw [ite_eq_right hx]
    symm
    apply sum_eq_zero
    intro b _
    have he : (activeStateVectorCircuit index (fun r => (b r).val)).eval x ≠ true := by
      intro he
      have hs := (activeStateVectorCircuit_eval index _ x).mp he
      apply hx
      intro r
      rw [hs r]
      exact mem_boundedActiveStates.mp (b r).property
    simp [AC0Circuit.indicator, he]

lemma activeStateVector_coefficient_mass {R n M : ℕ}
    (f : (Fin R → Finset (Fin n)) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ b : Fin R → boundedActiveStates n M, |f (fun r => (b r).val)| ≤ C) :
    (∑ b : Fin R → boundedActiveStates n M, |f (fun r => (b r).val)|) ≤
      (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ^ R * C := by
  calc
    _ ≤ ∑ _b : Fin R → boundedActiveStates n M, C := sum_le_sum (fun b _ => hf b)
    _ = ((boundedActiveStates n M).card : ℝ) ^ R * C := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast boundedActiveStates_card n M) R) hC

lemma activeStateVector_size_budget {R n m : ℕ} (L : ℝ)
    (index : Fin R → Fin n → Fin m) (S : Fin R → Finset (Fin n))
    (hL : 8 ≤ L) (hn : (n : ℝ) ≤ Real.exp L) (hR : (R : ℝ) ≤ 4 * L) :
    ((activeStateVectorCircuit index S).size : ℝ) ≤ Real.exp (L ^ 6) := by
  rw [activeStateVectorCircuit_size]
  push_cast
  have hE : (9 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hEL : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hE1 : (1 : ℝ) ≤ Real.exp L := by linarith
  have hprod := mul_le_mul hR (show (1 : ℝ) + n ≤ 2 * Real.exp L by linarith)
    (show (0 : ℝ) ≤ 1 + n by positivity) (show 0 ≤ 4 * L by linarith)
  have h2 : Real.exp (2 * L) = Real.exp L * Real.exp L := by
    rw [show 2 * L = L + L by ring, Real.exp_add]
  have h3 : Real.exp (3 * L) = Real.exp L * Real.exp (2 * L) := by
    rw [show 3 * L = L + 2 * L by ring, Real.exp_add]
  have h26 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by norm_num)
  calc
    _ ≤ 9 * Real.exp (2 * L) := by rw [h2]; nlinarith
    _ ≤ Real.exp (3 * L) := by rw [h3]; exact mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

lemma activeStateVector_coefficient_budget {R n M : ℕ} (L : ℝ)
    (f : (Fin R → Finset (Fin n)) → ℝ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) (hR : (R : ℝ) ≤ 4 * L)
    (hf : ∀ b : Fin R → boundedActiveStates n M,
      |f (fun r => (b r).val)| ≤ Real.exp (L ^ 4)) :
    (∑ b : Fin R → boundedActiveStates n M, |f (fun r => (b r).val)|) ≤
      Real.exp (L ^ 5) := by
  apply (activeStateVector_coefficient_mass f (Real.exp (L ^ 4)) (Real.exp_pos _).le hf).trans
  calc
    _ ≤ Real.exp (L ^ 4) * Real.exp (L ^ 4) :=
      mul_le_mul_of_nonneg_right (active_state_family_cost L n M R hL hn hM hR) (Real.exp_pos _).le
    _ = Real.exp (2 * L ^ 4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ L by linarith)
        (pow_nonneg (show 0 ≤ L by linarith) 4)
      calc
        2 * L ^ 4 ≤ L * L ^ 4 := ht
        _ = L ^ 5 := by ring

end TwoPointCorrelations
end MBoundsActiveStateVectors

section MBoundsDegreeThresholdCircuit
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace AC0Circuit

noncomputable def disjunction {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : AC0Circuit n :=
  .orGate (fun i : Fin (Fintype.card ι) => c ((Fintype.equivFin ι).symm i))

lemma disjunction_eval {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) (x : BooleanCube n) :
    (disjunction c).eval x = true ↔ ∃ i, (c i).eval x = true := by
  simp only [disjunction, eval, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨(Fintype.equivFin ι) i, by simpa only [Equiv.symm_apply_apply] using hi⟩

lemma disjunction_depth {ι : Type*} [Fintype ι] {n d : ℕ}
    (c : ι → AC0Circuit n) (hc : ∀ i, (c i).depth ≤ d) :
    (disjunction c).depth ≤ d + 1 := by
  simp only [disjunction, depth]
  have hh : (univ.sup fun i : Fin (Fintype.card ι) =>
      (c ((Fintype.equivFin ι).symm i)).depth) ≤ d :=
    Finset.sup_le (fun i _ => hc _)
  omega

lemma disjunction_size {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : (disjunction c).size = 1 + ∑ i, (c i).size := by
  simp only [disjunction, size]
  congr 1
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => (c i).size)

end AC0Circuit

noncomputable def degreeSubsetCircuit {n : ℕ} (S : Finset (Fin n)) : AC0Circuit n :=
  AC0Circuit.conjunction (fun i : S => .literal i.val true)

lemma degreeSubsetCircuit_eval {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    (degreeSubsetCircuit S).eval x = true ↔ S ⊆ activeState x := by
  rw [degreeSubsetCircuit, AC0Circuit.conjunction_eval]
  simp only [AC0Circuit.eval, ite_true]
  constructor
  · intro h i hi
    exact mem_filter.mpr ⟨mem_univ i, h ⟨i, hi⟩⟩
  · intro h i
    exact (mem_filter.mp (h i.property)).2

lemma degreeSubsetCircuit_depth {n : ℕ} (S : Finset (Fin n)) :
    (degreeSubsetCircuit S).depth ≤ 1 :=
  AC0Circuit.conjunction_depth _ (fun _ => Nat.le_refl 0)

lemma degreeSubsetCircuit_size {n : ℕ} (S : Finset (Fin n)) :
    (degreeSubsetCircuit S).size = 1 + S.card := by
  simp [degreeSubsetCircuit, AC0Circuit.conjunction_size, AC0Circuit.size]

noncomputable def degreeThresholdCircuit (n r : ℕ) : AC0Circuit n :=
  AC0Circuit.disjunction (fun S : (univ : Finset (Fin n)).powersetCard r =>
    degreeSubsetCircuit S.val)

lemma degreeThresholdCircuit_eval (n r : ℕ) (x : BooleanCube n) :
    (degreeThresholdCircuit n r).eval x = true ↔ r ≤ (activeState x).card := by
  rw [degreeThresholdCircuit, AC0Circuit.disjunction_eval]
  constructor
  · rintro ⟨S, hS⟩
    have hsub := (degreeSubsetCircuit_eval S.val x).mp hS
    have hcard := (mem_powersetCard.mp S.property).2
    exact hcard ▸ card_le_card hsub
  · intro hr
    obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq hr
    refine ⟨⟨S, mem_powersetCard.mpr ⟨subset_univ S, hcard⟩⟩, ?_⟩
    exact (degreeSubsetCircuit_eval S x).mpr hsub

lemma degreeThresholdCircuit_depth (n r : ℕ) :
    (degreeThresholdCircuit n r).depth ≤ 2 :=
  AC0Circuit.disjunction_depth _ (fun S => degreeSubsetCircuit_depth S.val)

lemma degreeThresholdCircuit_size (n r : ℕ) :
    (degreeThresholdCircuit n r).size = 1 + n.choose r * (r + 1) := by
  rw [degreeThresholdCircuit, AC0Circuit.disjunction_size]
  have hs (S : (univ : Finset (Fin n)).powersetCard r) :
      (degreeSubsetCircuit S.val).size = r + 1 := by
    rw [degreeSubsetCircuit_size, (mem_powersetCard.mp S.property).2]
    omega
  simp only [hs, sum_const, card_univ, Fintype.card_coe, card_powersetCard,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

lemma degreeThresholdCircuit_size_le (n r : ℕ) :
    (degreeThresholdCircuit n r).size ≤ 1 + (r + 1) * (n + 1) ^ r := by
  rw [degreeThresholdCircuit_size]
  have hb : n.choose r ≤ (n + 1) ^ r :=
    (Nat.choose_le_pow n r).trans (Nat.pow_le_pow_left (Nat.le_succ n) r)
  simpa only [Nat.mul_comm] using Nat.add_le_add_left
    (Nat.mul_le_mul_right (r + 1) hb) 1

lemma degreeThresholdCircuit_real_eval (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : BooleanCube n) :
    (degreeThresholdCircuit n (⌊t⌋₊ + 1)).eval x = true ↔
      t < ((activeState x).card : ℝ) := by
  rw [degreeThresholdCircuit_eval, ← Nat.lt_iff_add_one_le, Nat.floor_lt ht]

lemma degreeThresholdCircuit_size_exp (L : ℝ) (n r : ℕ)
    (hL : 2407 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (hr : (r : ℝ) ≤ 400 * Real.log L + 1) :
    ((degreeThresholdCircuit n r).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hrL : (r : ℝ) ≤ 401 * L := by nlinarith
  have hexp : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hn' : (n : ℝ) + 1 ≤ Real.exp (2 * L) := by
    rw [show 2 * L = L + L by ring, Real.exp_add]
    nlinarith
  have hmass : ((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r ≤
      Real.exp (1203 * L ^ 2) := by
    calc
      _ ≤ Real.exp (r : ℝ) * (Real.exp (2 * L)) ^ r :=
        mul_le_mul (Real.add_one_le_exp (r : ℝ))
          (pow_le_pow_left₀ (by positivity) hn' r) (by positivity) (by positivity)
      _ = Real.exp ((r : ℝ) * (1 + 2 * L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hmul := mul_le_mul_of_nonneg_right hrL
          (show 0 ≤ 1 + 2 * L by positivity)
        have hsq := mul_nonneg hL0 (show 0 ≤ L - 1 by linarith)
        nlinarith)
  have hsize : ((degreeThresholdCircuit n r).size : ℝ) ≤
      1 + ((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r := by
    exact_mod_cast degreeThresholdCircuit_size_le n r
  have hb : 1 ≤ Real.exp (1203 * L ^ 2) :=
    Real.one_le_exp (by positivity)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ 1 + Real.exp (1203 * L ^ 2) := by linarith [hsize, hmass]
    _ ≤ Real.exp (1 + 1203 * L ^ 2) := by
      rw [Real.exp_add]
      nlinarith
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hsq : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have hc := mul_nonneg (sq_nonneg L) (show 0 ≤ L - 1204 by linarith)
      nlinarith)

end TwoPointCorrelations
end MBoundsDegreeThresholdCircuit

section MBoundsEventualResidueComparison
namespace TwoPointCorrelations

open Finset Filter

theorem BravermanDepth22Input.eventually_residue_comparison (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n),
      c.depth ≤ 20 → (c.size : ℝ) ≤ Real.exp (L ^ 6) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N =>
          eventIndicator (residueCircuitEvent s coord test c)
            (fun i => (a + x.val : ZMod (s i)))) -
        uniformAverage (eventIndicator (residueCircuitEvent s coord test c))| ≤
          Real.exp (-(L ^ 10)) := by
  obtain ⟨K, C, hK, hC, hcompare⟩ := hBr.finite_residue_comparison
  let T := 17 * C + 1
  let A := T + 1002
  refine ⟨A, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_encoded_size_bound,
    eventually_bit_count_bound, eventually_braverman_budget K C,
    eventually_fourier_budget T A (by omega) (by omega),
    eventually_total_comparison_error] with L hL hsize hbits hbr hfourier herr
  intro m s _ hm hmexp hcop hs n coord test c hc hcsize a N hN
  let B := ⌈L ^ 15⌉₊
  let t := ⌈L ^ T⌉₊
  have hLone : 1 ≤ L := by linarith
  have hLp : 0 ≤ L := by linarith
  have hBone : 0 < B := by
    have hBbound := (ceil_pow_bounds hLone 15).1
    have hone : (1 : ℝ) ≤ L ^ 15 := one_le_pow₀ hLone
    have hBp : (0 : ℝ) < B := by dsimp only [B]; linarith
    exact_mod_cast hBp
  have hBsize0 : ((encodeResidueCircuit s B coord test c).size : ℝ) ≤
      (1 + (2 : ℝ) ^ B * (1 + B)) * c.size := by
    exact_mod_cast encodeResidueCircuit_size (B := B) s coord test c
  have hBsize : ((encodeResidueCircuit s B coord test c).size : ℝ) ≤ Real.exp (L ^ 17) :=
    hBsize0.trans (hsize B rfl c.size hcsize)
  have hBsizeone : (1 : ℝ) ≤ (encodeResidueCircuit s B coord test c).size := by
    exact_mod_cast (encodeResidueCircuit s B coord test c).size_pos
  have ht := hbr (encodeResidueCircuit s B coord test c).size hBsizeone hBsize
  have hnbits := hbits m B hmexp rfl
  have hfour := hfourier t (m * B) N rfl hnbits hN
  have hNpos : 0 < N := by
    have hNp : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast hNp
  have heps : Real.exp (-(L ^ 11)) ≤ 1 / 2 := by
    have hone : (1 : ℝ) ≤ L ^ 11 := one_le_pow₀ hLone
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      (he.trans (Real.exp_le_exp.mpr hone))).trans_eq (by norm_num)
  have hb := hcompare m B (Nat.mul_pos hm hBone) s hcop n coord test c hc
    (Real.exp (-(L ^ 11))) (Real.exp_pos _) heps t ht a N hNpos (Real.exp L)
    (Real.exp (-(L ^ 11))) (Real.one_le_exp hLp) hs hfour
  have hsum : (∑ i : Fin m, (s i : ℝ)) ≤ Real.exp (3 * L) := by
    have hbound : (∑ i : Fin m, (s i : ℝ)) ≤ m * Real.exp L := by
      calc
        _ ≤ ∑ _i : Fin m, Real.exp L := sum_le_sum (fun i _ => hs i)
        _ = _ := by simp
    have hE : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp hLp
    have hE2 : (2 : ℝ) ≤ Real.exp L := by
      linarith [Real.add_one_le_exp L]
    calc
      _ ≤ (Real.exp L + 1) * Real.exp L :=
        hbound.trans (mul_le_mul_of_nonneg_right hmexp (Real.exp_pos _).le)
      _ ≤ Real.exp L * Real.exp L * Real.exp L := by nlinarith
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  apply hb.trans
  simpa only [← sum_div, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc] using herr B rfl _ hsum

theorem BravermanDepth22Input.eventually_scalar_residue_comparison
    (hBr : BravermanDepth22Input) (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (ι : Type) [Fintype ι] (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (c : ι → AC0Circuit n) (coeff : ι → ℝ),
      (∀ i, (c i).depth ≤ 20) → (∀ i, ((c i).size : ℝ) ≤ Real.exp (L ^ 6)) →
      (∑ i, |coeff i|) ≤ Real.exp (C * L ^ 5) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N => ∑ i, coeff i *
          eventIndicator (residueCircuitEvent s coord test (c i))
            (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage (fun r => ∑ i, coeff i *
          eventIndicator (residueCircuitEvent s coord test (c i)) r)| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hevent⟩ := hBr.eventually_residue_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hevent, eventually_scalar_error C hC] with L hevent herror
  intro m s _ hm hmexp hcop hs ι _ n coord test c coeff hc hsize hcoeff a N hN
  have hb := scalar_average_comparison_uniform
    (fun i (x : Fin N) => eventIndicator (residueCircuitEvent s coord test (c i))
      (fun j => (a + x.val : ZMod (s j))))
    (fun i r => eventIndicator (residueCircuitEvent s coord test (c i)) r)
    coeff (Real.exp (-(L ^ 10)))
    (fun i => hevent m s hm hmexp hcop hs n coord test (c i) (hc i) (hsize i) a N hN)
  exact hb.trans ((mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans herror)

end TwoPointCorrelations
end MBoundsEventualResidueComparison

section MBoundsActiveStateComparison
namespace TwoPointCorrelations

open Finset Filter

theorem BravermanDepth22Input.eventually_active_state_comparison (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (R n Ninput M : ℕ), (n : ℝ) ≤ Real.exp L →
      (M : ℝ) ≤ 400 * Real.log L → (R : ℝ) ≤ 4 * L →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (index : Fin R → Fin n → Fin Ninput)
        (f : (Fin R → Finset (Fin n)) → ℝ),
      (∀ b : Fin R → boundedActiveStates n M,
        |f (fun r => (b r).val)| ≤ Real.exp (L ^ 4)) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := residueCircuitInputs s coord test z
        if ∀ r, (activeState (fun i => bits (index r i))).card ≤ M
        then f (fun r => activeState (fun i => bits (index r i))) else 0
      |uniformAverage (fun x : Fin N => F (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hscalar⟩ := hBr.eventually_scalar_residue_comparison 1 (by norm_num)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hscalar, eventually_ge_atTop (4800 : ℝ)] with L hscalar hL
  intro m s _ hm hmexp hcop hs R n Ninput M hn hM hR coord test index f hf a N hN
  let c := fun b : Fin R → boundedActiveStates n M =>
    activeStateVectorCircuit index (fun r => (b r).val)
  let coeff := fun b : Fin R → boundedActiveStates n M => f (fun r => (b r).val)
  have hb := hscalar m s hm hmexp hcop hs _ Ninput coord test c coeff
    (fun b => (activeStateVectorCircuit_depth index _).trans (by norm_num))
    (fun b => activeStateVector_size_budget L index _ (by linarith) hn hR)
    (by simpa only [one_mul] using activeStateVector_coefficient_budget L f hL hn hM hR hf)
    a N hN
  have hexpand (z : ∀ j, ZMod (s j)) :
      (if ∀ r, (activeState (fun i => residueCircuitInputs s coord test z (index r i))).card ≤ M
        then f (fun r => activeState (fun i => residueCircuitInputs s coord test z (index r i))) else 0) =
        ∑ b : Fin R → boundedActiveStates n M, coeff b *
          eventIndicator (residueCircuitEvent s coord test (c b)) z :=
    activeStateVector_scalar_expansion M index f (residueCircuitInputs s coord test z)
  dsimp only
  simpa only [← hexpand] using hb

end TwoPointCorrelations
end MBoundsActiveStateComparison

section MBoundsSelfAdjointPath
open Filter

namespace TwoPointCorrelations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]

noncomputable def leastRayleigh (T : E →L[ℂ] E) : ℝ :=
  ⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient x

omit [Nontrivial E] in
lemma rayleigh_bddBelow (T : E →L[ℂ] E) :
    BddBelow (Set.range fun x : {x : E // x ≠ 0} => T.rayleighQuotient x) := by
  refine ⟨-‖T‖, ?_⟩
  rintro y ⟨x, rfl⟩
  exact (abs_le.mp (T.rayleighQuotient_le_norm x)).1

omit [Nontrivial E] in
lemma leastRayleigh_le (T : E →L[ℂ] E) (x : E) (hx : x ≠ 0) :
    leastRayleigh T ≤ T.rayleighQuotient x :=
  ciInf_le (rayleigh_bddBelow T) ⟨x, hx⟩

lemma leastRayleigh_le_add_norm (T S : E →L[ℂ] E) :
    leastRayleigh T ≤ leastRayleigh S + ‖T - S‖ := by
  let : Nonempty {x : E // x ≠ 0} := ⟨⟨Classical.choose (exists_ne (0 : E)),
    Classical.choose_spec (exists_ne (0 : E))⟩⟩
  have hpoint (x : {x : E // x ≠ 0}) :
      leastRayleigh T - ‖T - S‖ ≤ S.rayleighQuotient x := by
    have ht := leastRayleigh_le T x x.property
    have hb := (abs_le.mp ((T - S).rayleighQuotient_le_norm x)).2
    have heq : (T - S).rayleighQuotient x =
        T.rayleighQuotient x - S.rayleighQuotient x := by
      simp [sub_eq_add_neg, ContinuousLinearMap.rayleighQuotient_add]
    rw [heq] at hb
    linarith
  have hi : leastRayleigh T - ‖T - S‖ ≤ leastRayleigh S := le_ciInf hpoint
  linarith

lemma leastRayleigh_lipschitz : LipschitzWith 1 (leastRayleigh (E := E)) := by
  apply LipschitzWith.of_dist_le_mul
  intro T S
  have hTS := leastRayleigh_le_add_norm T S
  have hST := leastRayleigh_le_add_norm S T
  rw [norm_sub_rev S T] at hST
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

@[simp] lemma leastRayleigh_id : leastRayleigh (ContinuousLinearMap.id ℂ E) = 1 := by
  let : Nonempty {x : E // x ≠ 0} := ⟨⟨Classical.choose (exists_ne (0 : E)),
    Classical.choose_spec (exists_ne (0 : E))⟩⟩
  have hpoint (x : {x : E // x ≠ 0}) :
      (ContinuousLinearMap.id ℂ E).rayleighQuotient x = 1 := by
    have hn : ‖(x : E)‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr x.property)
    simp only [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.id_apply,
      inner_self_eq_norm_sq_to_K]
    norm_cast
    exact div_self hn
  simp [leastRayleigh, hpoint]

lemma leastRayleigh_ne_zero [FiniteDimensional ℂ E] (T : E →L[ℂ] E)
    (hself : T.IsSymmetric) (hinj : Function.Injective T) : leastRayleigh T ≠ 0 := by
  intro hz
  have heig := hself.hasEigenvalue_iInf_of_finiteDimensional
  change Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) (leastRayleigh T : ℂ) at heig
  rw [hz, Complex.ofReal_zero] at heig
  obtain ⟨x, hx, hxne⟩ := heig.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hx
  have hzero : T x = T 0 := by simpa using hx
  exact hxne (hinj hzero)

theorem selfAdjoint_path_positive [FiniteDimensional ℂ E]
    (F : ℝ → E →L[ℂ] E) (a b : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn F (Set.Icc a b)) (hstart : F a = ContinuousLinearMap.id ℂ E)
    (hself : ∀ t ∈ Set.Icc a b, (F t).IsSymmetric)
    (hinj : ∀ t ∈ Set.Icc a b, Function.Injective (F t)) :
    ∀ x : E, x ≠ 0 → 0 < (inner ℂ (F b x) x).re := by
  have hc : ContinuousOn (fun t => leastRayleigh (F t)) (Set.Icc a b) :=
    leastRayleigh_lipschitz.continuous.comp_continuousOn hcont
  have hstart' : leastRayleigh (F a) = 1 := by rw [hstart, leastRayleigh_id]
  have hend : 0 < leastRayleigh (F b) := by
    by_contra! hn
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' hab hc
      (show (0 : ℝ) ∈ Set.Icc (leastRayleigh (F b)) (leastRayleigh (F a)) by
        exact ⟨hn, by rw [hstart']; norm_num⟩)
    exact leastRayleigh_ne_zero (F t) (hself t ht) (hinj t ht) heq
  intro x hx
  have hr : 0 < (F b).rayleighQuotient x := hend.trans_le (leastRayleigh_le (F b) x hx)
  have hn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact (div_pos_iff_of_pos_right hn).mp hr

end TwoPointCorrelations
end MBoundsSelfAdjointPath

end DyadicChowlaOai007
