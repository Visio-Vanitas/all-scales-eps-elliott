import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai07
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai08
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Prod

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai09: 16 source units.
-/

namespace DyadicChowlaOai007

section MBoundsPrimeSupplyGeometry
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def primeSupplyEndpoint (A W : ℝ) (i : ℕ) : ℝ :=
  A * Real.exp (6 * W * i)

noncomputable def centeredPrimeSupply (E : Finset ℕ) (A W : ℝ) (i : ℕ) : Finset ℕ :=
  modFivePrimeBand E true (Real.exp (primeSupplyEndpoint A W i))
    (Real.exp (primeSupplyEndpoint A W (i + 1)))

noncomputable def paddingPrimeSupply (E : Finset ℕ) (L : ℝ) : Finset ℕ :=
  deletedModFivePrimes E false (Real.exp L)

lemma primeSupplyEndpoint_zero (A W : ℝ) : primeSupplyEndpoint A W 0 = A := by
  simp [primeSupplyEndpoint]

lemma primeSupplyEndpoint_succ (A W : ℝ) (i : ℕ) :
    primeSupplyEndpoint A W (i + 1) = primeSupplyEndpoint A W i * Real.exp (6 * W) := by
  unfold primeSupplyEndpoint
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
  ring

lemma primeSupplyEndpoint_mono (A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Monotone (primeSupplyEndpoint A W) := by
  intro i j hij
  unfold primeSupplyEndpoint
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity)

lemma centeredPrimeSupply_mem {E : Finset ℕ} {A W : ℝ} {i p : ℕ}
    (hp : p ∈ centeredPrimeSupply E A W i) :
    p.Prime ∧ p % 5 = 1 ∧ p ∉ E ∧
      primeSupplyEndpoint A W i < Real.log p ∧
      Real.log p ≤ primeSupplyEndpoint A W (i + 1) := by
  obtain ⟨hlo, hhi, hs, he⟩ := (modFivePrimeBand_mem (Real.exp_pos _).le
    (Real.exp_pos _).le).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hs.1.pos
  refine ⟨hs.1, hs.2, he, ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlo
  · simpa only [Real.log_exp] using Real.log_le_log hp0 hhi

lemma centeredPrimeSupply_pairwise_disjoint (E : Finset ℕ) (A W : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Pairwise (fun i j => Disjoint (centeredPrimeSupply E A W i) (centeredPrimeSupply E A W j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := centeredPrimeSupply_mem hpi
  have hj := centeredPrimeSupply_mem hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh := primeSupplyEndpoint_mono A W hA hW (Nat.succ_le_of_lt hlt)
    linarith [hi.2.2.2.2, hj.2.2.2.1]
  · have hh := primeSupplyEndpoint_mono A W hA hW (Nat.succ_le_of_lt hgt)
    linarith [hj.2.2.2.2, hi.2.2.2.1]

lemma centered_padding_disjoint (E : Finset ℕ) (A W L : ℝ) (i : ℕ) :
    Disjoint (centeredPrimeSupply E A W i) (paddingPrimeSupply E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hpc := (centeredPrimeSupply_mem hp).2.1
  have hqc := (mem_filter.mp (mem_sdiff.mp hq).1).2.2
  exact hqc hpc

lemma centeredPrimeSupply_global_bounds {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) {J i p : ℕ} (hi : i < J)
    (hL : primeSupplyEndpoint A W J ≤ L) (hp : p ∈ centeredPrimeSupply E A W i) :
    Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  have hh := centeredPrimeSupply_mem hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hh.1.pos
  have hlo : A < Real.log p := by
    have hmono := primeSupplyEndpoint_mono A W hA hW (Nat.zero_le i)
    rw [primeSupplyEndpoint_zero] at hmono
    exact hmono.trans_lt hh.2.2.2.1
  have hhi : Real.log p ≤ L := hh.2.2.2.2.trans
    ((primeSupplyEndpoint_mono A W hA hW (Nat.succ_le_of_lt hi)).trans hL)
  constructor
  · simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hlo
  · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hhi

lemma primeSupplyEndpoint_sum_lt (A W : ℝ) (hA : 0 < A) (hW : 1 ≤ W) (J : ℕ) :
    (∑ i ∈ range J, primeSupplyEndpoint A W (i + 1)) < 2 * primeSupplyEndpoint A W J := by
  have hratio : 2 ≤ Real.exp (6 * W) := by
    linarith [Real.add_one_le_exp (6 * W)]
  induction J with
  | zero => simp [primeSupplyEndpoint, hA]
  | succ J ih =>
    have he : 0 ≤ primeSupplyEndpoint A W J := by unfold primeSupplyEndpoint; positivity
    have hstep : 2 * primeSupplyEndpoint A W J ≤ primeSupplyEndpoint A W (J + 1) := by
      rw [primeSupplyEndpoint_succ]
      nlinarith [mul_le_mul_of_nonneg_right hratio he]
    rw [sum_range_succ]
    linarith

lemma centeredPrimeSupply_tuple_log_bound {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 < A) (hW : 1 ≤ W) {J : ℕ} (hL : primeSupplyEndpoint A W J ≤ L)
    (p : Fin J → ℕ) (hp : ∀ i : Fin J, p i ∈ centeredPrimeSupply E A W i.val) :
    Real.log ((∏ i, p i : ℕ) : ℝ) < 2 * L := by
  have hlog : Real.log ((∏ i, p i : ℕ) : ℝ) = ∑ i, Real.log (p i : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (centeredPrimeSupply_mem (hp i)).1.ne_zero
  rw [hlog]
  calc
    _ ≤ ∑ i : Fin J, primeSupplyEndpoint A W (i.val + 1) :=
      sum_le_sum (fun i _ => (centeredPrimeSupply_mem (hp i)).2.2.2.2)
    _ = ∑ i ∈ range J, primeSupplyEndpoint A W (i + 1) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => primeSupplyEndpoint A W (i + 1)) J
    _ < 2 * primeSupplyEndpoint A W J := primeSupplyEndpoint_sum_lt A W hA hW J
    _ ≤ 2 * L := by linarith

theorem ModFiveThetaInput.centered_supplies (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ i : ℕ,
      (centeredPrimeSupply E A W i).Nonempty ∧
      W ≤ (∑ p ∈ centeredPrimeSupply E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ centeredPrimeSupply E A W i, 1 / (p : ℝ)) ≤ 2 * W := by
  obtain ⟨A₀, hA₀, hmass⟩ := hP.centered_band_mass E W hW
  refine ⟨A₀, hA₀, fun A hA i => ?_⟩
  have hA0 : 0 ≤ A := (zero_le_one.trans hA₀).trans hA
  have hlower : A₀ ≤ primeSupplyEndpoint A W i := by
    calc
      A₀ ≤ A := hA
      _ = primeSupplyEndpoint A W 0 := (primeSupplyEndpoint_zero A W).symm
      _ ≤ _ := primeSupplyEndpoint_mono A W hA0 hW.le (Nat.zero_le _)
  have hh := hmass (primeSupplyEndpoint A W i) hlower
  rw [← primeSupplyEndpoint_succ] at hh
  change W ≤ (∑ p ∈ centeredPrimeSupply E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ centeredPrimeSupply E A W i, 1 / (p : ℝ)) ≤ 2 * W at hh
  refine ⟨?_, hh⟩
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hh
  linarith [hh.1]

end TwoPointCorrelations
end MBoundsPrimeSupplyGeometry

section MBoundsPrimeSupplyScale
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def primeSupplyCount (W L : ℝ) : ℕ :=
  ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊

lemma primeSupplyScale_endpoint (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    primeSupplyEndpoint (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) ≤ L := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (primeSupplyCount W L : ℝ) ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W) :=
    Nat.floor_le (by positivity)
  have hj' := (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
  unfold primeSupplyEndpoint
  calc
    _ = Real.exp (Real.log L * (199 / 200 : ℝ) + 6 * W * primeSupplyCount W L) := by
      rw [Real.rpow_def_of_pos hLp, Real.exp_add]
    _ ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr (by nlinarith)
    _ = L := Real.exp_log hLp

lemma eventually_primeSupplyCount_pos (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ primeSupplyCount W L := by
  filter_upwards [eventually_ge_atTop (Real.exp (1200 * W))] with L hL
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have hl : 1200 * W ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have hl0 : 0 ≤ Real.log L := le_trans (by positivity : (0 : ℝ) ≤ 1200 * W) hl
  unfold primeSupplyCount
  apply (Nat.le_floor_iff (by positivity : 0 ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W))).mpr
  norm_num
  apply (le_div_iff₀ (by positivity : 0 < 6 * W)).mpr
  linarith

theorem ModFiveThetaInput.eventually_actual_prime_supplies (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ primeSupplyCount W L ∧
      primeSupplyEndpoint (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) ≤ L ∧
      ∀ i : ℕ, (centeredPrimeSupply E (L ^ (199 / 200 : ℝ)) W i).Nonempty ∧
        W ≤ (∑ p ∈ centeredPrimeSupply E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ∧
        (∑ p ∈ centeredPrimeSupply E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ≤ 2 * W := by
  have hWp : 0 < W := zero_lt_one.trans_le hW
  obtain ⟨A₀, _, hmass⟩ := hP.centered_supplies E W hWp
  have hlarge := (tendsto_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop A₀)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_primeSupplyCount_pos W hWp,
    hlarge] with L hL hJ hA
  exact ⟨hJ, primeSupplyScale_endpoint W L hWp hL,
    hmass (L ^ (199 / 200 : ℝ)) hA⟩

end TwoPointCorrelations
end MBoundsPrimeSupplyScale

section MBoundsTraceDesignations
namespace TwoPointCorrelations

open Finset

variable {ι τ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

omit [Fintype ι] [DecidableEq ι] [Fintype A] in

lemma centered_occurrence_expansion [DecidableEq τ] (S : Finset τ)
    (label : τ → ι) (target : τ → A) (θ : ι → ℝ) (x : ι → A) :
    (∏ t ∈ S, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) =
      ∑ U ∈ S.powerset, ((-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t)) *
        ∏ t ∈ S \ U, if x (label t) = target t then (1 : ℝ) else 0 := by
  rw [Finset.prod_sub]
  apply sum_congr rfl
  intro U _
  ring

lemma centered_occurrence_expectation [DecidableEq τ] (μ : FiniteLaw (ι → A))
    (S : Finset τ) (label : τ → ι) (target : τ → A) (θ : ι → ℝ)
    (F : (ι → A) → ℝ) :
    μ.average (fun x =>
      (∏ t ∈ S, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) * F x) =
      ∑ U ∈ S.powerset, μ.average (fun x =>
        ((-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t)) *
          ((∏ t ∈ S \ U, if x (label t) = target t then (1 : ℝ) else 0) * F x)) := by
  simp only [FiniteLaw.average]
  simp_rw [centered_occurrence_expansion S label target θ, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro x _
  ring

lemma designated_residue_zero (μ : ι → FiniteLaw A) (S : Finset ι) (L : Finset τ)
    (label : τ → ι) (target : τ → A) (a : ι → A) (c : ℝ) (F : (ι → A) → ℝ)
    (hL : ¬LitConsistent L label target) :
    (FiniteLaw.independent μ).average (fun x => c *
      ((∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) *
        ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x))) = 0 := by
  simp only [lit_indicator_product_eq_zero L label target hL, zero_mul, mul_zero]
  exact FiniteLaw.average_const _ 0

theorem designated_residue_bound (μ : ι → FiniteLaw A) (S : Finset ι) (L : Finset τ)
    (label : τ → ι) (target : τ → A) (a base : ι → A) (c : ℝ) (F : (ι → A) → ℝ)
    (hL : LitConsistent L label target) (hSL : Disjoint S (L.image label)) :
    |(FiniteLaw.independent μ).average (fun x => c *
      ((∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) *
        ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x)))| ≤
      |c| * (∏ i ∈ L.image label, (μ i).weight (litForcedTarget L label target base i)) *
        (∏ i ∈ S, (μ i).weight (a i)) *
          (FiniteLaw.independent μ).average (fun x =>
            |selectedMixedDifference S a
              (fun x => F (forceCoordinates (L.image label) (litForcedTarget L label target base) x)) x|) := by
  simp_rw [lit_indicator_product L label target base hL]
  rw [FiniteLaw.average_const_mul, abs_mul]
  calc
    _ ≤ |c| * ((∏ i ∈ L.image label, (μ i).weight (litForcedTarget L label target base i)) *
        (∏ i ∈ S, (μ i).weight (a i)) *
          (FiniteLaw.independent μ).average (fun x =>
            |selectedMixedDifference S a
              (fun x => F (forceCoordinates (L.image label) (litForcedTarget L label target base) x)) x|)) :=
      mul_le_mul_of_nonneg_left (FiniteLaw.selected_designation_bound μ S (L.image label) hSL a
        (litForcedTarget L label target base) F) (abs_nonneg c)
    _ = _ := by ring

end TwoPointCorrelations
end MBoundsTraceDesignations

section MBoundsDesignationWeights
namespace TwoPointCorrelations

open Finset

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]

lemma product_grouped_by_label (S : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ t ∈ S, θ (label t)) = ∏ i, θ i ^ (S.filter (fun t => label t = i)).card := by
  rw [← prod_fiberwise' S label θ]
  simp only [prod_const]

omit [Fintype ι] in
lemma mem_label_image_iff_count_pos (S : Finset τ) (label : τ → ι) (i : ι) :
    i ∈ S.image label ↔ 0 < (S.filter (fun t => label t = i)).card := by
  rw [card_pos, filter_nonempty_iff]
  exact mem_image

lemma label_image_product (S : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ i ∈ S.image label, θ i) =
      ∏ i, θ i ^ (if (S.filter (fun t => label t = i)).card = 0 then 0 else 1) := by
  have he : (∏ i ∈ S.image label, θ i) =
      ∏ i, if i ∈ S.image label then θ i else 1 := by
    rw [← prod_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
  rw [he]
  apply prod_congr rfl
  intro i _
  have hi := mem_label_image_iff_count_pos S label i
  by_cases hc : (S.filter (fun t => label t = i)).card = 0
  · have hn : i ∉ S.image label := by simpa [hc] using hi
    simp [hc, hn]
  · have hm : i ∈ S.image label := hi.mpr (Nat.pos_of_ne_zero hc)
    simp [hc, hm]

lemma designated_weight_exponents (L U : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ t ∈ U, θ (label t)) * (∏ i ∈ L.image label, θ i) =
      ∏ i, θ i ^ litReciprocalExponent
        (L.filter (fun t => label t = i)).card (U.filter (fun t => label t = i)).card := by
  rw [product_grouped_by_label, label_image_product, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma absolute_unlit_coefficient (U : Finset τ) (label : τ → ι) (θ : ι → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) :
    |(-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t)| = ∏ t ∈ U, θ (label t) := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_of_nonneg (prod_nonneg (fun t _ => hθ (label t)))

theorem designated_reciprocal_extra_bound (L U : Finset τ) (label : τ → ι)
    (p : ι → ℝ) (H : ℝ)
    (hcount : ∀ i, 2 ≤ (L.filter (fun t => label t = i)).card +
      (U.filter (fun t => label t = i)).card)
    (hH : 0 < H) (hp : ∀ i, H ≤ p i) :
    (∏ t ∈ U, (p (label t))⁻¹) * (∏ i ∈ L.image label, (p i)⁻¹) ≤
      (∏ i, (p i)⁻¹) * H⁻¹ ^
        (∑ i, extraReciprocalExponent (L.filter (fun t => label t = i)).card
          (U.filter (fun t => label t = i)).card) := by
  rw [designated_weight_exponents L U label (fun i => (p i)⁻¹)]
  exact lit_reciprocal_product_bound _ _ p H hcount hH hp

theorem designated_all_reciprocal_bound (S : Finset ι) (L U : Finset τ)
    (label : τ → ι) (p : ι → ℝ) (H : ℝ)
    (hzero : ∀ i ∈ S, (L.filter (fun t => label t = i)).card = 0 ∧
      (U.filter (fun t => label t = i)).card = 0)
    (hcount : ∀ i ∉ S, 2 ≤ (L.filter (fun t => label t = i)).card +
      (U.filter (fun t => label t = i)).card)
    (hH : 0 < H) (hp : ∀ i, H ≤ p i) :
    (∏ t ∈ U, (p (label t))⁻¹) * (∏ i ∈ L.image label, (p i)⁻¹) *
        (∏ i ∈ S, (p i)⁻¹) ≤
      (∏ i, (p i)⁻¹) * H⁻¹ ^
        (∑ i, extraReciprocalExponent (L.filter (fun t => label t = i)).card
          (U.filter (fun t => label t = i)).card) := by
  let E : ι → ℕ := fun i => extraReciprocalExponent
    (L.filter (fun t => label t = i)).card (U.filter (fun t => label t = i)).card
  have hs : (∏ i ∈ S, (p i)⁻¹) =
      ∏ i, (p i)⁻¹ ^ (if i ∈ S then 1 else 0) := by
    calc
      _ = ∏ i, if i ∈ S then (p i)⁻¹ else 1 := by
        rw [← prod_filter]
        simp
      _ = _ := by
        apply prod_congr rfl
        intro i _
        split_ifs <;> simp
  have he (i : ι) : litReciprocalExponent
      (L.filter (fun t => label t = i)).card (U.filter (fun t => label t = i)).card +
        (if i ∈ S then 1 else 0) = E i + 1 := by
    by_cases hi : i ∈ S
    · rcases hzero i hi with ⟨hl, hu⟩
      simp only [E, hl, hu, ite_eq_left hi, extraReciprocalExponent, litReciprocalExponent]
      norm_num
    · have hpos := litReciprocalExponent_pos _ _ (hcount i hi)
      simp only [hi, ite_false, add_zero]
      dsimp [E, extraReciprocalExponent]
      omega
  have hf : (∏ t ∈ U, (p (label t))⁻¹) * (∏ i ∈ L.image label, (p i)⁻¹) *
      (∏ i ∈ S, (p i)⁻¹) = (∏ i, (p i)⁻¹) * ∏ i, (p i)⁻¹ ^ E i := by
    rw [designated_weight_exponents L U label (fun i => (p i)⁻¹), hs,
      ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← pow_add, he, pow_succ]
    ring
  rw [hf, ← prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left
  · apply prod_le_prod₀
    · intro i _
      exact pow_nonneg (inv_nonneg.mpr (hH.trans_le (hp i)).le) _
    · intro i _
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hH.trans_le (hp i)).le)
        (inv_anti₀ hH (hp i)) _
  · exact prod_nonneg (fun i _ => inv_nonneg.mpr (hH.trans_le (hp i)).le)

end TwoPointCorrelations
end MBoundsDesignationWeights

section MBoundsActualDesignations
namespace TwoPointCorrelations

open Finset

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]

def nonsingletonLitSlots (label : τ → ι) (lit : τ → Bool) : Finset τ :=
  univ.filter (fun t => label t ∈ nonsingletonLabels label ∧ lit t = true)

def nonsingletonUnlitSlots (label : τ → ι) (lit : τ → Bool) : Finset τ :=
  univ.filter (fun t => label t ∈ nonsingletonLabels label ∧ lit t = false)

lemma nonsingleton_lit_fiber (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (nonsingletonLitSlots label lit).filter (fun t => label t = i) =
      if i ∈ nonsingletonLabels label then litOccurrences label lit i else ∅ := by
  classical
  ext t
  by_cases ht : label t = i <;> by_cases hi : i ∈ nonsingletonLabels label <;>
    simp [nonsingletonLitSlots, litOccurrences, labelOccurrences, ht, hi]

lemma nonsingleton_unlit_fiber (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (nonsingletonUnlitSlots label lit).filter (fun t => label t = i) =
      if i ∈ nonsingletonLabels label then unlitOccurrences label lit i else ∅ := by
  classical
  ext t
  by_cases ht : label t = i <;> by_cases hi : i ∈ nonsingletonLabels label <;>
    simp [nonsingletonUnlitSlots, unlitOccurrences, labelOccurrences, ht, hi]

lemma singleton_not_nonsingleton (label : τ → ι) (i : ι)
    (hi : i ∈ singletonLabels label) : i ∉ nonsingletonLabels label := by
  have hc := (mem_filter.mp hi).2
  simp only [nonsingletonLabels, mem_filter, mem_univ, true_and, hc]
  omega

lemma nonsingleton_of_used_not_singleton (label : τ → ι) (i : ι)
    (hused : 0 < (labelOccurrences label i).card) (hi : i ∉ singletonLabels label) :
    i ∈ nonsingletonLabels label := by
  have hn : (labelOccurrences label i).card ≠ 1 := by
    simpa only [singletonLabels, mem_filter, mem_univ, true_and] using hi
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

lemma nonsingleton_unlit_card (label : τ → ι) (lit : τ → Bool) :
    (nonsingletonUnlitSlots label lit).card =
      ∑ i : nonsingletonLabels label, (unlitOccurrences label lit i.val).card := by
  rw [nonsingletonUnlitSlots, unlit_slot_count]
  exact (sum_coe_sort _ _).symm

theorem actual_designation_reciprocal_bound (label : τ → ι) (lit : τ → Bool)
    (hused : ∀ i, 0 < (labelOccurrences label i).card)
    (p : ι → ℝ) (H : ℝ) (hH : 0 < H) (hp : ∀ i, H ≤ p i) :
    (∏ t ∈ nonsingletonUnlitSlots label lit, (p (label t))⁻¹) *
      (∏ i ∈ (nonsingletonLitSlots label lit).image label, (p i)⁻¹) *
      (∏ i ∈ singletonLabels label, (p i)⁻¹) ≤
        (∏ i, (p i)⁻¹) * H⁻¹ ^
          (∑ i : nonsingletonLabels label,
            extraReciprocalExponent (litOccurrences label lit i.val).card
              (unlitOccurrences label lit i.val).card) := by
  classical
  have hzero (i : ι) (hi : i ∈ singletonLabels label) :
      ((nonsingletonLitSlots label lit).filter (fun t => label t = i)).card = 0 ∧
      ((nonsingletonUnlitSlots label lit).filter (fun t => label t = i)).card = 0 := by
    simp only [nonsingleton_lit_fiber, nonsingleton_unlit_fiber,
      ite_eq_right (singleton_not_nonsingleton label i hi), card_empty, and_self]
  have hm (i : ι) (hi : i ∉ singletonLabels label) :
      2 ≤ ((nonsingletonLitSlots label lit).filter (fun t => label t = i)).card +
        ((nonsingletonUnlitSlots label lit).filter (fun t => label t = i)).card := by
    have hns := nonsingleton_of_used_not_singleton label i (hused i) hi
    simp only [nonsingleton_lit_fiber, nonsingleton_unlit_fiber, ite_eq_left hns]
    rw [lit_unlit_count]
    exact (mem_filter.mp hns).2
  have hs : (∑ i, extraReciprocalExponent
      ((nonsingletonLitSlots label lit).filter (fun t => label t = i)).card
      ((nonsingletonUnlitSlots label lit).filter (fun t => label t = i)).card) =
      ∑ i : nonsingletonLabels label,
        extraReciprocalExponent (litOccurrences label lit i.val).card
          (unlitOccurrences label lit i.val).card := by
    calc
      _ = ∑ i ∈ nonsingletonLabels label, extraReciprocalExponent
          ((nonsingletonLitSlots label lit).filter (fun t => label t = i)).card
          ((nonsingletonUnlitSlots label lit).filter (fun t => label t = i)).card := by
        apply (sum_subset (subset_univ _) ?_).symm
        intro i _ hi
        simp [nonsingleton_lit_fiber, nonsingleton_unlit_fiber, hi,
          extraReciprocalExponent, litReciprocalExponent]
      _ = ∑ i ∈ nonsingletonLabels label,
          extraReciprocalExponent (litOccurrences label lit i).card
            (unlitOccurrences label lit i).card := by
        apply sum_congr rfl
        intro i hi
        simp only [nonsingleton_lit_fiber, nonsingleton_unlit_fiber, ite_eq_left hi]
      _ = _ := (sum_coe_sort _ _).symm
  simpa only [hs] using designated_all_reciprocal_bound (singletonLabels label)
    (nonsingletonLitSlots label lit) (nonsingletonUnlitSlots label lit) label p H hzero hm hH hp

end TwoPointCorrelations
end MBoundsActualDesignations

section MBoundsTriangleKernel
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def triangleKernel (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (t * x)

lemma triangleKernel_zero : triangleKernel 0 = 1 / 2 := by
  unfold triangleKernel
  simp only [mul_zero, Real.cos_zero, mul_one]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun t : ℝ => t)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
  norm_num [integral_id]

lemma triangleKernel_eq {x : ℝ} (hx : x ≠ 0) : triangleKernel x = (1 - Real.cos x) / x ^ 2 := by
  let F : ℝ → ℝ := fun t => (1 - t) * Real.sin (t * x) / x - Real.cos (t * x) / x ^ 2
  have hF (t : ℝ) : HasDerivAt F ((1 - t) * Real.cos (t * x)) t := by
    have hs := (Real.hasDerivAt_sin (t * x)).comp t ((hasDerivAt_id t).mul_const x)
    have hc := (Real.hasDerivAt_cos (t * x)).comp t ((hasDerivAt_id t).mul_const x)
    have hh := ((((hasDerivAt_id t).const_sub 1).mul hs).div_const x).sub (hc.div_const (x ^ 2))
    convert hh using 1
    · rfl
    · simp only [Function.comp_apply, id_eq]
      field_simp
      ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ Set.uIcc (0 : ℝ) 1) => hF t)
    ((by fun_prop : Continuous (fun t : ℝ => (1 - t) * Real.cos (t * x))).intervalIntegrable _ _)
  change triangleKernel x = _ at hh
  simp [F] at hh
  rw [hh]
  ring

lemma triangleKernel_nonneg (x : ℝ) : 0 ≤ triangleKernel x := by
  by_cases hx : x = 0
  · rw [hx, triangleKernel_zero]; norm_num
  · rw [triangleKernel_eq hx]
    exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one x)) (sq_nonneg x)

lemma triangleKernel_unit_lower (x : ℝ) (hx : |x| ≤ 1) : 1 / 4 ≤ triangleKernel x := by
  have hmono : (∫ t in (0 : ℝ)..1, (1 - t) / 2) ≤ triangleKernel x := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous (fun t : ℝ => (1 - t) / 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => (1 - t) * Real.cos (t * x))).intervalIntegrable _ _)
    intro t ht
    have htx : |t * x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      simpa using mul_le_mul ht.2 hx (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1)
    have htx' := abs_le.mp htx
    have hsq : (t * x) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t * x) (by linarith : 0 ≤ 1 + t * x)]
    have hcos : 1 / 2 ≤ Real.cos (t * x) := by
      have hh := Real.one_sub_sq_div_two_le_cos (x := t * x)
      linarith
    have hh := mul_le_mul_of_nonneg_left hcos (sub_nonneg.mpr ht.2)
    nlinarith
  have hi : (∫ t in (0 : ℝ)..1, (1 - t) / 2) = 1 / 4 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (f := fun _ : ℝ => 1) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
    norm_num [integral_id]
  rwa [hi] at hmono

lemma FiniteLaw.average_triangleKernel {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (Z : Ω → ℝ) :
    μ.average (fun x => triangleKernel (Z x)) =
      ∫ t in (0 : ℝ)..1, (1 - t) * μ.average (fun x => Real.cos (t * Z x)) := by
  unfold FiniteLaw.average triangleKernel
  calc
    _ = ∑ x, ∫ t in (0 : ℝ)..1, μ.weight x * ((1 - t) * Real.cos (t * Z x)) := by
      apply sum_congr rfl
      intro x _
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ t in (0 : ℝ)..1, ∑ x, μ.weight x * ((1 - t) * Real.cos (t * Z x)) := by
      exact (intervalIntegral.integral_finsetSum (fun x _ =>
        (by fun_prop : Continuous (fun t : ℝ => μ.weight x * ((1 - t) * Real.cos (t * Z x)))).intervalIntegrable _ _)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      change (∑ x, μ.weight x * ((1 - t) * Real.cos (t * Z x))) =
        (1 - t) * ∑ x, μ.weight x * Real.cos (t * Z x)
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring

theorem FiniteLaw.unit_small_ball_le {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (Z : Ω → ℝ) :
    μ.probability (fun x => |Z x| ≤ 1) ≤
      4 * (∫ t in (0 : ℝ)..1, (1 - t) * μ.average (fun x => Real.cos (t * Z x))) := by
  calc
    _ ≤ μ.average (fun x => triangleKernel (Z x) * 4) := by
      apply μ.average_mono
      intro x
      by_cases hx : |Z x| ≤ 1
      · simp only [hx, ↓reduceIte]
        linarith [triangleKernel_unit_lower (Z x) hx]
      · simp only [hx, ↓reduceIte]
        exact mul_nonneg (triangleKernel_nonneg _) (by norm_num)
    _ = _ := by rw [μ.average_mul_const, μ.average_triangleKernel]; ring

end TwoPointCorrelations
end MBoundsTriangleKernel

section MBoundsPowerSmallBall
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma padding_power_integral (L : ℝ) (hL : 0 < L) :
    (∫ t in (0 : ℝ)..1, (1 + L * t) ^ (-6 / 5 : ℝ)) ≤ 5 / L := by
  have hs := intervalIntegral.integral_comp_mul_add
    (a := (0 : ℝ)) (b := 1) (fun x : ℝ => x ^ (-6 / 5 : ℝ)) hL.ne' 1
  have he := integral_rpow (a := (1 : ℝ)) (b := L + 1) (r := (-6 / 5 : ℝ))
    (Or.inr ⟨by norm_num, by
      rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ L + 1)]
      simp only [Set.mem_Icc, not_and_or]
      left
      norm_num⟩)
  have he' : (∫ x in (1 : ℝ)..L + 1, x ^ (-6 / 5 : ℝ)) =
      5 * (1 - (L + 1) ^ (-1 / 5 : ℝ)) := by
    rw [he]
    norm_num
    ring
  have hi : (∫ t in (0 : ℝ)..1, (1 + L * t) ^ (-6 / 5 : ℝ)) =
      L⁻¹ * (5 * (1 - (L + 1) ^ (-1 / 5 : ℝ))) := by
    have hs' : (∫ t in (0 : ℝ)..1, (L * t + 1) ^ (-6 / 5 : ℝ)) =
        L⁻¹ * (∫ x in (1 : ℝ)..L + 1, x ^ (-6 / 5 : ℝ)) := by
      simpa only [mul_zero, zero_add, mul_one, smul_eq_mul] using hs
    rw [he'] at hs'
    simpa only [add_comm] using hs'
  have hp : 0 ≤ (L + 1) ^ (-1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [hi]
  calc
    _ ≤ L⁻¹ * 5 := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hL.le)
    _ = _ := by ring

theorem FiniteLaw.unit_small_ball_of_decay {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (Z : Ω → ℝ) (L C : ℝ) (hL : 0 < L) (hC : 0 ≤ C)
    (hchar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      μ.average (fun x => Real.cos (t * Z x)) ≤ C * (1 + L * t) ^ (-6 / 5 : ℝ)) :
    μ.probability (fun x => |Z x| ≤ 1) ≤ 20 * C / L := by
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + L * t := by
    have ht0 := ht.1
    positivity
  have hg : IntervalIntegrable (fun t : ℝ => C * (1 + L * t) ^ (-6 / 5 : ℝ)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := by norm_num)
    intro t ht
    have hpt := hp t ht
    have hc : ContinuousAt (fun t : ℝ => 1 + L * t) t := by fun_prop
    exact ((hc.rpow_const (Or.inl hpt.ne')).const_mul C).continuousWithinAt
  have hf : IntervalIntegrable
      (fun t : ℝ => (1 - t) * μ.average (fun x => Real.cos (t * Z x))) volume 0 1 := by
    unfold FiniteLaw.average
    exact (by fun_prop : Continuous
      (fun t : ℝ => (1 - t) * ∑ x, μ.weight x * Real.cos (t * Z x))).intervalIntegrable _ _
  have hm : (∫ t in (0 : ℝ)..1, (1 - t) * μ.average (fun x => Real.cos (t * Z x))) ≤
      C * (5 / L) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, C * (1 + L * t) ^ (-6 / 5 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num) hf hg
        intro t ht
        have hh := mul_le_mul_of_nonneg_left (hchar t ht) (sub_nonneg.mpr ht.2)
        have hn : 0 ≤ C * (1 + L * t) ^ (-6 / 5 : ℝ) :=
          mul_nonneg hC (Real.rpow_nonneg (hp t ht).le _)
        nlinarith [mul_nonneg ht.1 hn]
      _ = C * (∫ t in (0 : ℝ)..1, (1 + L * t) ^ (-6 / 5 : ℝ)) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (padding_power_integral L hL) hC
  apply (μ.unit_small_ball_le Z).trans
  calc
    _ ≤ 4 * (C * (5 / L)) := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = _ := by ring

theorem paddingDifference_small_ball (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (L C : ℝ) (hL : 0 < L)
    (hprime : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (3 / 4 : ℝ) * Real.log (1 + L * |t|) - C ≤ paddingOscillation Q t) :
    (paddingDifferenceLaw Q hQ).probability (fun x => |paddingDifferenceValue Q x| ≤ 1) ≤
      20 * Real.exp ((8 / 5 : ℝ) * C + 64 / 5) / L := by
  apply FiniteLaw.unit_small_ball_of_decay _ _ L _ hL (Real.exp_pos _).le
  intro t ht
  rw [paddingDifference_cosine]
  have hh := paddingCharacteristic_power_bound Q hQ L C t hL.le (hprime t ht)
  simpa only [abs_of_nonneg ht.1] using hh

end TwoPointCorrelations
end MBoundsPowerSmallBall

section MBoundsTriangularElimination
namespace TwoPointCorrelations

open Finset

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

def restoreCoordinate (i : ι) (a : A) (y : {j : ι // j ≠ i} → A) (j : ι) : A :=
  if h : j = i then a else y ⟨j, h⟩

omit [Fintype ι] [Fintype A] in
@[simp] lemma restoreCoordinate_same (i : ι) (a : A) (y : {j : ι // j ≠ i} → A) :
    restoreCoordinate i a y i = a := by simp [restoreCoordinate]

omit [Fintype ι] [Fintype A] in
@[simp] lemma restoreCoordinate_other (i : ι) (a : A) (y : {j : ι // j ≠ i} → A)
    (j : {j : ι // j ≠ i}) : restoreCoordinate i a y j = y j := by
  simp [restoreCoordinate, j.property]

omit [Fintype ι] [Fintype A] in
lemma restoreCoordinate_update (i : ι) (a b : A) (y : {j : ι // j ≠ i} → A) :
    Function.update (restoreCoordinate i a y) i b = restoreCoordinate i b y := by
  funext j
  by_cases hj : j = i <;> simp [restoreCoordinate, hj]

namespace FiniteLaw

lemma independent_weight_restore (μ : ι → FiniteLaw A) (i : ι)
    (a : A) (y : {j : ι // j ≠ i} → A) :
    (independent μ).weight (restoreCoordinate i a y) =
      (μ i).weight a * (independent (fun j : {j : ι // j ≠ i} => μ j)).weight y := by
  change (∏ j, (μ j).weight (restoreCoordinate i a y j)) = _
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
  rw [restoreCoordinate_same]
  congr 1
  rw [Finset.prod_subtype (p := fun j : ι => j ≠ i) (univ \ {i}) (by intro j; simp)]
  apply prod_congr rfl
  intro j _
  rw [restoreCoordinate_other]

lemma independent_average_one_coordinate (μ : ι → FiniteLaw A) (i : ι)
    (F : (ι → A) → ℝ) :
    (independent μ).average F =
      (independent (fun j : {j : ι // j ≠ i} => μ j)).average (fun y =>
        (μ i).average (fun a => F (restoreCoordinate i a y))) := by
  let e := Equiv.funSplitAt i A
  have he (a : A) (y : {j : ι // j ≠ i} → A) : e.symm (a, y) = restoreCoordinate i a y := by
    funext j
    by_cases hj : j = i <;> simp [e, Equiv.funSplitAt, Equiv.piSplitAt, restoreCoordinate, hj]
  calc
    _ = ∑ z : A × ({j : ι // j ≠ i} → A),
        (independent μ).weight (restoreCoordinate i z.1 z.2) * F (restoreCoordinate i z.1 z.2) := by
      simpa only [he, average] using (e.symm.sum_comp (fun x => (independent μ).weight x * F x)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [independent_weight_restore, average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro a _
      ring

theorem eliminate_coordinate [Nonempty A] (μ : ι → FiniteLaw A) (i : ι)
    (E F : (ι → A) → Prop) (δ : ℝ)
    (hE : ∀ x a, E (Function.update x i a) ↔ E x)
    (hF : ∀ x, (μ i).probability (fun a => F (Function.update x i a)) ≤ δ) :
    (independent μ).probability (fun x => E x ∧ F x) ≤
      δ * (independent μ).probability E := by
  classical
  let a₀ : A := Classical.choice inferInstance
  let ν := independent (fun j : {j : ι // j ≠ i} => μ j)
  have hE' (y : {j : ι // j ≠ i} → A) (a : A) :
      E (restoreCoordinate i a y) ↔ E (restoreCoordinate i a₀ y) := by
    simpa only [restoreCoordinate_update] using hE (restoreCoordinate i a₀ y) a
  have hF' (y : {j : ι // j ≠ i} → A) :
      (μ i).probability (fun a => F (restoreCoordinate i a y)) ≤ δ := by
    simpa only [restoreCoordinate_update] using hF (restoreCoordinate i a₀ y)
  have hrest : (independent μ).probability E =
      ν.average (fun y => if E (restoreCoordinate i a₀ y) then 1 else 0) := by
    rw [probability, independent_average_one_coordinate μ i]
    apply congrArg ν.average
    funext y
    simp only [hE']
    exact (μ i).average_const _
  rw [hrest, ← average_const_mul]
  unfold probability
  rw [independent_average_one_coordinate μ i]
  apply ν.average_mono
  intro y
  by_cases hy : E (restoreCoordinate i a₀ y)
  · simpa only [probability, hE', hy, true_and, ite_true, mul_one] using hF' y
  · simp only [hE', hy, false_and, ite_false, average_const, mul_zero]
    exact le_rfl

theorem triangular_probability_bound [LinearOrder ι] [Nonempty A]
    (μ : ι → FiniteLaw A) (E : ι → (ι → A) → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (R : Finset ι)
    (hdepends : ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ x a,
      E i (Function.update x j a) ↔ E i x)
    (hconditional : ∀ i ∈ R, ∀ x,
      (μ i).probability (fun a => E i (Function.update x i a)) ≤ δ) :
    (independent μ).probability (fun x => ∀ i ∈ R, E i x) ≤ δ ^ R.card := by
  classical
  revert hdepends hconditional
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hdepends hconditional
    by_cases hR : R.Nonempty
    · let i := R.max' hR
      have hi : i ∈ R := max'_mem R hR
      have hjlt (j : ι) (hj : j ∈ R.erase i) : j < i := by
        have hjR := (mem_erase.mp hj).2
        have hji := (mem_erase.mp hj).1
        exact lt_of_le_of_ne (le_max' R j hjR) hji
      have hretained : ∀ x a,
          (∀ j ∈ R.erase i, E j (Function.update x i a)) ↔ ∀ j ∈ R.erase i, E j x := by
        intro x a
        constructor <;> intro hx j hj
        · exact (hdepends j (mem_erase.mp hj).2 i hi (hjlt j hj) x a).mp (hx j hj)
        · exact (hdepends j (mem_erase.mp hj).2 i hi (hjlt j hj) x a).mpr (hx j hj)
      have hstep := eliminate_coordinate μ i (fun x => ∀ j ∈ R.erase i, E j x)
        (E i) δ hretained (hconditional i hi)
      have hevent : (fun x => ∀ j ∈ R, E j x) =
          (fun x => (∀ j ∈ R.erase i, E j x) ∧ E i x) := by
        funext x
        apply propext
        constructor
        · intro hx
          exact ⟨fun j hj => hx j (mem_erase.mp hj).2, hx i hi⟩
        · rintro ⟨hx, hxi⟩ j hj
          by_cases hji : j = i
          · simpa only [hji] using hxi
          · exact hx j (mem_erase.mpr ⟨hji, hj⟩)
      rw [hevent]
      apply hstep.trans
      have hrest := ih (R.erase i) (Finset.erase_ssubset hi)
        (fun j hj k hk hjk x a => hdepends j (mem_erase.mp hj).2 k (mem_erase.mp hk).2 hjk x a)
        (fun j hj => hconditional j (mem_erase.mp hj).2)
      have hmul := mul_le_mul_of_nonneg_left hrest hδ
      have hcard : R.card = (R.erase i).card + 1 := by
        rw [card_erase_of_mem hi]
        have hpos := card_pos.mpr hR
        omega
      simpa only [hcard, pow_succ, mul_comm] using hmul
    · have hzero : R = ∅ := not_nonempty_iff_eq_empty.mp hR
      rw [hzero, card_empty, pow_zero]
      exact probability_le_one _ _

end FiniteLaw

end TwoPointCorrelations
end MBoundsTriangularElimination

section MBoundsPrimeRelations
namespace TwoPointCorrelations

open Finset

structure PrimeMonomial (ι : Type*) where
  coefficient : ℤ
  labels : Finset ι

namespace PrimeMonomial

variable {ι : Type*} [DecidableEq ι]

def eval (m : PrimeMonomial ι) (x : ι → ℤ) : ℤ :=
  m.coefficient * ∏ j ∈ m.labels, x j

def coefficientAt (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  if i ∈ m.labels then m.coefficient * ∏ j ∈ m.labels.erase i, x j else 0

def constantAt (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  if i ∈ m.labels then 0 else m.eval x

lemma eval_affine (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) :
    m.eval x = x i * m.coefficientAt i x + m.constantAt i x := by
  by_cases hi : i ∈ m.labels
  · simp only [eval, coefficientAt, constantAt, hi, ite_true, add_zero]
    rw [← Finset.mul_prod_erase m.labels x hi]
    ring
  · simp only [coefficientAt, constantAt, hi, ite_false, mul_zero, zero_add]

lemma eval_update_of_not_mem (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) (a : ℤ)
    (hi : i ∉ m.labels) : m.eval (Function.update x i a) = m.eval x := by
  unfold eval
  congr 1
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [hji]

lemma coefficientAt_update_self (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) (a : ℤ) :
    m.coefficientAt i (Function.update x i a) = m.coefficientAt i x := by
  unfold coefficientAt
  split
  · congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  · rfl

lemma constantAt_update_self (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) (a : ℤ) :
    m.constantAt i (Function.update x i a) = m.constantAt i x := by
  unfold constantAt
  split
  · rfl
  · exact m.eval_update_of_not_mem i x a ‹i ∉ m.labels›

lemma coefficientAt_update_of_not_mem (m : PrimeMonomial ι) (i j : ι)
    (x : ι → ℤ) (a : ℤ) (hj : j ∉ m.labels) :
    m.coefficientAt i (Function.update x j a) = m.coefficientAt i x := by
  unfold coefficientAt
  split
  · congr 1
    apply prod_congr rfl
    intro k hk
    have hkj : k ≠ j := fun h => hj (h ▸ (mem_erase.mp hk).2)
    simp [hkj]
  · rfl

end PrimeMonomial

variable {ι τ : Type*} [DecidableEq ι] [Fintype τ]

def primeRelationEval (m : τ → PrimeMonomial ι) (x : ι → ℤ) : ℤ := ∑ t, (m t).eval x

def primeRelationCoefficient (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  ∑ t, (m t).coefficientAt i x

def primeRelationConstant (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  ∑ t, (m t).constantAt i x

def primeRelationContribution (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  ∑ t, if i ∈ (m t).labels then (m t).eval x else 0

def primeRelationSupport (m : τ → PrimeMonomial ι) : Finset ι := univ.biUnion (fun t => (m t).labels)

lemma primeRelation_affine (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) :
    primeRelationEval m x = x i * primeRelationCoefficient m i x + primeRelationConstant m i x := by
  unfold primeRelationEval primeRelationCoefficient primeRelationConstant
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  exact (m t).eval_affine i x

lemma primeRelation_contribution_eq (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) :
    primeRelationContribution m i x = x i * primeRelationCoefficient m i x := by
  unfold primeRelationContribution primeRelationCoefficient
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases hi : i ∈ (m t).labels
  · rw [ite_eq_left hi, (m t).eval_affine i x]
    simp only [PrimeMonomial.constantAt, hi, ite_true, add_zero]
  · simp only [hi, ite_false, PrimeMonomial.coefficientAt, mul_zero]

lemma primeRelation_coefficient_update_self (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) :
    primeRelationCoefficient m i (Function.update x i a) = primeRelationCoefficient m i x := by
  unfold primeRelationCoefficient
  exact sum_congr rfl (fun t _ => (m t).coefficientAt_update_self i x a)

lemma primeRelation_constant_update_self (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) :
    primeRelationConstant m i (Function.update x i a) = primeRelationConstant m i x := by
  unfold primeRelationConstant
  exact sum_congr rfl (fun t _ => (m t).constantAt_update_self i x a)

lemma primeRelation_update_affine (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) :
    primeRelationEval m (Function.update x i a) =
      a * primeRelationCoefficient m i x + primeRelationConstant m i x := by
  rw [primeRelation_affine m i, Function.update_self,
    primeRelation_coefficient_update_self, primeRelation_constant_update_self]

lemma primeRelation_update_of_not_mem (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) (hi : i ∉ primeRelationSupport m) :
    primeRelationEval m (Function.update x i a) = primeRelationEval m x := by
  unfold primeRelationEval
  apply sum_congr rfl
  intro t _
  apply (m t).eval_update_of_not_mem
  exact fun hit => hi (mem_biUnion.mpr ⟨t, mem_univ _, hit⟩)

lemma primeRelation_coefficient_update_of_not_mem (m : τ → PrimeMonomial ι)
    (i j : ι) (x : ι → ℤ) (a : ℤ) (hj : j ∉ primeRelationSupport m) :
    primeRelationCoefficient m i (Function.update x j a) = primeRelationCoefficient m i x := by
  unfold primeRelationCoefficient
  apply sum_congr rfl
  intro t _
  apply (m t).coefficientAt_update_of_not_mem
  exact fun hjt => hj (mem_biUnion.mpr ⟨t, mem_univ _, hjt⟩)

lemma primeRelation_coefficient_nondegenerate (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (p : ℤ)
    (hnonzero : ¬p ∣ primeRelationContribution m i x) :
    ¬p ∣ primeRelationCoefficient m i x := by
  intro hd
  apply hnonzero
  rw [primeRelation_contribution_eq]
  exact hd.mul_left (x i)

def primeRelationEvent (m : τ → PrimeMonomial ι) (selected control : ι) (x : ι → ℤ) : Prop :=
  x control ∣ primeRelationEval m x ∧ ¬x control ∣ primeRelationCoefficient m selected x

lemma primeRelationEvent_update (m : τ → PrimeMonomial ι) (selected control j : ι)
    (x : ι → ℤ) (a : ℤ) (hj : j ∉ primeRelationSupport m) (hjc : control ≠ j) :
    primeRelationEvent m selected control (Function.update x j a) ↔
      primeRelationEvent m selected control x := by
  unfold primeRelationEvent
  rw [Function.update_of_ne hjc, primeRelation_update_of_not_mem m j x a hj,
    primeRelation_coefficient_update_of_not_mem m selected j x a hj]

end TwoPointCorrelations
end MBoundsPrimeRelations

section MBoundsReciprocalSampling
namespace TwoPointCorrelations

open Finset

namespace FiniteLaw

variable {A : Type*} [Fintype A]

theorem reciprocal_probability_bound (μ : FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N p : ℕ) (C D : ℤ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : p.Prime) (hC : ¬(p : ℤ) ∣ C)
    (hlo : ∀ a, H ≤ value a) (hhi : ∀ a, value a ≤ N)
    (hweight : ∀ a, μ.weight a ≤ (value a : ℝ)⁻¹)
    (E : A → Prop) (hE : ∀ a, E a → (p : ℤ) ∣ C * value a + D) :
    μ.probability E ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  classical
  let S : Finset A := univ.filter E
  let T : Finset ℕ := S.image value
  have hprob : μ.probability E = ∑ a ∈ S, μ.weight a := by
    simp only [probability, average, S, sum_filter, mul_ite, mul_one, mul_zero]
  have himage : (∑ a ∈ S, (value a : ℝ)⁻¹) = ∑ x ∈ T, (x : ℝ)⁻¹ := by
    dsimp [T]
    rw [sum_image (fun a _ b _ hab => hinj hab)]
  rw [hprob]
  apply (sum_le_sum (fun a _ => hweight a)).trans
  rw [himage]
  apply reciprocal_linear_congruence_sum T H N p C D hH hN hp hC
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hlo a
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hhi a
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact hE a (mem_filter.mp ha).2

theorem nondegenerate_reciprocal_probability_bound (μ : FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N p : ℕ) (C D : ℤ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : p.Prime)
    (hlo : ∀ a, H ≤ value a) (hhi : ∀ a, value a ≤ N)
    (hweight : ∀ a, μ.weight a ≤ (value a : ℝ)⁻¹) :
    μ.probability (fun a => (p : ℤ) ∣ C * value a + D ∧ ¬(p : ℤ) ∣ C) ≤
      (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  by_cases hC : (p : ℤ) ∣ C
  · have hzero : μ.probability (fun a => (p : ℤ) ∣ C * value a + D ∧ ¬(p : ℤ) ∣ C) = 0 := by
      simp [probability, average, hC]
    rw [hzero]
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  · exact reciprocal_probability_bound μ value hinj H N p C D hH hN hp hC hlo hhi hweight
      _ (fun _ ha => ha.1)

end FiniteLaw

variable {ι A : Type*} [DecidableEq ι]

def integerPrimeAssignment (value : A → ℕ) (x : ι → A) : ι → ℤ := fun i => value (x i)

lemma integerPrimeAssignment_update (value : A → ℕ) (x : ι → A) (i : ι) (a : A) :
    integerPrimeAssignment value (Function.update x i a) =
      Function.update (integerPrimeAssignment value x) i (value a) := by
  funext j
  by_cases hji : j = i <;> simp [integerPrimeAssignment, hji]

lemma primeRelationEvent_update_selected {τ : Type*} [Fintype τ]
    (m : τ → PrimeMonomial ι) (selected control : ι) (hne : control ≠ selected)
    (value : A → ℕ) (x : ι → A) (a : A) :
    primeRelationEvent m selected control
        (integerPrimeAssignment value (Function.update x selected a)) ↔
      (value (x control) : ℤ) ∣
          primeRelationCoefficient m selected (integerPrimeAssignment value x) * value a +
          primeRelationConstant m selected (integerPrimeAssignment value x) ∧
        ¬(value (x control) : ℤ) ∣
          primeRelationCoefficient m selected (integerPrimeAssignment value x) := by
  rw [integerPrimeAssignment_update]
  unfold primeRelationEvent
  rw [Function.update_of_ne hne, primeRelation_update_affine,
    primeRelation_coefficient_update_self]
  simp only [integerPrimeAssignment]
  rw [mul_comm (value a : ℤ)]

lemma primeRelationEvent_update_irrelevant {τ : Type*} [Fintype τ]
    (m : τ → PrimeMonomial ι) (selected control j : ι)
    (value : A → ℕ) (x : ι → A) (a : A)
    (hj : j ∉ primeRelationSupport m) (hjc : control ≠ j) :
    primeRelationEvent m selected control (integerPrimeAssignment value (Function.update x j a)) ↔
      primeRelationEvent m selected control (integerPrimeAssignment value x) := by
  rw [integerPrimeAssignment_update]
  exact primeRelationEvent_update m selected control j _ _ hj hjc

namespace FiniteLaw

theorem triangular_prime_relation_probability {τ : Type*} [Fintype τ]
    [Fintype ι] [LinearOrder ι] [Fintype A] [Nonempty A]
    (μ : ι → FiniteLaw A) (value : A → ℕ) (hinj : Function.Injective value)
    (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hprime : ∀ a, (value a).Prime)
    (hlo : ∀ a, H ≤ value a) (hhi : ∀ a, value a ≤ N)
    (hweight : ∀ i a, (μ i).weight a ≤ (value a : ℝ)⁻¹)
    (m : ι → τ → PrimeMonomial ι) (control : ι → ι)
    (R : Finset ι)
    (hcontrol : ∀ i ∈ R, control i ≠ i)
    (htriangular : ∀ i ∈ R, ∀ j ∈ R, i < j →
      j ∉ primeRelationSupport (m i) ∧ control i ≠ j) :
    (independent μ).probability (fun x => ∀ i ∈ R,
      primeRelationEvent (m i) i (control i) (integerPrimeAssignment value x)) ≤
        ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ R.card := by
  classical
  let E : ι → (ι → A) → Prop := fun i x =>
    primeRelationEvent (m i) i (control i) (integerPrimeAssignment value x)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  apply triangular_probability_bound μ E _ (by positivity) R ?_ ?_
  · intro i hi j hj hij x a
    exact primeRelationEvent_update_irrelevant (m i) i (control i) j value x a
      (htriangular i hi j hj hij).1 (htriangular i hi j hj hij).2
  · intro i hi x
    have hlinear := nondegenerate_reciprocal_probability_bound (μ i) value hinj
      H N (value (x (control i)))
      (primeRelationCoefficient (m i) i (integerPrimeAssignment value x))
      (primeRelationConstant (m i) i (integerPrimeAssignment value x))
      hH hN (hprime _) hlo hhi (hweight i)
    have hevent : (fun a => E i (Function.update x i a)) =
        (fun a => (value (x (control i)) : ℤ) ∣
          primeRelationCoefficient (m i) i (integerPrimeAssignment value x) * value a +
          primeRelationConstant (m i) i (integerPrimeAssignment value x) ∧
          ¬(value (x (control i)) : ℤ) ∣
            primeRelationCoefficient (m i) i (integerPrimeAssignment value x)) := by
      funext a
      exact propext (primeRelationEvent_update_selected (m i) i (control i) (hcontrol i hi) value x a)
    rw [hevent]
    apply hlinear.trans
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hH)
      (by exact_mod_cast hlo (x (control i)))

end FiniteLaw

end TwoPointCorrelations
end MBoundsReciprocalSampling

section MBoundsOrderedElimination
namespace TwoPointCorrelations

open Finset

namespace FiniteLaw

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

theorem ordered_coordinate_probability_bound {κ : Type*} [LinearOrder κ]
    [Nonempty A] (coordinate : κ → ι)
    (μ : ι → FiniteLaw A) (E : κ → (ι → A) → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (R : Finset κ)
    (hdepends : ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ x a,
      E i (Function.update x (coordinate j) a) ↔ E i x)
    (hconditional : ∀ i ∈ R, ∀ x,
      (μ (coordinate i)).probability (fun a => E i (Function.update x (coordinate i) a)) ≤ δ) :
    (independent μ).probability (fun x => ∀ i ∈ R, E i x) ≤ δ ^ R.card := by
  classical
  revert hdepends hconditional
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hdepends hconditional
    by_cases hR : R.Nonempty
    · let i := R.max' hR
      have hi : i ∈ R := max'_mem R hR
      have hjlt (j : κ) (hj : j ∈ R.erase i) : j < i := by
        have hjR := (mem_erase.mp hj).2
        have hji := (mem_erase.mp hj).1
        exact lt_of_le_of_ne (le_max' R j hjR) hji
      have hretained : ∀ x a,
          (∀ j ∈ R.erase i, E j (Function.update x (coordinate i) a)) ↔ ∀ j ∈ R.erase i, E j x := by
        intro x a
        constructor <;> intro hx j hj
        · exact (hdepends j (mem_erase.mp hj).2 i hi (hjlt j hj) x a).mp (hx j hj)
        · exact (hdepends j (mem_erase.mp hj).2 i hi (hjlt j hj) x a).mpr (hx j hj)
      have hstep := eliminate_coordinate μ (coordinate i) (fun x => ∀ j ∈ R.erase i, E j x)
        (E i) δ hretained (hconditional i hi)
      have hevent : (fun x => ∀ j ∈ R, E j x) =
          (fun x => (∀ j ∈ R.erase i, E j x) ∧ E i x) := by
        funext x
        apply propext
        constructor
        · intro hx
          exact ⟨fun j hj => hx j (mem_erase.mp hj).2, hx i hi⟩
        · rintro ⟨hx, hxi⟩ j hj
          by_cases hji : j = i
          · simpa only [hji] using hxi
          · exact hx j (mem_erase.mpr ⟨hji, hj⟩)
      rw [hevent]
      apply hstep.trans
      have hrest := ih (R.erase i) (Finset.erase_ssubset hi)
        (fun j hj k hk hjk x a => hdepends j (mem_erase.mp hj).2 k (mem_erase.mp hk).2 hjk x a)
        (fun j hj => hconditional j (mem_erase.mp hj).2)
      have hmul := mul_le_mul_of_nonneg_left hrest hδ
      have hcard : R.card = (R.erase i).card + 1 := by
        rw [card_erase_of_mem hi]
        have hpos := card_pos.mpr hR
        omega
      simpa only [hcard, pow_succ, mul_comm] using hmul
    · have hzero : R = ∅ := not_nonempty_iff_eq_empty.mp hR
      rw [hzero, card_empty, pow_zero]
      exact probability_le_one _ _

theorem ordered_prime_relation_probability {κ : Type*} [LinearOrder κ]
    (τ : κ → Type*) [∀ i, Fintype (τ i)]
    [Nonempty A] (μ : ι → FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hprime : ∀ a, (value a).Prime) (hlo : ∀ a, H ≤ value a)
    (hhi : ∀ a, value a ≤ N) (hweight : ∀ i a, (μ i).weight a ≤ (value a : ℝ)⁻¹)
    (m : (i : κ) → τ i → PrimeMonomial ι) (selected control : κ → ι) (R : Finset κ)
    (hcontrol : ∀ i ∈ R, control i ≠ selected i)
    (htriangular : ∀ i ∈ R, ∀ j ∈ R, i < j →
      selected j ∉ primeRelationSupport (m i) ∧ control i ≠ selected j) :
    (independent μ).probability (fun x => ∀ i ∈ R,
      primeRelationEvent (m i) (selected i) (control i) (integerPrimeAssignment value x)) ≤
        ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ R.card := by
  classical
  let E : κ → (ι → A) → Prop := fun i x =>
    primeRelationEvent (m i) (selected i) (control i) (integerPrimeAssignment value x)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  apply ordered_coordinate_probability_bound selected μ E _ (by positivity) R ?_ ?_
  · intro i hi j hj hij x a
    exact primeRelationEvent_update_irrelevant (m i) (selected i) (control i) (selected j)
      value x a (htriangular i hi j hj hij).1 (htriangular i hi j hj hij).2
  · intro i hi x
    have hlinear := nondegenerate_reciprocal_probability_bound (μ (selected i)) value hinj
      H N (value (x (control i)))
      (primeRelationCoefficient (m i) (selected i) (integerPrimeAssignment value x))
      (primeRelationConstant (m i) (selected i) (integerPrimeAssignment value x))
      hH hN (hprime _) hlo hhi (hweight (selected i))
    have hevent : (fun a => E i (Function.update x (selected i) a)) =
        (fun a => (value (x (control i)) : ℤ) ∣
          primeRelationCoefficient (m i) (selected i) (integerPrimeAssignment value x) * value a +
          primeRelationConstant (m i) (selected i) (integerPrimeAssignment value x) ∧
          ¬(value (x (control i)) : ℤ) ∣
            primeRelationCoefficient (m i) (selected i) (integerPrimeAssignment value x)) := by
      funext a
      exact propext (primeRelationEvent_update_selected (m i) (selected i) (control i)
        (hcontrol i hi) value x a)
    rw [hevent]
    apply hlinear.trans
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hH)
      (by exact_mod_cast hlo (x (control i)))

end FiniteLaw

end TwoPointCorrelations
end MBoundsOrderedElimination

section MBoundsOrderedPrimeSystems
namespace TwoPointCorrelations

open Finset
open scoped Classical

structure OrderedPrimeSystem (ι : Type*) [DecidableEq ι] where
  Index : Type
  [indexFintype : Fintype Index]
  [indexOrder : LinearOrder Index]
  Term : Index → Type
  [termFintype : ∀ i, Fintype (Term i)]
  relation : (i : Index) → Term i → PrimeMonomial ι
  selected : Index → ι
  control : Index → ι
  control_ne : ∀ i, control i ≠ selected i
  triangular : ∀ i j, i < j →
    selected j ∉ primeRelationSupport (relation i) ∧ control i ≠ selected j

instance {ι : Type*} [DecidableEq ι] (S : OrderedPrimeSystem ι) : Fintype S.Index := S.indexFintype
instance {ι : Type*} [DecidableEq ι] (S : OrderedPrimeSystem ι) : LinearOrder S.Index := S.indexOrder
instance {ι : Type*} [DecidableEq ι] (S : OrderedPrimeSystem ι) (i : S.Index) : Fintype (S.Term i) := S.termFintype i

namespace OrderedPrimeSystem

variable {ι : Type*} [DecidableEq ι]

def size (S : OrderedPrimeSystem ι) : ℕ := Fintype.card S.Index

def Holds (S : OrderedPrimeSystem ι) (x : ι → ℤ) : Prop :=
  ∀ i, primeRelationEvent (S.relation i) (S.selected i) (S.control i) x

theorem probability_bound [Fintype ι] {A : Type*} [Fintype A] [Nonempty A]
    (S : OrderedPrimeSystem ι) (μ : ι → FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hprime : ∀ a, (value a).Prime) (hlo : ∀ a, H ≤ value a)
    (hhi : ∀ a, value a ≤ N) (hweight : ∀ i a, (μ i).weight a ≤ (value a : ℝ)⁻¹) :
    (FiniteLaw.independent μ).probability (fun x => S.Holds (integerPrimeAssignment value x)) ≤
      ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ S.size := by
  simpa only [Holds, Finset.mem_univ, forall_true_left, card_univ, size] using
    FiniteLaw.ordered_prime_relation_probability S.Term μ value hinj H N hH hN hprime
      hlo hhi hweight S.relation S.selected S.control univ
      (fun i _ => S.control_ne i) (fun i _ j _ hij => S.triangular i j hij)

theorem reciprocal_sum_bound [Fintype ι] (S : OrderedPrimeSystem ι)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ N) :
    (∑ x : ι → P, if S.Holds (integerPrimeAssignment Subtype.val x)
      then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      primeHarmonicMass P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ S.size := by
  classical
  have hVp : 0 < primeHarmonicMass P := lt_of_lt_of_le zero_lt_one hV
  have hPnonempty : Nonempty P := by
    have hPn : P.Nonempty := by
      by_contra hn
      have hpempty : P = ∅ := not_nonempty_iff_eq_empty.mp hn
      have hz : primeHarmonicMass P = 0 := by
        subst P
        simp [primeHarmonicMass]
      linarith
    obtain ⟨p, hp⟩ := hPn
    exact ⟨⟨p, hp⟩⟩
  have : Nonempty P := hPnonempty
  apply primeReciprocalLaw_restore_bound P hVp _ _
  apply S.probability_bound (fun _ => primeReciprocalLaw P hVp) Subtype.val
    Subtype.val_injective H N hH hN (fun p => hP p.val p.property)
    (fun p => hlo p.val p.property) (fun p => hhi p.val p.property)
  intro i p
  change (p.val : ℝ)⁻¹ / primeHarmonicMass P ≤ (p.val : ℝ)⁻¹
  exact div_le_self (by positivity) hV

end OrderedPrimeSystem

end TwoPointCorrelations
end MBoundsOrderedPrimeSystems

section MBoundsUniformResidues
namespace TwoPointCorrelations

open Finset

noncomputable def uniformResidueLaw (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) :
    FiniteLaw (Fin B) where
  weight x := if x.val < p then (p : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  total := by
    rw [← sum_filter]
    simp [Fin.card_filter_val_lt, min_eq_right hpB, ne_of_gt hp]

@[simp] lemma uniformResidueLaw_weight (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin B) (hx : x.val < p) :
    (uniformResidueLaw B p hp hpB).weight x = (p : ℝ)⁻¹ := by
  simp [uniformResidueLaw, hx]

lemma uniformResidueLaw_support (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin B) :
    (uniformResidueLaw B p hp hpB).weight x ≠ 0 ↔ x.val < p := by
  simp [uniformResidueLaw, ne_of_gt hp]

@[simp] lemma uniformResidueLaw_castLE (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin p) :
    (uniformResidueLaw B p hp hpB).weight (Fin.castLE hpB x) = (p : ℝ)⁻¹ := by
  exact uniformResidueLaw_weight B p hp hpB _ x.isLt

lemma uniformResidueLaw_independent_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (x : ι → Fin B) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).weight x ≠ 0 ↔
      ∀ i, (x i).val < p i := by
  simp only [FiniteLaw.independent, prod_ne_zero_iff, mem_univ, true_implies,
    uniformResidueLaw_support]

end TwoPointCorrelations
end MBoundsUniformResidues

section MBoundsResidueTraceBound
namespace TwoPointCorrelations

open Finset

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in

noncomputable def designatedReciprocal (p : ι → ℕ) (S : Finset ι)
    (L U : Finset τ) (label : τ → ι) : ℝ :=
  (∏ t ∈ U, (p (label t) : ℝ)⁻¹) *
    (∏ i ∈ L.image label, (p i : ℝ)⁻¹) * (∏ i ∈ S, (p i : ℝ)⁻¹)

theorem uniform_designated_trace_bound (B : ℕ) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (L U : Finset τ) (label : τ → ι) (target : τ → Fin B)
    (a base : ι → Fin B) (R : ℝ) (G : (ι → Fin B) → ℝ)
    (hR : 0 ≤ R) (hL : LitConsistent L label target)
    (hSL : Disjoint S (L.image label))
    (ha : ∀ i ∈ S, (a i).val < p i)
    (htarget : ∀ t ∈ L, (target t).val < p (label t)) :
    |(FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) *
        ((∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) *
          ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (p i : ℝ)⁻¹)) * G x)))| ≤
      R * designatedReciprocal p S L U label *
        (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
          (fun x => |selectedMixedDifference S a
            (fun x => G (forceCoordinates (L.image label)
              (litForcedTarget L label target base) x)) x|) := by
  let μ := fun i => uniformResidueLaw B (p i) (hp i) (hpB i)
  have hs : ∀ x : ι → Fin B,
      (∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) =
        ∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (p i : ℝ)⁻¹) := by
    intro x
    apply prod_congr rfl
    intro i hi
    rw [uniformResidueLaw_weight B (p i) (hp i) (hpB i) (a i) (ha i hi)]
  have hsp : (∏ i ∈ S, (μ i).weight (a i)) = ∏ i ∈ S, (p i : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro i hi
    exact uniformResidueLaw_weight B (p i) (hp i) (hpB i) (a i) (ha i hi)
  have hlp : (∏ i ∈ L.image label, (μ i).weight (litForcedTarget L label target base i)) =
      ∏ i ∈ L.image label, (p i : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
    rw [litForcedTarget_at L label target base hL t ht]
    exact uniformResidueLaw_weight B (p (label t)) (hp _) (hpB _) _ (htarget t ht)
  have hc : |R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)| =
      R * ∏ t ∈ U, (p (label t) : ℝ)⁻¹ := by
    rw [abs_mul, abs_of_nonneg hR,
      absolute_unlit_coefficient U label (fun i => (p i : ℝ)⁻¹)
        (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hb := designated_residue_bound μ S L label target a base
    (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) G hL hSL
  simp only [hs, hc, hsp, hlp] at hb
  simpa only [designatedReciprocal, mul_assoc] using hb

end TwoPointCorrelations
end MBoundsResidueTraceBound

section MBoundsCenteredWordExpansion
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {ι τ A : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]

def singletonSlots (label : τ → ι) : Finset τ :=
  univ.filter (fun t => label t ∈ singletonLabels label)

def nonsingletonSlots (label : τ → ι) : Finset τ :=
  univ.filter (fun t => label t ∈ nonsingletonLabels label)

lemma singleton_occurrence_exists (label : τ → ι) (i : singletonLabels label) :
    ∃ t, label t = i.val := by
  have hc := (mem_filter.mp i.property).2
  have hn : (labelOccurrences label i.val).Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := hn
  exact ⟨t, (mem_filter.mp ht).2⟩

noncomputable def singletonRepresentative (label : τ → ι) (i : singletonLabels label) : τ :=
  Classical.choose (singleton_occurrence_exists label i)

lemma singletonRepresentative_label (label : τ → ι) (i : singletonLabels label) :
    label (singletonRepresentative label i) = i.val :=
  Classical.choose_spec (singleton_occurrence_exists label i)

lemma singleton_occurrence_unique (label : τ → ι) (i : singletonLabels label)
    (t : τ) (ht : label t = i.val) : t = singletonRepresentative label i := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp i.property).2
  have htmem : t ∈ labelOccurrences label i.val := mem_filter.mpr ⟨mem_univ _, ht⟩
  have hrmem : singletonRepresentative label i ∈ labelOccurrences label i.val :=
    mem_filter.mpr ⟨mem_univ _, singletonRepresentative_label label i⟩
  rw [ha, mem_singleton] at htmem hrmem
  exact htmem.trans hrmem.symm

noncomputable def singletonTarget (label : τ → ι) (target : τ → A) (base : ι → A) : ι → A :=
  fun i => if hi : i ∈ singletonLabels label
    then target (singletonRepresentative label ⟨i, hi⟩) else base i

lemma singletonTarget_at (label : τ → ι) (target : τ → A) (base : ι → A)
    (t : τ) (ht : label t ∈ singletonLabels label) :
    singletonTarget label target base (label t) = target t := by
  simp only [singletonTarget, dite_eq_left ht]
  rw [← singleton_occurrence_unique label ⟨label t, ht⟩ t rfl]

lemma singletonSlots_product (label : τ → ι) (f : τ → ℝ) :
    (∏ t ∈ singletonSlots label, f t) =
      ∏ i : singletonLabels label, f (singletonRepresentative label i) := by
  apply prod_bij (fun t ht => (⟨label t, (mem_filter.mp ht).2⟩ : singletonLabels label))
  · intro t ht
    exact mem_univ _
  · intro t ht u hu he
    have htu : label t = label u := congrArg Subtype.val he
    exact (singleton_occurrence_unique label ⟨label t, (mem_filter.mp ht).2⟩ t rfl).trans
      (singleton_occurrence_unique label ⟨label t, (mem_filter.mp ht).2⟩ u htu.symm).symm
  · intro i _
    refine ⟨singletonRepresentative label i, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (singletonRepresentative_label label i).symm ▸ i.property⟩
    · exact Subtype.ext (singletonRepresentative_label label i)
  · intro t ht
    rw [← singleton_occurrence_unique label ⟨label t, (mem_filter.mp ht).2⟩ t rfl]

lemma centered_singleton_product [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (θ : ι → ℝ) :
    (∏ t ∈ singletonSlots label,
      ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) =
      ∏ i ∈ singletonLabels label,
        ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i) := by
  rw [singletonSlots_product]
  rw [← Finset.prod_coe_sort (s := singletonLabels label) (f := fun i : ι =>
    ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i))]
  apply prod_congr rfl
  intro i _
  simp only [singletonRepresentative_label, singletonTarget, dite_eq_left i.property]

lemma centered_word_split [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (θ : ι → ℝ) :
    (∏ t, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) =
      (∏ t ∈ nonsingletonSlots label,
        ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) *
      ∏ i ∈ singletonLabels label,
        ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i) := by
  rw [← centered_singleton_product label target base x θ]
  have he : singletonSlots label = univ.filter (fun t => t ∉ nonsingletonSlots label) := by
    ext t
    have hp : 0 < (labelOccurrences label (label t)).card :=
      card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    simp only [singletonSlots, nonsingletonSlots, singletonLabels, nonsingletonLabels,
      mem_filter, mem_univ, true_and]
    omega
  rw [he]
  have hcomp : univ.filter (fun t => t ∉ nonsingletonSlots label) =
      (nonsingletonSlots label)ᶜ := by ext t; simp
  rw [hcomp]
  exact (prod_mul_prod_compl (nonsingletonSlots label) (fun t : τ =>
    ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t)))).symm

lemma centered_word_designation_expansion [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (θ : ι → ℝ)
    (R : ℝ) (G : (ι → A) → ℝ) :
    R * (∏ t, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) * G x =
      ∑ U ∈ (nonsingletonSlots label).powerset,
        (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t))) *
          ((∏ t ∈ nonsingletonSlots label \ U,
            if x (label t) = target t then (1 : ℝ) else 0) *
            ((∏ i ∈ singletonLabels label,
              ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i)) * G x)) := by
  rw [centered_word_split label target base x θ,
    centered_occurrence_expansion (nonsingletonSlots label) label target θ x]
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro U _
  ring

theorem centered_word_expectation [Fintype A] [DecidableEq A]
    (μ : FiniteLaw (ι → A)) (label : τ → ι) (target : τ → A)
    (base : ι → A) (θ : ι → ℝ) (R : ℝ) (G : (ι → A) → ℝ) :
    μ.average (fun x => R *
      (∏ t, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) * G x) =
      ∑ U ∈ (nonsingletonSlots label).powerset, μ.average (fun x =>
        (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t))) *
          ((∏ t ∈ nonsingletonSlots label \ U,
            if x (label t) = target t then (1 : ℝ) else 0) *
            ((∏ i ∈ singletonLabels label,
              ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i)) * G x))) := by
  simp_rw [centered_word_designation_expansion label target base _ θ R G]
  simp only [FiniteLaw.average, mul_sum]
  rw [sum_comm]

lemma singleton_disjoint_designated (label : τ → ι) (U : Finset τ) :
    Disjoint (singletonLabels label) ((nonsingletonSlots label \ U).image label) := by
  apply disjoint_left.mpr
  intro i hi hiL
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hiL
  exact singleton_not_nonsingleton label _ hi ((mem_filter.mp (mem_sdiff.mp ht).1).2)

end TwoPointCorrelations
end MBoundsCenteredWordExpansion

section MBoundsCenteredWordMajorant
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]

lemma uniform_singleton_target_lt (B : ℕ) (p : ι → ℕ) (label : τ → ι)
    (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t)) (i : ι)
    (hi : i ∈ singletonLabels label) :
    (singletonTarget label target base i).val < p i := by
  simp only [singletonTarget, dite_eq_left hi]
  simpa only [singletonRepresentative_label] using
    htarget (singletonRepresentative label ⟨i, hi⟩)

lemma uniform_word_designation_zero (B : ℕ) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t)) (U : Finset τ)
    (R : ℝ) (G : (ι → Fin B) → ℝ)
    (hL : ¬LitConsistent (nonsingletonSlots label \ U) label target) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) *
        ((∏ t ∈ nonsingletonSlots label \ U,
          if x (label t) = target t then (1 : ℝ) else 0) *
          ((∏ i ∈ singletonLabels label,
            ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) -
              (p i : ℝ)⁻¹)) * G x))) = 0 := by
  have hprod (x : ι → Fin B) :
      (∏ i ∈ singletonLabels label,
        ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) -
          (uniformResidueLaw B (p i) (hp i) (hpB i)).weight
            (singletonTarget label target base i))) =
        ∏ i ∈ singletonLabels label,
          ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - (p i : ℝ)⁻¹) := by
    apply prod_congr rfl
    intro i hi
    rw [uniformResidueLaw_weight B (p i) (hp i) (hpB i) _
      (uniform_singleton_target_lt B p label target base htarget i hi)]
  have hz := designated_residue_zero
    (fun i => uniformResidueLaw B (p i) (hp i) (hpB i)) (singletonLabels label)
    (nonsingletonSlots label \ U) label target (singletonTarget label target base)
    (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) G hL
  simpa only [hprod] using hz

theorem uniform_centered_word_majorant (B : ℕ) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t))
    (R : ℝ) (hR : 0 ≤ R) (G : (ι → Fin B) → ℝ) :
    |(FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => R * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      ∑ U ∈ (nonsingletonSlots label).powerset,
        if LitConsistent (nonsingletonSlots label \ U) label target then
          R * designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label *
            (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
              (fun x => |selectedMixedDifference (singletonLabels label)
                (singletonTarget label target base)
                (fun x => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
                  (litForcedTarget (nonsingletonSlots label \ U) label target base) x)) x|)
        else 0 := by
  rw [centered_word_expectation _ label target base (fun i => (p i : ℝ)⁻¹) R G]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro U _
  by_cases hL : LitConsistent (nonsingletonSlots label \ U) label target
  · rw [ite_eq_left hL]
    exact uniform_designated_trace_bound B p hp hpB (singletonLabels label)
      (nonsingletonSlots label \ U) U label target (singletonTarget label target base) base
      R G hR hL (singleton_disjoint_designated label U)
      (uniform_singleton_target_lt B p label target base htarget)
      (fun t _ => htarget t)
  · rw [ite_eq_right hL,
      uniform_word_designation_zero B p hp hpB label target base htarget U R G hL, abs_zero]

theorem uniform_centered_word_crude_bound (B : ℕ) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t))
    (R : ℝ) (hR : 0 ≤ R) (G : (ι → Fin B) → ℝ) (hG : ∀ x, |G x| ≤ 1) :
    |(FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => R * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      ∑ U ∈ (nonsingletonSlots label).powerset,
        R * designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label *
          2 ^ (singletonLabels label).card := by
  apply (uniform_centered_word_majorant B p hp hpB label target base htarget R hR G).trans
  apply sum_le_sum
  intro U _
  have hcoef : 0 ≤ R * designatedReciprocal p (singletonLabels label)
      (nonsingletonSlots label \ U) U label := by
    unfold designatedReciprocal
    positivity
  split_ifs
  · apply mul_le_mul_of_nonneg_left _ hcoef
    apply (FiniteLaw.average_mono _ (fun x =>
      selectedMixedDifference_bound (singletonLabels label) (singletonTarget label target base)
        _ (fun y => hG _) x)).trans_eq
    exact FiniteLaw.average_const _ _
  · exact mul_nonneg hcoef (by positivity)

end TwoPointCorrelations
end MBoundsCenteredWordMajorant

end DyadicChowlaOai007
