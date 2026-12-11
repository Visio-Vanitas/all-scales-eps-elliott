import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai05
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Basic

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai06: 16 source units.
-/

namespace DyadicChowlaOai007

section MBoundsResolventTransfer
open scoped BigOperators NNReal ENNReal

namespace TwoPointCorrelations

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def edgeResolvent (B : E →L[ℂ] E) (u : ℝ) : E →L[ℂ] E :=
  Ring.inverse (1 + u • B)

noncomputable def transferResolvent (B : ι → E →L[ℂ] E) (u : ℝ) : E →L[ℂ] E :=
  1 - ∑ i, u • (B i * edgeResolvent (B i) u)

noncomputable def nonbacktrackingContinuous (B : ι → E →L[ℂ] E) :
    (ι → E) →L[ℂ] (ι → E) :=
  (nonbacktracking (fun i => (B i).toLinearMap)).toContinuousLinearMap

lemma isUnit_edge_shift (B : E →L[ℂ] E) (u : ℝ) (h : ‖u • B‖ < 1) :
    IsUnit (1 + u • B) := by
  simpa only [norm_neg, sub_neg_eq_add] using
    (isUnit_one_sub_of_norm_lt_one (x := -(u • B)) (by simpa using h))

omit [FiniteDimensional ℂ E] in
lemma edgeResolvent_mul (B : E →L[ℂ] E) (u : ℝ) (h : IsUnit (1 + u • B)) :
    (1 + u • B) * edgeResolvent B u = 1 :=
  Ring.mul_inverse_cancel _ h

omit [FiniteDimensional ℂ E] in
lemma edgeResolvent_commute (B : E →L[ℂ] E) (u : ℝ) (h : IsUnit (1 + u • B)) :
    B * edgeResolvent B u = edgeResolvent B u * B := by
  let A := 1 + u • B
  let R := edgeResolvent B u
  have hAR : A * R = 1 := Ring.mul_inverse_cancel _ h
  have hRA : R * A = 1 := Ring.inverse_mul_cancel _ h
  have hAB : A * B = B * A := by
    simp [A, add_mul, mul_add]
  calc
    B * R = (R * A) * (B * R) := by rw [hRA, one_mul]
    _ = R * (A * B) * R := by simp only [mul_assoc]
    _ = R * (B * A) * R := by rw [hAB]
    _ = (R * B) * (A * R) := by simp only [mul_assoc]
    _ = R * B := by rw [hAR, mul_one]

omit [DecidableEq ι] in
lemma transferResolvent_selfAdjoint (B : ι → E →L[ℂ] E)
    (hB : ∀ i, IsSelfAdjoint (B i)) (u : ℝ)
    (hunit : ∀ i, IsUnit (1 + u • B i)) : IsSelfAdjoint (transferResolvent B u) := by
  unfold transferResolvent
  apply IsSelfAdjoint.sub (by simp)
  apply isSelfAdjoint_sum
  intro i _
  apply (isSelfAdjoint_iff.mpr (by rfl) : IsSelfAdjoint u).smul
  have hR : IsSelfAdjoint (edgeResolvent (B i) u) :=
    ((IsSelfAdjoint.one (E →L[ℂ] E)).add ((isSelfAdjoint_iff.mpr (by rfl) : IsSelfAdjoint u).smul
      (hB i))).ringInverse
  change star (B i * edgeResolvent (B i) u) = B i * edgeResolvent (B i) u
  rw [star_mul, hR.star_eq, (hB i).star_eq]
  exact (edgeResolvent_commute (B i) u (hunit i)).symm

lemma clm_injective_of_isUnit {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (T : V →L[ℂ] V) (h : IsUnit T) : Function.Injective T := by
  obtain ⟨v, rfl⟩ := h
  exact (ContinuousLinearEquiv.ofUnit v).injective

theorem transferResolvent_injective (B : ι → E →L[ℂ] E) (u : ℝ)
    (hunit : ∀ i, IsUnit (1 + u • B i))
    (hH : IsUnit (1 - (u : ℂ) • nonbacktrackingContinuous B)) :
    Function.Injective (transferResolvent B u) := by
  have hR (i : ι) (v : E) : edgeResolvent (B i) u v +
      (u : ℂ) • B i (edgeResolvent (B i) u v) = v := by
    have h := congrArg (fun T : E →L[ℂ] E => T v) (edgeResolvent_mul (B i) u (hunit i))
    simpa using h
  have h := resolvent_transfer_injective (fun i => (B i).toLinearMap) (u : ℂ)
    (fun i => (edgeResolvent (B i) u).toLinearMap) hR
    (clm_injective_of_isUnit (1 - (u : ℂ) • nonbacktrackingContinuous B) hH)
  intro v w hvw
  apply h
  change v - ∑ i, u • B i (edgeResolvent (B i) u v) =
    w - ∑ i, u • B i (edgeResolvent (B i) u w)
  simpa only [transferResolvent, sub_apply, one_apply_eq_self, sum_apply,
    smul_apply, mul_apply_eq_comp] using hvw

omit [DecidableEq ι] in
theorem transferResolvent_continuousOn (B : ι → E →L[ℂ] E) (a b : ℝ)
    (hunit : ∀ u ∈ Set.Icc a b, ∀ i, IsUnit (1 + u • B i)) :
    ContinuousOn (transferResolvent B) (Set.Icc a b) := by
  apply continuousOn_const.sub
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_id.smul
  apply continuousOn_const.mul
  intro u hu
  obtain ⟨v, hv⟩ := hunit u hu i
  have hi := NormedRing.inverse_continuousAt v
  rw [hv] at hi
  have hc : ContinuousWithinAt (fun s : ℝ => (1 : E →L[ℂ] E) + s • B i)
      (Set.Icc a b) u := by fun_prop
  change ContinuousWithinAt (fun s : ℝ => Ring.inverse ((1 : E →L[ℂ] E) + s • B i))
    (Set.Icc a b) u
  exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) hi hc

theorem transferResolvent_positive [Nontrivial E] (B : ι → E →L[ℂ] E)
    (hB : ∀ i, IsSelfAdjoint (B i)) (t : ℝ) (ht : 0 ≤ t)
    (hsmall : ∀ u ∈ Set.Icc 0 t, ∀ i, ‖u • B i‖ < 1)
    (hH : ∀ u ∈ Set.Icc 0 t,
      IsUnit (1 - (u : ℂ) • nonbacktrackingContinuous B)) :
    ∀ v : E, v ≠ 0 → 0 < (inner ℂ (transferResolvent B t v) v).re := by
  have hu : ∀ u ∈ Set.Icc 0 t, ∀ i, IsUnit (1 + u • B i) :=
    fun u hu i => isUnit_edge_shift _ _ (hsmall u hu i)
  apply selfAdjoint_path_positive (transferResolvent B) 0 t ht
    (transferResolvent_continuousOn B 0 t hu)
  · ext v
    simp [transferResolvent]
  · intro u hu'
    exact (transferResolvent_selfAdjoint B hB u (hu u hu')).isSymmetric
  · intro u hu'
    exact transferResolvent_injective B u (hu u hu') (hH u hu')

lemma edgeResolvent_norm_le_two [Nontrivial E] (B : E →L[ℂ] E) (u : ℝ)
    (hnorm : ‖u • B‖ ≤ 1 / 2) : ‖edgeResolvent B u‖ ≤ 2 := by
  let x : E →L[ℂ] E := -(u • B)
  have hx : ‖x‖ < 1 := by simpa [x] using hnorm.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hbound := tsum_geometric_le_of_norm_lt_one x hx
  have hinv : (1 - ‖x‖)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖x‖)).mpr
    have : ‖x‖ ≤ 1 / 2 := by simpa [x] using hnorm
    linarith
  have heq : edgeResolvent B u = ↑(Units.oneSub x hx)⁻¹ := by
    simpa [edgeResolvent, x] using NormedRing.inverse_one_sub x hx
  rw [heq]
  change ‖∑' n : ℕ, x ^ n‖ ≤ 2
  simpa only [norm_one, sub_self, zero_add] using hbound.trans
    (show ‖(1 : E →L[ℂ] E)‖ - 1 + (1 - ‖x‖)⁻¹ ≤ 2 by simpa using hinv)

lemma nonbacktracking_resolvent_isUnit (B : ι → E →L[ℂ] E) (m : ℝ≥0)
    (hm : 0 < m) (hrad : spectralRadius ℂ (nonbacktrackingContinuous B) ≤ (m : ℝ≥0∞))
    (u : ℝ) (hu : |u| < (m : ℝ)⁻¹) :
    IsUnit (1 - (u : ℂ) • nonbacktrackingContinuous B) := by
  apply spectrum.isUnit_one_sub_smul_of_lt_inv_radius (𝕜 := ℂ)
    (a := nonbacktrackingContinuous B) (z := (u : ℂ))
  apply lt_of_lt_of_le _ (ENNReal.inv_le_inv.mpr hrad)
  have hnn : ‖(u : ℂ)‖₊ < m⁻¹ := by
    exact_mod_cast (by simpa using hu : ‖(u : ℂ)‖ < ((m⁻¹ : ℝ≥0) : ℝ))
  rw [← ENNReal.coe_inv hm.ne']
  exact_mod_cast hnn

end TwoPointCorrelations
end MBoundsResolventTransfer

section MBoundsResolventBounds
open scoped BigOperators

namespace TwoPointCorrelations

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem transferResolvent_positive_abs [Nontrivial E] (B : ι → E →L[ℂ] E)
    (hB : ∀ i, IsSelfAdjoint (B i)) (t : ℝ)
    (hsmall : ∀ u : ℝ, |u| ≤ |t| → ∀ i, ‖u • B i‖ < 1)
    (hH : ∀ u : ℝ, |u| ≤ |t| →
      IsUnit (1 - (u : ℂ) • nonbacktrackingContinuous B)) :
    ∀ v : E, v ≠ 0 → 0 < (inner ℂ (transferResolvent B t v) v).re := by
  have hu (u : ℝ) (h : |u| ≤ |t|) (i : ι) : IsUnit (1 + u • B i) :=
    isUnit_edge_shift _ _ (hsmall u h i)
  have hmul (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : |s * t| ≤ |t| := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg t) hs.2
  have hc := transferResolvent_continuousOn B (-|t|) |t|
    (fun u hu' i => hu u (abs_le.mpr hu') i)
  have hpath : ContinuousOn (fun s : ℝ => transferResolvent B (s * t))
      (Set.Icc 0 1) := hc.comp (by fun_prop) (fun s hs => abs_le.mp (hmul s hs))
  have h := selfAdjoint_path_positive (fun s : ℝ => transferResolvent B (s * t)) 0 1
    zero_le_one hpath (by ext v; simp [transferResolvent])
    (fun s hs => (transferResolvent_selfAdjoint B hB (s * t)
      (hu (s * t) (hmul s hs))).isSymmetric)
    (fun s hs => transferResolvent_injective B (s * t)
      (hu (s * t) (hmul s hs)) (hH (s * t) (hmul s hs)))
  simpa only [one_mul] using h

omit [DecidableEq ι] [FiniteDimensional ℂ E] in
theorem transferResolvent_apply_expansion (B : ι → E →L[ℂ] E) (u : ℝ)
    (hunit : ∀ i, IsUnit (1 + u • B i)) (v : E) :
    transferResolvent B u v = v - u • (∑ i, B i v) +
      u ^ 2 • (∑ i, B i (B i (edgeResolvent (B i) u v))) := by
  have hi (i : ι) : u • B i (edgeResolvent (B i) u v) =
      u • B i v - u ^ 2 • B i (B i (edgeResolvent (B i) u v)) := by
    have hR := congrArg (fun T : E →L[ℂ] E => T v) (edgeResolvent_mul (B i) u (hunit i))
    have h := congrArg (fun z : E => u • B i z) hR
    simp only [add_apply, one_apply_eq_self, smul_apply, mul_apply_eq_comp,
      map_add, ContinuousLinearMap.map_smul_of_tower, smul_add, smul_smul, ← pow_two] at h
    exact eq_sub_of_add_eq h
  simp only [transferResolvent, sub_apply, one_apply_eq_self, sum_apply,
    smul_apply, mul_apply_eq_comp]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  abel

omit [DecidableEq ι] in
theorem resolventCorrection_bound [Nontrivial E] (B : ι → E →L[ℂ] E)
    (hB : ∀ i, IsSelfAdjoint (B i)) (u : ℝ)
    (hsmall : ∀ i, ‖u • B i‖ ≤ 1 / 2) (v : E) :
    |(inner ℂ (∑ i, B i (B i (edgeResolvent (B i) u v))) v).re| ≤
      2 * ∑ i, ‖B i v‖ ^ 2 := by
  have hi (i : ι) : |(inner ℂ (B i (B i (edgeResolvent (B i) u v))) v).re| ≤
      2 * ‖B i v‖ ^ 2 := by
    have hu := isUnit_edge_shift (B i) u ((hsmall i).trans_lt (by norm_num))
    have hc := congrArg (fun T : E →L[ℂ] E => T v) (edgeResolvent_commute (B i) u hu)
    have heq : inner ℂ (B i (B i (edgeResolvent (B i) u v))) v =
        inner ℂ (edgeResolvent (B i) u (B i v)) (B i v) := by
      calc
        _ = inner ℂ (B i (edgeResolvent (B i) u v)) (B i v) := (hB i).isSymmetric _ _
        _ = _ := by
          simpa only [mul_apply_eq_comp] using congrArg (fun w => inner ℂ w (B i v)) hc
    rw [heq]
    calc
      |(inner ℂ (edgeResolvent (B i) u (B i v)) (B i v)).re| ≤
          ‖inner ℂ (edgeResolvent (B i) u (B i v)) (B i v)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖edgeResolvent (B i) u (B i v)‖ * ‖B i v‖ := norm_inner_le_norm _ _
      _ ≤ (2 * ‖B i v‖) * ‖B i v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (edgeResolvent_norm_le_two (B i) u (hsmall i))
            (norm_nonneg _))
      _ = 2 * ‖B i v‖ ^ 2 := by ring
  simp only [sum_inner, Complex.re_sum]
  calc
    |∑ i, (inner ℂ (B i (B i (edgeResolvent (B i) u v))) v).re| ≤
        ∑ i, |(inner ℂ (B i (B i (edgeResolvent (B i) u v))) v).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * ‖B i v‖ ^ 2 := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := (Finset.mul_sum ..).symm

omit [DecidableEq ι] [FiniteDimensional ℂ E] in
theorem transferResolvent_inner_expansion (B : ι → E →L[ℂ] E) (u : ℝ)
    (hunit : ∀ i, IsUnit (1 + u • B i)) (v : E) :
    (inner ℂ (transferResolvent B u v) v).re = ‖v‖ ^ 2 -
      u * (inner ℂ (∑ i, B i v) v).re +
      u ^ 2 * (inner ℂ (∑ i, B i (B i (edgeResolvent (B i) u v))) v).re := by
  rw [transferResolvent_apply_expansion B u hunit v]
  simp only [inner_add_left, inner_sub_left, inner_smul_left_eq_star_smul,
    Complex.add_re, Complex.sub_re, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

omit [DecidableEq ι] in

theorem edge_sum_quadratic_bound [Nontrivial E] (B : ι → E →L[ℂ] E)
    (hB : ∀ i, IsSelfAdjoint (B i)) (t b : ℝ) (ht : 0 < t)
    (hsmall : ∀ i, ‖t • B i‖ ≤ 1 / 2)
    (hplus : ∀ v : E, 0 ≤ (inner ℂ (transferResolvent B t v) v).re)
    (hminus : ∀ v : E, 0 ≤ (inner ℂ (transferResolvent B (-t) v) v).re)
    (v : E) (hsq : ∑ i, ‖B i v‖ ^ 2 ≤ b ^ 2 * ‖v‖ ^ 2) :
    |(inner ℂ (∑ i, B i v) v).re| ≤ ((1 + 2 * t ^ 2 * b ^ 2) / t) * ‖v‖ ^ 2 := by
  have hsmallNeg (i : ι) : ‖(-t) • B i‖ ≤ 1 / 2 := by simpa using hsmall i
  have hup := (resolventCorrection_bound B hB t hsmall v).trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hum := (resolventCorrection_bound B hB (-t) hsmallNeg v).trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hp := hplus v
  have hm := hminus v
  rw [transferResolvent_inner_expansion B t
    (fun i => isUnit_edge_shift _ _ ((hsmall i).trans_lt (by norm_num)))] at hp
  rw [transferResolvent_inner_expansion B (-t)
    (fun i => isUnit_edge_shift _ _ ((hsmallNeg i).trans_lt (by norm_num)))] at hm
  rw [abs_le] at hup hum ⊢
  have hup' := mul_le_mul_of_nonneg_left hup.2 (sq_nonneg t)
  have hum' := mul_le_mul_of_nonneg_left hum.2 (sq_nonneg t)
  rw [div_mul_eq_mul_div]
  constructor
  · rw [← neg_div]
    apply (div_le_iff₀ ht).mpr
    nlinarith only [hm, hum']
  · apply (le_div_iff₀ ht).mpr
    nlinarith only [hp, hup']

end TwoPointCorrelations
end MBoundsResolventBounds

section MBoundsShiftMatrixWords
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E]

noncomputable def shiftMatrix (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) : Matrix V V ℝ := by
  classical
  exact fun i j => ∑ e, if next e (embed i) = embed j then weight e (embed i) else 0

noncomputable def retainedShiftWeight (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) (e : E) (x : S) : ℝ := by
  classical
  exact if next e x ∈ Set.range embed then weight e x else 0

omit [DecidableEq V] [Fintype E] in
lemma retainedShiftWeight_nonzero (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) (e : E) (x : S)
    (hw : retainedShiftWeight embed next weight e x ≠ 0) :
    next e x ∈ Set.range embed ∧ weight e x ≠ 0 := by
  classical
  unfold retainedShiftWeight at hw
  split_ifs at hw with he
  · exact ⟨he, hw⟩
  · contradiction

def shiftWordEnd (next : E → S → S) : {k : ℕ} → S → (Fin k → E) → S
  | 0, x, _ => x
  | _k + 1, x, w => shiftWordEnd next (next (w 0) x) (Fin.tail w)

noncomputable def shiftWordWeight (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) : {k : ℕ} → S → (Fin k → E) → ℝ
  | 0, _, _ => 1
  | _k + 1, x, w => retainedShiftWeight embed next weight (w 0) x *
      shiftWordWeight embed next weight (next (w 0) x) (Fin.tail w)

noncomputable def shiftWordTerm (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) {k : ℕ} (x y : S) (w : Fin k → E) : ℝ := by
  classical
  exact if shiftWordEnd next x w = y then shiftWordWeight embed next weight x w else 0

omit [DecidableEq V] [Fintype E] in
lemma sum_at_injective_site (embed : V → S) (hinj : Function.Injective embed)
    (z : S) (f : S → ℝ) :
    (∑ j, if z = embed j then f (embed j) else 0) =
      if z ∈ Set.range embed then f z else 0 := by
  classical
  by_cases hz : z ∈ Set.range embed
  · obtain ⟨j, rfl⟩ := hz
    have he (i : V) : embed j = embed i ↔ j = i := hinj.eq_iff
    simp [he]
  · have he (j : V) : z ≠ embed j := fun h => hz ⟨j, h.symm⟩
    simp [he, hz]

omit [DecidableEq V] in
lemma shiftMatrix_action (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (i : V) (f : S → ℝ) :
    (∑ j, shiftMatrix embed next weight i j * f (embed j)) =
      ∑ e, retainedShiftWeight embed next weight e (embed i) * f (next e (embed i)) := by
  classical
  simp only [shiftMatrix, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have he (j : V) :
      (if next e (embed i) = embed j then weight e (embed i) else 0) * f (embed j) =
        if next e (embed i) = embed j then weight e (embed i) * f (embed j) else 0 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [sum_at_injective_site embed hinj (next e (embed i))
    (fun z => weight e (embed i) * f z)]
  unfold retainedShiftWeight
  split_ifs <;> simp

omit [DecidableEq V] [Fintype E] in
lemma shiftWordTerm_cons (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) {k : ℕ} (x y : S) (e : E) (w : Fin k → E) :
    shiftWordTerm embed next weight x y (Fin.cons e w) =
      retainedShiftWeight embed next weight e x *
        shiftWordTerm embed next weight (next e x) y w := by
  classical
  simp only [shiftWordTerm, shiftWordEnd, shiftWordWeight, Fin.cons_zero, Fin.tail_cons]
  split_ifs <;> simp

theorem shiftMatrix_pow_words (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (k : ℕ) (i j : V) :
    (shiftMatrix embed next weight ^ k) i j =
      ∑ w : Fin k → E, shiftWordTerm embed next weight (embed i) (embed j) w := by
  classical
  induction k generalizing i with
  | zero =>
      simp only [pow_zero, Matrix.one_apply, shiftWordTerm, shiftWordEnd, shiftWordWeight,
        hinj.eq_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        pow_zero, one_smul]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih]
      rw [shiftMatrix_action embed hinj next weight i
        (fun x => ∑ w : Fin k → E, shiftWordTerm embed next weight x (embed j) w)]
      rw [sum_fin_cons]
      simp_rw [mul_sum, shiftWordTerm_cons]

theorem shiftMatrix_power_closed_words (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (k : ℕ) :
    matrixFrobeniusSq (shiftMatrix embed next weight ^ k) =
      ∑ i, ∑ j, ∑ u : Fin k → E, ∑ v : Fin k → E,
        shiftWordTerm embed next weight (embed i) (embed j) u *
          shiftWordTerm embed next weight (embed i) (embed j) v := by
  unfold matrixFrobeniusSq
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [shiftMatrix_pow_words embed hinj, pow_two, sum_mul]
  simp_rw [mul_sum]

omit [DecidableEq V] [Fintype E] in
lemma shiftWordWeight_support (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) {k : ℕ} (x : S) (w : Fin k → E)
    (hx : x ∈ Set.range embed) (hw : shiftWordWeight embed next weight x w ≠ 0) :
    shiftWordEnd next x w ∈ Set.range embed := by
  classical
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
      have hp := mul_ne_zero_iff.mp hw
      have hn : next (w 0) x ∈ Set.range embed := by
        by_contra hn
        exact hp.1 (by simp [retainedShiftWeight, hn])
      exact ih (next (w 0) x) (Fin.tail w) hn hp.2

omit [DecidableEq V] [Fintype E] in

lemma sum_shiftWordTerm_pair (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) {k : ℕ} (i : V)
    (u v : Fin k → E) :
    (∑ j, shiftWordTerm embed next weight (embed i) (embed j) u *
      shiftWordTerm embed next weight (embed i) (embed j) v) =
      if shiftWordEnd next (embed i) u = shiftWordEnd next (embed i) v then
        shiftWordWeight embed next weight (embed i) u *
          shiftWordWeight embed next weight (embed i) v else 0 := by
  classical
  by_cases he : shiftWordEnd next (embed i) u = shiftWordEnd next (embed i) v
  · have ht (j : V) : shiftWordTerm embed next weight (embed i) (embed j) u *
        shiftWordTerm embed next weight (embed i) (embed j) v =
        if shiftWordEnd next (embed i) u = embed j then
          shiftWordWeight embed next weight (embed i) u *
            shiftWordWeight embed next weight (embed i) v else 0 := by
      simp only [shiftWordTerm, ← he]
      split_ifs <;> simp
    simp_rw [ht]
    rw [sum_at_injective_site embed hinj _ (fun _ =>
      shiftWordWeight embed next weight (embed i) u *
        shiftWordWeight embed next weight (embed i) v)]
    by_cases hm : shiftWordEnd next (embed i) u ∈ Set.range embed
    · rw [ite_eq_left hm, ite_eq_left he]
    · have hz : shiftWordWeight embed next weight (embed i) u = 0 := by
        by_contra hz
        exact hm (shiftWordWeight_support embed next weight (embed i) u ⟨i, rfl⟩ hz)
      rw [ite_eq_right hm, ite_eq_left he, hz, zero_mul]
  · have ht (j : V) : shiftWordTerm embed next weight (embed i) (embed j) u *
        shiftWordTerm embed next weight (embed i) (embed j) v = 0 := by
      unfold shiftWordTerm
      split_ifs with hu hv
      · exact (he (hu.trans hv.symm)).elim
      all_goals simp
    simp [ht, he]

theorem shiftMatrix_moment_forced_words (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (k : ℕ) :
    matrixFrobeniusSq (shiftMatrix embed next weight ^ k) =
      ∑ i, ∑ u : Fin k → E, ∑ v : Fin k → E,
        if shiftWordEnd next (embed i) u = shiftWordEnd next (embed i) v then
          shiftWordWeight embed next weight (embed i) u *
            shiftWordWeight embed next weight (embed i) v else 0 := by
  classical
  rw [shiftMatrix_power_closed_words embed hinj]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  exact sum_shiftWordTerm_pair embed hinj next weight i u v

end TwoPointCorrelations
end MBoundsShiftMatrixWords

section MBoundsShiftTraceComparison
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {V E S Ω Ω' : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [Fintype Ω] [Fintype Ω']

noncomputable def shiftClosedWeight (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) (k : ℕ) (i : V) (u v : Fin k → E) : ℝ := by
  classical
  exact if shiftWordEnd next (embed i) u = shiftWordEnd next (embed i) v then
    shiftWordWeight embed next weight (embed i) u *
      shiftWordWeight embed next weight (embed i) v else 0

theorem average_shiftMatrix_moment (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : Ω → E → S → ℝ) (μ : FiniteLaw Ω) (k : ℕ) :
    μ.average (fun ω => matrixFrobeniusSq (shiftMatrix embed next (weight ω) ^ k)) =
      ∑ i, ∑ u : Fin k → E, ∑ v : Fin k → E,
        μ.average (fun ω => shiftClosedWeight embed next (weight ω) k i u v) := by
  simp only [shiftMatrix_moment_forced_words embed hinj, shiftClosedWeight,
    FiniteLaw.average, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]

theorem shiftMatrix_moment_comparison (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : Ω → E → S → ℝ) (weight' : Ω' → E → S → ℝ)
    (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (k : ℕ) (ε : ℝ)
    (hcompare : ∀ i u v,
      |μ.average (fun ω => shiftClosedWeight embed next (weight ω) k i u v) -
        ν.average (fun ω => shiftClosedWeight embed next (weight' ω) k i u v)| ≤ ε) :
    |μ.average (fun ω => matrixFrobeniusSq (shiftMatrix embed next (weight ω) ^ k)) -
      ν.average (fun ω => matrixFrobeniusSq (shiftMatrix embed next (weight' ω) ^ k))| ≤
      (Fintype.card V : ℝ) * (Fintype.card E : ℝ) ^ (2 * k) * ε := by
  classical
  rw [average_shiftMatrix_moment embed hinj, average_shiftMatrix_moment embed hinj,
    ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ u : Fin k → E, ∑ v : Fin k → E,
        |μ.average (fun ω => shiftClosedWeight embed next (weight ω) k i u v) -
          ν.average (fun ω => shiftClosedWeight embed next (weight' ω) k i u v)| := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro u _
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : V, ∑ _u : Fin k → E, ∑ _v : Fin k → E, ε :=
      sum_le_sum (fun i _ => sum_le_sum (fun u _ => sum_le_sum (fun v _ => hcompare i u v)))
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow]
      rw [show 2 * k = k + k by omega, pow_add]
      ring

end TwoPointCorrelations
end MBoundsShiftTraceComparison

section MBoundsShortSumSampling
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma shortExponentialSum_on_unit_cell (b : ℕ → ℂ) (D : ℕ) (α : ℝ)
    (v : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (v : ℝ) (v + 1)) :
    shortExponentialSum b D α y = shortExponentialSum b D α v := by
  have hy0 : 0 ≤ y := (Nat.cast_nonneg v).trans hy.1
  have hf := Nat.floor_eq_on_Ico v y hy
  unfold shortExponentialSum
  rw [Nat.floor_add_natCast hy0, hf, Nat.floor_natCast,
    Nat.floor_add_natCast (Nat.cast_nonneg v) D, Nat.floor_natCast]

lemma shortExponentialSum_unit_integrable (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) :
    IntervalIntegrable (fun y => ‖shortExponentialSum b D α y‖)
      volume (v : ℝ) (v + 1) := by
  apply (intervalIntegrable_const : IntervalIntegrable
    (fun _ : ℝ => ‖shortExponentialSum b D α v‖) volume (v : ℝ) (v + 1)).congr_uIoo
  intro y hy
  rw [Set.uIoo_of_le (by linarith : (v : ℝ) ≤ v + 1)] at hy
  exact congrArg norm (shortExponentialSum_on_unit_cell b D α v ⟨hy.1.le, hy.2⟩).symm

lemma integral_shortExponentialSum_unit (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) :
    (∫ y in (v : ℝ)..(v + 1), ‖shortExponentialSum b D α y‖) =
      ‖shortExponentialSum b D α v‖ := by
  calc
    _ = ∫ _y in (v : ℝ)..(v + 1), ‖shortExponentialSum b D α v‖ := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro y hy
      exact congrArg norm (shortExponentialSum_on_unit_cell b D α v ⟨hy.1.le, hy.2⟩)
    _ = _ := by simp

theorem shortExponentialIntegral_eq_sum (b : ℕ → ℂ) (X D : ℕ) (α : ℝ) :
    shortExponentialIntegral b X D α =
      ∑ v ∈ range X, ‖shortExponentialSum b D α v‖ := by
  unfold shortExponentialIntegral
  symm
  calc
    _ = ∑ v ∈ range X, ∫ y in (v : ℝ)..((v + 1 : ℕ) : ℝ),
        ‖shortExponentialSum b D α y‖ := by
      apply sum_congr rfl
      intro v _
      simpa only [Nat.cast_add, Nat.cast_one] using
        (integral_shortExponentialSum_unit b D α v).symm
    _ = _ := by
      simpa only [Nat.cast_zero] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun n : ℕ => (n : ℝ)) (n := X)
          (fun v _ => by simpa only [Nat.cast_add, Nat.cast_one] using
            shortExponentialSum_unit_integrable b D α v))

theorem sum_positive_shortExponentialSum_le (b : ℕ → ℂ) (Y D : ℕ) (α : ℝ) :
    (∑ v ∈ range Y, ‖shortExponentialSum b D α (v + 1 : ℕ)‖) ≤
      shortExponentialIntegral b (Y + 1) D α := by
  rw [shortExponentialIntegral_eq_sum, sum_range_succ']
  exact le_add_of_nonneg_right (norm_nonneg _)

lemma sum_Icc_shift (f : ℕ → ℂ) (v D : ℕ) :
    (∑ n ∈ Icc (v + 1) (v + D), f n) = ∑ m ∈ range D, f (v + m + 1) := by
  symm
  apply sum_bij (fun m _ => v + m + 1)
  · intro m hm
    simp only [mem_range] at hm
    simp only [mem_Icc]
    omega
  · intro m hm n hn he
    omega
  · intro n hn
    simp only [mem_Icc] at hn
    refine ⟨n - (v + 1), ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro m _
    rfl

lemma shortExponentialSum_at_nat (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    shortExponentialSum b D α v =
      ∑ n ∈ Icc (v + 1) (v + D), b n * additiveCharacter α n := by
  simp only [shortExponentialSum, Nat.floor_natCast,
    Nat.floor_add_natCast (Nat.cast_nonneg v) D]

lemma additiveCharacter_nat_add (α : ℝ) (m n : ℕ) :
    additiveCharacter α (m + n) = additiveCharacter α m * additiveCharacter α n := by
  unfold additiveCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_additiveCharacter (α : ℝ) (n : ℕ) : ‖additiveCharacter α n‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

noncomputable def shortWindowSum (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) : ℂ :=
  ∑ m ∈ range D, b (v + m + 1) * additiveCharacter α (m + 1)

lemma shortExponentialSum_eq_window (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    shortExponentialSum b D α v = additiveCharacter α v * shortWindowSum b D α v := by
  rw [shortExponentialSum_at_nat, sum_Icc_shift]
  unfold shortWindowSum
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [show v + m + 1 = v + (m + 1) by omega, additiveCharacter_nat_add]
  ring

lemma norm_shortExponentialSum_eq_window (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    ‖shortExponentialSum b D α v‖ = ‖shortWindowSum b D α v‖ := by
  rw [shortExponentialSum_eq_window, norm_mul, norm_additiveCharacter, one_mul]

theorem progression_short_sum_from_integral (b : ℕ → ℂ) (D Y l : ℕ)
    [NeZero l] (a : ZMod l) (α K : ℝ)
    (hK : ∀ β : ℝ, shortExponentialIntegral b (Y + 1) D β ≤ K) :
    (∑ v ∈ range Y, ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
      if (n : ZMod l) = a then b n * additiveCharacter α n else 0‖) ≤ K := by
  calc
    _ ≤ ∑ v ∈ range Y, (l : ℝ)⁻¹ * ∑ j : ZMod l,
        ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
          b n * additiveCharacter (α + (j.val : ℝ) / l) n‖ :=
      sum_le_sum (fun v _ => norm_progression_fourier_le _ b l a α)
    _ = (l : ℝ)⁻¹ * ∑ j : ZMod l, ∑ v ∈ range Y,
        ‖shortExponentialSum b D (α + (j.val : ℝ) / l) (v + 1 : ℕ)‖ := by
      rw [← mul_sum]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro v _
      rw [shortExponentialSum_at_nat]
    _ ≤ (l : ℝ)⁻¹ * ∑ _j : ZMod l, K := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun j _ =>
        (sum_positive_shortExponentialSum_le b Y D _).trans (hK _))
    _ = K := by
      simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      have hl : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
      field_simp

theorem MRTLiouvilleShortInput.progression_integer_windows
    (hMRT : MRTLiouvilleShortInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y D l : ℕ), 10 ≤ D → D ≤ Y + 1 →
      ∀ [NeZero l] (a : ZMod l) (α : ℝ),
        (∑ v ∈ range Y, ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
          if (n : ZMod l) = a then liouville n * additiveCharacter α n else 0‖) ≤
          C * (D : ℝ) * (Y + 1 : ℕ) * mrtShortError (Y + 1) D := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨C, hC, ?_⟩
  intro Y D l hD hDY _ a α
  exact progression_short_sum_from_integral liouville D Y l a α _
    (fun β => hbound (Y + 1) D hD hDY β)

end TwoPointCorrelations
end MBoundsShortSumSampling

section MBoundsFinitePrimePhases
namespace TwoPointCorrelations

open Finset
open scoped Classical

def finitePrimeDivisorCount (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ P, if p ∣ n then 1 else 0

lemma finitePrimeDivisorCount_mul (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (m n : ℕ) (hcop : m.Coprime n) :
    finitePrimeDivisorCount P (m * n) =
      finitePrimeDivisorCount P m + finitePrimeDivisorCount P n := by
  unfold finitePrimeDivisorCount
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hprime := hP p hp
  have hboth : ¬(p ∣ m ∧ p ∣ n) := by
    rintro ⟨hm, hn⟩
    exact hprime.ne_one (Nat.eq_one_of_dvd_coprimes hcop hm hn)
  simp only [hprime.dvd_mul]
  by_cases hm : p ∣ m <;> by_cases hn : p ∣ n <;> simp_all

lemma finitePrimeDivisorCount_prime_outside (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) {p : ℕ} (hp : Nat.Prime p) (hout : p ∉ P) :
    finitePrimeDivisorCount P p = 0 := by
  apply sum_eq_zero
  intro q hq
  have hnot : ¬q ∣ p := by
    intro hdiv
    have heq : p = q := (hp.dvd_iff_eq (hP q hq).ne_one).mp hdiv
    exact hout (heq.symm ▸ hq)
  exact ite_eq_right hnot

noncomputable def finitePrimePhase (P : Finset ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  additiveCharacter t (finitePrimeDivisorCount P n)

lemma norm_finitePrimePhase (P : Finset ℕ) (t : ℝ) (n : ℕ) :
    ‖finitePrimePhase P t n‖ = 1 := norm_additiveCharacter _ _

lemma finitePrimePhase_mul (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (t : ℝ) (m n : ℕ) (hcop : m.Coprime n) :
    finitePrimePhase P t (m * n) = finitePrimePhase P t m * finitePrimePhase P t n := by
  unfold finitePrimePhase
  rw [finitePrimeDivisorCount_mul P hP m n hcop, additiveCharacter_nat_add]

noncomputable def twistByPrimePhase (f : ℕ → ℂ) (P : Finset ℕ) (t : ℝ)
    (n : ℕ) : ℂ := f n * finitePrimePhase P t n

lemma Multiplicative.twistByPrimePhase {f : ℕ → ℂ} (hf : Multiplicative f)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (t : ℝ) :
    Multiplicative (TwoPointCorrelations.twistByPrimePhase f P t) := by
  intro m n hm hn hcop
  unfold TwoPointCorrelations.twistByPrimePhase
  rw [hf m n hm hn hcop, finitePrimePhase_mul P hP t m n hcop]
  ring

lemma OneBounded.twistByPrimePhase {f : ℕ → ℂ} (hf : OneBounded f)
    (P : Finset ℕ) (t : ℝ) : OneBounded (TwoPointCorrelations.twistByPrimePhase f P t) := by
  intro n hn
  simpa only [TwoPointCorrelations.twistByPrimePhase, norm_mul,
    norm_finitePrimePhase, mul_one] using hf n hn

lemma twistByPrimePhase_prime_outside (f : ℕ → ℂ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (t : ℝ) {p : ℕ}
    (hp : Nat.Prime p) (hout : p ∉ P) :
    twistByPrimePhase f P t p = f p := by
  simp [twistByPrimePhase, finitePrimePhase,
    finitePrimeDivisorCount_prime_outside P hP hp hout, additiveCharacter]

end TwoPointCorrelations
end MBoundsFinitePrimePhases

section MBoundsRoughShiftConvolution
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def forwardWindowPolynomial (f : ℕ → ℂ) (D v : ℕ) :
    AddCircle (1 : ℝ) → ℂ :=
  fourierPolynomial (Icc 1 D) (fun m => (m : ℤ)) (fun m => f (v + m))

noncomputable def backwardWindowPolynomial (g : ℕ → ℂ) (Q v : ℕ) :
    AddCircle (1 : ℝ) → ℂ :=
  fourierPolynomial (Icc 1 Q) (fun a => -(a : ℤ)) (fun a => g (v + a))

theorem rough_shift_convolution (f g : ℕ → ℂ) (Z : Finset ℕ) (D h v : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∫ θ, roughFourierPolynomial Z h θ * forwardWindowPolynomial f D v θ *
      backwardWindowPolynomial g ((2 * h + 1) * D) v θ ∂AddCircle.haarAddCircle) =
      ∑ z ∈ Z, (z : ℂ)⁻¹ * ∑ m ∈ Icc 1 D, f (v + m) * g (v + m + h * z) := by
  unfold roughFourierPolynomial forwardWindowPolynomial backwardWindowPolynomial
  simp_rw [fourierPolynomial_mul]
  rw [integral_fourierPolynomial]
  simp only [sum_product]
  apply sum_congr rfl
  intro z hz
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hmD : m ≤ D := (mem_Icc.mp hm).2
  have ha : m + h * z ∈ Icc 1 ((2 * h + 1) * D) := by
    simp only [mem_Icc]
    constructor
    · omega
    · nlinarith [Nat.mul_le_mul_left h (hZ z hz)]
  rw [sum_eq_single (m + h * z)]
  · have he : (h : ℤ) * z + m + -(↑(m + h * z) : ℤ) = 0 := by
      push_cast
      ring
    rw [ite_eq_left he]
    rw [show v + (m + h * z) = v + m + h * z by omega]
    ring
  · intro a _ hne
    have he : ¬((h : ℤ) * z + m + -(a : ℤ) = 0) := by
      intro hh
      apply hne
      exact_mod_cast (show (a : ℤ) = m + h * z by linarith)
    exact ite_eq_right he
  · exact fun hnot => False.elim (hnot ha)

theorem summed_rough_shift_convolution (f g : ℕ → ℂ) (Z : Finset ℕ)
    (D h Y : ℕ) (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∑ v ∈ range Y, ∫ θ,
      roughFourierPolynomial Z h θ * forwardWindowPolynomial f D (v + 1) θ *
      backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
        ∂AddCircle.haarAddCircle) =
      ∑ m ∈ Icc 1 D, ∑ v ∈ range Y, ∑ z ∈ Z,
        (z : ℂ)⁻¹ * (f (v + 1 + m) * g (v + 1 + m + h * z)) := by
  simp_rw [rough_shift_convolution f g Z D h _ hZ, mul_sum]
  calc
    _ = ∑ v ∈ range Y, ∑ m ∈ Icc 1 D, ∑ z ∈ Z,
        (z : ℂ)⁻¹ * (f (v + 1 + m) * g (v + 1 + m + h * z)) := by
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
    _ = _ := sum_comm

end TwoPointCorrelations
end MBoundsRoughShiftConvolution

section MBoundsSieveModel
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
end MBoundsSieveModel

section MBoundsSieveBoundary
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma elementarySymmetric_crude {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (j : ℕ) :
    elementarySymmetric P a j ≤ ((P.card : ℝ) * Y) ^ j := by
  calc
    _ ≤ ∑ _S ∈ P.powersetCard j, Y ^ j := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
      have hh : (∏ i ∈ S, a i) ≤ ∏ _i ∈ S, Y := by
        exact prod_le_prod₀ (fun i hi => (ha i (hSP hi)).1)
          (fun i hi => (ha i (hSP hi)).2)
      simpa only [prod_const, hcard] using hh
    _ = (P.card.choose j : ℝ) * Y ^ j := by
      simp only [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (P.card : ℝ) ^ j * Y ^ j := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hY j)
      exact_mod_cast Nat.choose_le_pow P.card j
    _ = _ := (mul_pow _ _ _).symm

lemma truncatedElementary_crude {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (R : ℕ) :
    (∑ j ∈ range (R + 1), elementarySymmetric P a j) ≤
      (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  have hb : 1 ≤ (P.card : ℝ) * Y + 1 := by
    linarith [show 0 ≤ (P.card : ℝ) * Y by positivity]
  calc
    _ ≤ ∑ _j ∈ range (R + 1), ((P.card : ℝ) * Y + 1) ^ R := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ((P.card : ℝ) * Y) ^ j := elementarySymmetric_crude P a Y hY ha j
        _ ≤ ((P.card : ℝ) * Y + 1) ^ j := by gcongr; linarith
        _ ≤ ((P.card : ℝ) * Y + 1) ^ R :=
          pow_le_pow_right₀ hb (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]

lemma sieveIntersectionError_factor {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (C : ℝ) (N R : ℕ) :
    sieveIntersectionError P (fun S => C / N * ∏ i ∈ S, a i) R =
      C / N * ∑ j ∈ range (R + 1), elementarySymmetric P a j := by
  simp only [sieveIntersectionError, elementarySymmetric, mul_sum]

theorem sieveIntersectionError_crude {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y C : ℝ) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (N R : ℕ) :
    sieveIntersectionError P (fun S => C / N * ∏ i ∈ S, a i) R ≤
      C / N * (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  rw [sieveIntersectionError_factor]
  exact (mul_le_mul_of_nonneg_left (truncatedElementary_crude P a Y hY ha R)
    (div_nonneg hC (Nat.cast_nonneg N))).trans_eq (by ring)

end TwoPointCorrelations
end MBoundsSieveBoundary

section MBoundsSieveCRT
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.probability_equiv {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (e : α ≃ β)
    (hweight : ∀ x, μ.weight x = ν.weight (e x)) (E : β → Prop) :
    μ.probability (fun x => E (e x)) = ν.probability E := by
  unfold FiniteLaw.probability FiniteLaw.average
  simp_rw [hweight]
  exact e.sum_comp (fun y => ν.weight y * if E y then 1 else 0)

noncomputable def sieveCubeCRT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) :
    (ZMod (∏ i, s i) × ZMod (∏ i, s i) × ZMod (∏ i, s i)) ≃
      (∀ i, ZMod (s i) × ZMod (s i) × ZMod (s i)) where
  toFun x i := (ZMod.prodEquivPi s hcop x.1 i,
    ZMod.prodEquivPi s hcop x.2.1 i, ZMod.prodEquivPi s hcop x.2.2 i)
  invFun y := ((ZMod.prodEquivPi s hcop).symm (fun i => (y i).1),
    (ZMod.prodEquivPi s hcop).symm (fun i => (y i).2.1),
    (ZMod.prodEquivPi s hcop).symm (fun i => (y i).2.2))
  left_inv x := by
    apply Prod.ext
    · exact (ZMod.prodEquivPi s hcop).symm_apply_apply x.1
    · apply Prod.ext
      · exact (ZMod.prodEquivPi s hcop).symm_apply_apply x.2.1
      · exact (ZMod.prodEquivPi s hcop).symm_apply_apply x.2.2
  right_inv y := by
    funext i
    apply Prod.ext
    · exact congrFun ((ZMod.prodEquivPi s hcop).apply_symm_apply (fun i => (y i).1)) i
    · apply Prod.ext
      · exact congrFun ((ZMod.prodEquivPi s hcop).apply_symm_apply (fun i => (y i).2.1)) i
      · exact congrFun ((ZMod.prodEquivPi s hcop).apply_symm_apply (fun i => (y i).2.2)) i

lemma uniformZModLaw_crt_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (x : ZMod (∏ i, s i)) :
    (uniformZModLaw (∏ i, s i)).weight x =
      (FiniteLaw.dependentIndependent (fun i => uniformZModLaw (s i))).weight
        (ZMod.prodEquivPi s hcop x) := by
  simp [uniformZModLaw, FiniteLaw.dependentIndependent, one_div,
    prod_inv_distrib, Nat.cast_prod]

lemma uniformCube_crt_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (x : ZMod (∏ i, s i) × ZMod (∏ i, s i) × ZMod (∏ i, s i)) :
    (uniformResidueCubeLaw (∏ i, s i)).weight x =
      (FiniteLaw.dependentIndependent (fun i => uniformResidueCubeLaw (s i))).weight
        (sieveCubeCRT s hcop x) := by
  simp only [uniformResidueCubeLaw, FiniteLaw.product, uniformZModLaw,
    FiniteLaw.dependentIndependent, prod_mul_distrib, one_div, prod_inv_distrib, Nat.cast_prod]

theorem sieveCRT_one_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i, ZMod (s i) → Prop) :
    (uniformZModLaw (∏ i, s i)).probability
      (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)) =
      ∏ i, (uniformZModLaw (s i)).probability (E i) := by
  calc
    _ = (FiniteLaw.dependentIndependent (fun i => uniformZModLaw (s i))).probability
        (fun x => ∀ i, E i (x i)) :=
      FiniteLaw.probability_equiv _ _ (ZMod.prodEquivPi s hcop).toEquiv
        (uniformZModLaw_crt_weight s hcop) (fun x => ∀ i, E i (x i))
    _ = _ := FiniteLaw.dependentIndependent_probability_all
      (fun i => uniformZModLaw (s i)) E

theorem sieveCRT_cube_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) :
    (uniformResidueCubeLaw (∏ i, s i)).probability
      (fun x => ∀ i, E i (sieveCubeCRT s hcop x i)) =
      ∏ i, (uniformResidueCubeLaw (s i)).probability (E i) := by
  calc
    _ = (FiniteLaw.dependentIndependent (fun i => uniformResidueCubeLaw (s i))).probability
        (fun x => ∀ i, E i (x i)) :=
      FiniteLaw.probability_equiv _ _ (sieveCubeCRT s hcop)
        (uniformCube_crt_weight s hcop) (fun x => ∀ i, E i (x i))
    _ = _ := FiniteLaw.dependentIndependent_probability_all
      (fun i => uniformResidueCubeLaw (s i)) E

end TwoPointCorrelations
end MBoundsSieveCRT

section MBoundsResidueSampling
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def uniformFiniteLaw (α : Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  weight _ := 1 / Fintype.card α
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

lemma uniformFiniteLaw_average {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniformFiniteLaw α).average f = uniformAverage f := by
  simp only [FiniteLaw.average, uniformFiniteLaw, ← mul_sum, uniformAverage]
  ring

lemma intervalResidueLaw_average_uniform {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (intervalResidueLaw A N hN).average f =
      uniformAverage (fun j : Fin N => f (A + (j.val : ZMod D))) := by
  rw [intervalResidueLaw_average]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => f (A + (j : ZMod D))) N).symm

lemma uniformCube_average_residues {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D × ZMod D × ZMod D)
    (f : (ZMod D × ZMod D × ZMod D) → ℝ) :
    (uniformFiniteLaw (Fin N × Fin N × Fin N)).average
      (fun j => f (A.1 + (j.1.val : ZMod D),
        A.2.1 + (j.2.1.val : ZMod D), A.2.2 + (j.2.2.val : ZMod D))) =
      (residueCubeLaw A N (NeZero.pos N)).average f := by
  let μ₁ := intervalResidueLaw A.1 N (NeZero.pos N)
  let μ₂ := intervalResidueLaw A.2.1 N (NeZero.pos N)
  let μ₃ := intervalResidueLaw A.2.2 N (NeZero.pos N)
  have h₃ (i j : Fin N) :
      uniformAverage (fun k : Fin N => f (A.1 + (i.val : ZMod D),
        A.2.1 + (j.val : ZMod D), A.2.2 + (k.val : ZMod D))) =
      μ₃.average (fun z => f (A.1 + (i.val : ZMod D), A.2.1 + (j.val : ZMod D), z)) :=
    (intervalResidueLaw_average_uniform A.2.2 N (NeZero.pos N)
      (fun z => f (A.1 + (i.val : ZMod D), A.2.1 + (j.val : ZMod D), z))).symm
  have h₂ (i : Fin N) :
      uniformAverage (fun j : Fin N =>
        μ₃.average (fun z => f (A.1 + (i.val : ZMod D), A.2.1 + (j.val : ZMod D), z))) =
      μ₂.average (fun y => μ₃.average (fun z => f (A.1 + (i.val : ZMod D), y, z))) :=
    (intervalResidueLaw_average_uniform A.2.1 N (NeZero.pos N)
      (fun y => μ₃.average (fun z => f (A.1 + (i.val : ZMod D), y, z)))).symm
  have hprod (i : Fin N) := uniformAverage_prod
    (fun (j k : Fin N) => f (A.1 + (i.val : ZMod D),
      A.2.1 + (j.val : ZMod D), A.2.2 + (k.val : ZMod D)))
  rw [uniformFiniteLaw_average, uniformAverage_prod
    (fun (i : Fin N) (jk : Fin N × Fin N) => f (A.1 + (i.val : ZMod D),
      A.2.1 + (jk.1.val : ZMod D), A.2.2 + (jk.2.val : ZMod D)))]
  simp_rw [hprod, h₃, h₂]
  change _ = (μ₁.product (μ₂.product μ₃)).average f
  rw [FiniteLaw.average_product]
  simp_rw [FiniteLaw.average_product]
  exact (intervalResidueLaw_average_uniform A.1 N (NeZero.pos N)
    (fun x => μ₂.average (fun y => μ₃.average (fun z => f (x, y, z))))).symm

lemma uniformCube_probability_residues {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D × ZMod D × ZMod D)
    (E : (ZMod D × ZMod D × ZMod D) → Prop) :
    (uniformFiniteLaw (Fin N × Fin N × Fin N)).probability
      (fun j => E (A.1 + (j.1.val : ZMod D),
        A.2.1 + (j.2.1.val : ZMod D), A.2.2 + (j.2.2.val : ZMod D))) =
      (residueCubeLaw A N (NeZero.pos N)).probability E :=
  uniformCube_average_residues A (fun z => if E z then 1 else 0)

theorem sieveCRT_cube_sample_discrepancy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i) × ZMod (∏ i, s i) × ZMod (∏ i, s i))
    (N : ℕ) [NeZero N]
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) :
    |(uniformFiniteLaw (Fin N × Fin N × Fin N)).probability
        (fun j => ∀ i, E i (sieveCubeCRT s hcop
          (A.1 + (j.1.val : ZMod (∏ i, s i)),
            A.2.1 + (j.2.1.val : ZMod (∏ i, s i)),
            A.2.2 + (j.2.2.val : ZMod (∏ i, s i))) i)) -
      ∏ i, (uniformResidueCubeLaw (s i)).probability (E i)| ≤
      3 * (∏ i, s i : ℕ) / (N : ℝ) := by
  rw [uniformCube_probability_residues A (fun x => ∀ i, E i (sieveCubeCRT s hcop x i)),
    ← sieveCRT_cube_probability s hcop E]
  exact residueCube_probability_discrepancy A N (NeZero.pos N) _

lemma uniformInterval_probability_residues {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D) (E : ZMod D → Prop) :
    (uniformFiniteLaw (Fin N)).probability (fun j => E (A + (j.val : ZMod D))) =
      (intervalResidueLaw A N (NeZero.pos N)).probability E := by
  unfold FiniteLaw.probability
  rw [uniformFiniteLaw_average, intervalResidueLaw_average_uniform]

lemma interval_probability_discrepancy {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (E : ZMod D → Prop) :
    |(intervalResidueLaw A N hN).probability E - (uniformZModLaw D).probability E| ≤
      (D : ℝ) / N := by
  have hd := finite_observable_difference (intervalResidueLaw A N hN).weight
    (uniformZModLaw D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv := intervalResidueLaw_totalVariation A N hN
  change |(intervalResidueLaw A N hN).probability E -
    (uniformZModLaw D).probability E| ≤ _ at hd
  calc
    _ ≤ 2 * finiteTotalVariation (intervalResidueLaw A N hN).weight
        (uniformZModLaw D).weight := hd
    _ ≤ 2 * ((D : ℝ) / (2 * N)) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by ring

theorem sieveCRT_one_sample_discrepancy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) :
    |(uniformFiniteLaw (Fin N)).probability
        (fun j => ∀ i, E i (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))) i)) -
      ∏ i, (uniformZModLaw (s i)).probability (E i)| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  rw [uniformInterval_probability_residues A
    (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)), ← sieveCRT_one_probability s hcop E]
  exact interval_probability_discrepancy A N (NeZero.pos N) _

lemma sieveCubeCRT_natCast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (a b c : ℕ) (i : ι) :
    sieveCubeCRT s hcop (a, b, c) i =
      ((a : ZMod (s i)), (b : ZMod (s i)), (c : ZMod (s i))) := by
  simp [sieveCubeCRT, ZMod.prodEquivPi_apply,
    ZMod.cast_natCast (dvd_prod_of_mem s (mem_univ i))]

end TwoPointCorrelations
end MBoundsResidueSampling

section MBoundsSieveIntersections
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
end MBoundsSieveIntersections

section MBoundsSieveProducts
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma reciprocal_square_sum_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 := by
  have hsub : P ⊆ Ioo 1 (P.sup id + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨by have := hP p hp; omega,
      Nat.lt_succ_of_le (le_sup (f := id) hp)⟩
  calc
    _ ≤ ∑ p ∈ Ioo 1 (P.sup id + 1), ((p : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 := by
      have hh := sum_Ioo_inv_sq_le (α := ℝ) 1 (P.sup id + 1)
      norm_num at hh
      exact hh

lemma one_sub_product_le_exp {ι : Type*} [Fintype ι] (ν : ι → ℝ)
    (hν : ∀ i, ν i ≤ 1) :
    (∏ i, (1 - ν i)) ≤ Real.exp (-(∑ i, ν i)) := by
  calc
    _ ≤ ∏ i, Real.exp (-ν i) := by
      apply prod_le_prod₀
      · intro i _
        exact sub_nonneg.mpr (hν i)
      · intro i _
        have hh := Real.add_one_le_exp (-ν i)
        linarith
    _ = Real.exp (∑ i, -ν i) := (Real.exp_sum univ _).symm
    _ = _ := by rw [sum_neg_distrib]

theorem fourForm_product_bound (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p : P, (1 - fourFormBadDensity (p : ℕ))) ≤
      Real.exp 6 * Real.exp (-4 * ∑ p ∈ P, 1 / (p : ℝ)) := by
  have hν (p : P) : fourFormBadDensity (p : ℕ) ≤ 1 :=
    (uniformResidueCubeLaw (p : ℕ)).probability_le_one fourFormBad
  have hlower : 4 * (∑ p ∈ P, 1 / (p : ℝ)) - 6 ≤
      ∑ p : P, fourFormBadDensity (p : ℕ) := by
    have hs := sum_le_sum (fun (p : P) (_ : p ∈ (univ : Finset P)) =>
      (fourFormBadDensity_bounds (p : ℕ)).1)
    have he₁ : (∑ p : P, 4 / (p : ℝ)) = 4 * ∑ p ∈ P, 1 / (p : ℝ) := by
      rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
        (fun p => 4 / (p : ℝ))]
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
    have he₂ : (∑ p : P, 6 / (p : ℝ) ^ 2) = 6 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
      rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
        (fun p => 6 / (p : ℝ) ^ 2)]
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
    rw [sum_sub_distrib, he₁, he₂] at hs
    have hsq := reciprocal_square_sum_le_one P hP
    linarith
  calc
    _ ≤ Real.exp (-(∑ p : P, fourFormBadDensity (p : ℕ))) :=
      one_sub_product_le_exp _ hν
    _ ≤ Real.exp (6 - 4 * ∑ p ∈ P, 1 / (p : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring

theorem oneForm_product_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) := by
  have hp (p : P) : 1 / (p : ℝ) ≤ 1 := by
    have hpr : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hP p p.property
    exact (div_le_one (by linarith : (0 : ℝ) < (p : ℕ))).mpr (by linarith)
  have hh := one_sub_product_le_exp (fun p : P => 1 / (p : ℝ)) hp
  rw [← prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 - 1 / (p : ℝ)),
    ← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 / (p : ℝ))] at hh
  exact hh

theorem oneForm_product_scale (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (L C : ℝ) (hL : 0 < L)
    (hprime : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ)) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp C * L ^ (-99 / 100 : ℝ) := by
  apply (oneForm_product_bound P hP).trans
  calc
    _ ≤ Real.exp (C - (99 / 100 : ℝ) * Real.log L) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.rpow_def_of_pos hL, ← Real.exp_add]; congr 1; ring

theorem fourForm_product_scale (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, 2 ≤ p) (L C : ℝ) (hL : 0 < L)
    (hprime : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ)) :
    (∏ p : P, (1 - fourFormBadDensity (p : ℕ))) ≤
      Real.exp (4 * C + 6) * L ^ (-99 / 25 : ℝ) := by
  apply (fourForm_product_bound P hP).trans
  calc
    _ ≤ Real.exp 6 * Real.exp (4 * C - (99 / 25 : ℝ) * Real.log L) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    _ = _ := by
      rw [Real.rpow_def_of_pos hL, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end TwoPointCorrelations
end MBoundsSieveProducts

section MBoundsFiniteRoughSieve
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem finite_interval_sieve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hs : ∀ i, (s i : ℝ) ≤ Y) :
    (uniformFiniteLaw (Fin N)).probability
      (avoidsEvents univ (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))) ≤
      (∏ i, (1 - (uniformZModLaw (s i)).probability (E i))) +
        elementarySymmetric univ (fun i => (uniformZModLaw (s i)).probability (E i))
          (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r) := by
  have hh := finite_independent_sieve_bound (uniformFiniteLaw (Fin N))
    (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))
    (fun i => uniformZModLaw (s i)) E r
    (fun S => 1 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ)) (fun S _ _ => by
      exact (sieve_one_intersection s hcop A N E S).trans_eq (by ring))
  apply hh.trans
  gcongr
  simpa only [card_univ] using sieveIntersectionError_crude univ (fun i => (s i : ℝ))
    Y 1 hY zero_le_one (fun i _ => ⟨Nat.cast_nonneg _, hs i⟩) N (2 * r)

theorem finite_cube_sieve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ℕ × ℕ × ℕ) (N : ℕ) [NeZero N]
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hs : ∀ i, (s i : ℝ) ≤ Y) :
    (uniformFiniteLaw (Fin N × Fin N × Fin N)).probability
      (avoidsEvents univ (fun i (j : Fin N × Fin N × Fin N) => E i
        (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
          ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i))))) ≤
      (∏ i, (1 - (uniformResidueCubeLaw (s i)).probability (E i))) +
        elementarySymmetric univ
          (fun i => (uniformResidueCubeLaw (s i)).probability (E i)) (2 * r + 1) +
        3 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r) := by
  have hh := finite_independent_sieve_bound (uniformFiniteLaw (Fin N × Fin N × Fin N))
    (fun i (j : Fin N × Fin N × Fin N) => E i
      (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
        ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i))))
    (fun i => uniformResidueCubeLaw (s i)) E r
    (fun S => 3 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ))
    (fun S _ _ => sieve_cube_intersection s hcop A N E S)
  apply hh.trans
  gcongr
  simpa only [card_univ] using sieveIntersectionError_crude univ (fun i => (s i : ℝ))
    Y 3 hY (by norm_num) (fun i _ => ⟨Nat.cast_nonneg _, hs i⟩) N (2 * r)

end TwoPointCorrelations
end MBoundsFiniteRoughSieve

section MBoundsMertensScale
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
end MBoundsMertensScale

section MFourierModFivePrimes
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical Topology

def ModFivePrime (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1

noncomputable def modFiveDensity (one : Bool) : ℝ := if one then 1 / 4 else 3 / 4

noncomputable def modFivePrimesUpTo (one : Bool) (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)

noncomputable def modFiveLogWeight (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0

noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, modFiveLogWeight one p

noncomputable def deletedModFivePrimes (E : Finset ℕ) (one : Bool) (x : ℝ) : Finset ℕ :=
  modFivePrimesUpTo one x \ E

noncomputable def deletedModFiveTheta (E : Finset ℕ) (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ deletedModFivePrimes E one x, Real.log p

def ModFiveThetaInput : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |modFiveTheta one x - modFiveDensity one * x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))

lemma modFiveTheta_eq_sum (one : Bool) (x : ℝ) :
    modFiveTheta one x = ∑ p ∈ modFivePrimesUpTo one x, Real.log p := by
  simp [modFiveTheta, modFivePrimesUpTo, modFiveLogWeight, sum_filter]

lemma modFivePrimesUpTo_prime {one : Bool} {x : ℝ} {p : ℕ}
    (hp : p ∈ modFivePrimesUpTo one x) : p.Prime :=
  (mem_filter.mp hp).2.1

lemma modFivePrimesUpTo_le {one : Bool} {x : ℝ} (hx : 0 ≤ x) {p : ℕ}
    (hp : p ∈ modFivePrimesUpTo one x) : (p : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (mem_Icc.mp (mem_filter.mp hp).1).2

lemma modFivePrimesUpTo_mono (one : Bool) {x y : ℝ} (hxy : x ≤ y) :
    modFivePrimesUpTo one x ⊆ modFivePrimesUpTo one y := by
  intro p hp
  obtain ⟨hp, hsel⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp).1,
    (mem_Icc.mp hp).2.trans (Nat.floor_le_floor hxy)⟩, hsel⟩

lemma modFivePrimesUpTo_disjoint (x y : ℝ) :
    Disjoint (modFivePrimesUpTo true x) (modFivePrimesUpTo false y) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hp' := (mem_filter.mp hp).2.2
  have hq' := (mem_filter.mp hq).2.2
  change p % 5 = 1 at hp'
  change p % 5 ≠ 1 at hq'
  exact hq' hp'

lemma log_nat_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  by_cases hp : p = 0
  · simp [hp]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)

lemma deletedModFiveTheta_error (E : Finset ℕ) (one : Bool) (x : ℝ) :
    |deletedModFiveTheta E one x - modFiveTheta one x| ≤
      ∑ p ∈ E, Real.log p := by
  rw [modFiveTheta_eq_sum]
  have he : deletedModFiveTheta E one x -
      (∑ p ∈ modFivePrimesUpTo one x, Real.log p) =
      -(∑ p ∈ modFivePrimesUpTo one x ∩ E, Real.log p) := by
    unfold deletedModFiveTheta deletedModFivePrimes
    have hs := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ))
      (inter_subset_left : modFivePrimesUpTo one x ∩ E ⊆ modFivePrimesUpTo one x)
    rw [sdiff_inter_self_left] at hs
    linarith
  rw [he, abs_neg, abs_of_nonneg (sum_nonneg (fun p _ => log_nat_nonneg p))]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => log_nat_nonneg p)

theorem ModFiveThetaInput.deleted_error (hP : ModFiveThetaInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (E : Finset ℕ) (one : Bool) (x : ℝ), 2 ≤ x →
      |deletedModFiveTheta E one x - modFiveDensity one * x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) + ∑ p ∈ E, Real.log p := by
  obtain ⟨c, C, hc, hC, h⟩ := hP
  refine ⟨c, C, hc, hC, fun E one x hx => ?_⟩
  calc
    _ = |(modFiveTheta one x - modFiveDensity one * x) +
        (deletedModFiveTheta E one x - modFiveTheta one x)| := by congr 1; ring
    _ ≤ |modFiveTheta one x - modFiveDensity one * x| +
        |deletedModFiveTheta E one x - modFiveTheta one x| := abs_add_le _ _
    _ ≤ _ := add_le_add (h one x hx) (deletedModFiveTheta_error E one x)

end TwoPointCorrelations
end MFourierModFivePrimes

end DyadicChowlaOai007
