import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! The nonbacktracking resolvent path from Lemma `q:noncommuting` of
*Ordinary two-point correlations of multiplicative functions*, Section 7.
We use the pencil `1 + ∑ i, ((1 + t Bᵢ)⁻¹ - 1)`. Its self-adjointness follows
termwise without commuting any operators. -/

namespace AllScalesEPSElliott.DirectedSpectral

open scoped BigOperators NNReal ENNReal

section Path

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def floorRQ (T : E →L[ℂ] E) :=
  ⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient x

private theorem floorRQ_le (T : E →L[ℂ] E) (x : {x : E // x ≠ 0}) :
    floorRQ T ≤ T.rayleighQuotient x := by
  refine ciInf_le ⟨-‖T‖, ?_⟩ x
  rintro _ ⟨y, rfl⟩
  exact neg_le_of_abs_le (T.rayleighQuotient_le_norm _)

variable [Nontrivial E]

private theorem floorRQ_continuous : Continuous (floorRQ (E := E)) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have : Nonempty {x : E // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
  have upper (A B : E →L[ℂ] E) : floorRQ A - floorRQ B ≤ ‖A - B‖ := by
    suffices h : floorRQ A - ‖A - B‖ ≤ floorRQ B by linarith
    apply le_ciInf
    intro x
    have hd := le_of_abs_le ((A - B).rayleighQuotient_le_norm x)
    have hsum := ContinuousLinearMap.rayleighQuotient_add (A - B) B (x := (x : E))
    rw [sub_add_cancel] at hsum
    linarith only [floorRQ_le A x, hd, hsum]
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro A B
  simpa [dist_eq_norm, Real.norm_eq_abs, abs_le, norm_sub_rev B A] using
    And.intro (by linarith only [upper B A, norm_sub_rev B A] : -‖A-B‖ ≤ floorRQ A - floorRQ B)
      (upper A B)

private theorem floorRQ_one : floorRQ (1 : E →L[ℂ] E) = 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have : Nonempty {x : E // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
  have h (x : {x : E // x ≠ 0}) : (1 : E →L[ℂ] E).rayleighQuotient x = 1 := by
    have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr x.property)
    simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, inner_self_eq_norm_sq_to_K,
      ← Complex.ofReal_pow, hn]
  simp [floorRQ, h]

/-- A self-adjoint invertible path issuing from the identity stays positive. -/
theorem pencil_path_nonneg [FiniteDimensional ℂ E] (F : ℝ → E →L[ℂ] E)
    (hc : ContinuousOn F (Set.Icc 0 1)) (hzero : F 0 = 1)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, (F t).IsSymmetric)
    (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (F t)) (v : E) :
    0 ≤ (inner ℂ (F 1 v) v).re := by
  by_cases hv : v = 0
  · simp [hv]
  have hfirst : floorRQ (F 0) = 1 := hzero ▸ floorRQ_one
  have hlast : 0 ≤ floorRQ (F 1) := by
    by_contra! hneg
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' zero_le_one
      (floorRQ_continuous.comp_continuousOn hc)
      (show (0 : ℝ) ∈ Set.Icc (floorRQ (F 1)) (floorRQ (F 0)) from
        ⟨hneg.le, hfirst ▸ zero_le_one⟩)
    have he := (hs t ht).hasEigenvalue_iInf_of_finiteDimensional
    change Module.End.HasEigenvalue (F t : E →ₗ[ℂ] E) ((floorRQ (F t) : ℝ) : ℂ) at he
    change floorRQ (F t) = 0 at heq
    obtain ⟨x, hx, hx0⟩ := he.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, heq, Complex.ofReal_zero, zero_smul] at hx
    exact hx0 ((hi t ht) (hx.trans (map_zero _).symm))
  have hq := hlast.trans (floorRQ_le (F 1) ⟨v, hv⟩)
  simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))).mp hq

end Path

section Resolvent

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The row labelled `i` receives every label except `i`. -/
noncomputable def nonbacktrackingOp (B : ι → E →L[ℂ] E) : (ι → E) →L[ℂ] (ι → E) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi fun i => ∑ j ∈ Finset.univ.erase i,
      (B j).toLinearMap.comp (LinearMap.proj j : (ι → E) →ₗ[ℂ] E))

private theorem nb_apply (B : ι → E →L[ℂ] E) (v : ι → E) (i : ι) :
    nonbacktrackingOp B v i = ∑ j ∈ Finset.univ.erase i, B j (v j) := by
  simp [nonbacktrackingOp, LinearMap.sum_apply]

noncomputable def localInverse (T : E →L[ℂ] E) (u : ℝ) := Ring.inverse (1 + u • T)

noncomputable def pencil (B : ι → E →L[ℂ] E) (u : ℝ) :
    E →L[ℂ] E := 1 + ∑ i, (localInverse (B i) u - 1)

/-- Transfer a kernel vector to its tuple of inverse images. -/
theorem pencil_injective (B : ι → E →L[ℂ] E) (u : ℝ) (hB : ∀ i, IsUnit (1 + u • B i))
    (hH : IsUnit (1 - (u : ℂ) • nonbacktrackingOp B)) : Function.Injective (pencil B u) := by
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  let z (i : ι) := localInverse (B i) u v
  have hr (i : ι) : z i + u • B i (z i) = v := by
    simpa [z, localInverse] using
      congrArg (fun T : E →L[ℂ] E => T v) (Ring.mul_inverse_cancel _ (hB i))
  have hd (i : ι) : z i - v = -(u • B i (z i)) := by rw [← hr i]; abel
  have ht : ∑ i, u • B i (z i) = v := by
    change (1 + ∑ i, (localInverse (B i) u - 1) : E →L[ℂ] E) v = 0 at hv
    simp only [add_apply, one_apply_eq_self, sum_apply, sub_apply] at hv
    change v + ∑ i, (z i - v) = 0 at hv
    symm
    simpa only [hd, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] using hv
  obtain ⟨unit, hu⟩ := hH
  have Hz : (1 - (u : ℂ) • nonbacktrackingOp B) z = 0 := by
    funext i
    change z i - u • nonbacktrackingOp B z i = 0
    rw [nb_apply, Finset.smul_sum, sub_eq_zero]
    have hs := Finset.sum_erase_add Finset.univ (fun j => u • B j (z j)) (Finset.mem_univ i)
    rw [ht, ← hr i] at hs
    exact (add_right_cancel hs).symm
  have hzz : z = 0 := (ContinuousLinearEquiv.ofUnit unit).injective (by
    change (unit : (ι → E) →L[ℂ] (ι → E)) z = (unit : (ι → E) →L[ℂ] (ι → E)) 0
    rw [hu, map_zero]; exact Hz)
  simpa [hzz] using ht.symm

/-- Along the radial segment from zero to `u`, invertibility of both the edge
shifts and the nonbacktracking shift guarantees positivity of the pencil. -/
theorem pencil_nonneg [Nontrivial E] (B : ι → E →L[ℂ] E) (hB : ∀ i, IsSelfAdjoint (B i))
    (u : ℝ) (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, IsUnit (1 + (t*u) • B i))
    (hnb : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (1 - ((t*u : ℝ) : ℂ) • nonbacktrackingOp B))
    (v : E) : 0 ≤ (inner ℂ (pencil B u v) v).re := by
  have hc (i : ι) : ContinuousOn (fun t : ℝ => localInverse (B i) (t*u)) (Set.Icc 0 1) := by
    intro t ht
    obtain ⟨q, hq⟩ := hunit t ht i
    have inv := NormedRing.inverse_continuousAt q
    rw [hq] at inv
    exact ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ => 1 + (s*u) • B i)
      (g := Ring.inverse) inv (show ContinuousWithinAt
      (fun s : ℝ => 1 + (s*u) • B i) (Set.Icc 0 1) t by fun_prop)
  have hcF : ContinuousOn (fun t : ℝ => pencil B (t*u)) (Set.Icc 0 1) :=
    continuousOn_const.add (continuousOn_finsetSum _ fun i _ => (hc i).sub continuousOn_const)
  have hF (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) : (pencil B (t*u)).IsSymmetric := by
    apply IsSelfAdjoint.isSymmetric
    refine (IsSelfAdjoint.one (E →L[ℂ] E)).add (isSelfAdjoint_sum _ fun i _ => ?_)
    apply IsSelfAdjoint.sub _ (IsSelfAdjoint.one _)
    exact ((IsSelfAdjoint.one _).add ((show IsSelfAdjoint (t*u) from rfl).smul (hB i))).ringInverse
  have hz : pencil B (0 * u) = 1 := by simp [pencil, localInverse]
  simpa only [one_mul] using pencil_path_nonneg (fun t => pencil B (t*u)) hcF hz hF
    (fun t ht => pencil_injective B (t*u) (hunit t ht) (hnb t ht)) v

end Resolvent

end AllScalesEPSElliott.DirectedSpectral

namespace AllScalesEPSElliott.DirectedSpectral

open scoped BigOperators NNReal ENNReal

variable {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def test (v : E) : E →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)

private theorem test_apply (v x : E) : test v x = (inner ℂ v x).re := rfl

variable [FiniteDimensional ℂ E]

/-- The second order remainder needs only a bound on the inverse applied to `T v`. -/
private theorem one_edge_remainder (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (u : ℝ) (hu : ‖u • T‖ ≤ 1 / 2) (huT : IsUnit (1 + u • T)) (v : E) :
    test v (localInverse T u v - v) + u * test v (T v) ≤ 2 * u ^ 2 * ‖T v‖ ^ 2 := by
  let y := localInverse T u (T v)
  have hy : y + u • T y = T v := by
    simpa [y, localInverse] using
      congrArg (fun A : E →L[ℂ] E => A (T v)) (Ring.mul_inverse_cancel _ huT)
  have hz : localInverse T u v + u • y = v := by
    simpa [localInverse, y] using
      congrArg (fun A : E →L[ℂ] E => A v) (Ring.inverse_mul_cancel _ huT)
  have hybound : ‖y‖ ≤ 2 * ‖T v‖ := by
    have h := norm_sub_le (T v) (u • T y)
    rw [← eq_sub_of_add_eq hy] at h
    have h' := ((u • T).le_opNorm y).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg y))
    change ‖u • T y‖ ≤ (1 / 2 : ℝ) * ‖y‖ at h'
    linarith
  have htv : test v (T y) ≤ ‖T v‖ * ‖y‖ := by
    exact (congrArg Complex.re (hT.isSymmetric v y)).symm.le.trans (re_inner_le_norm (𝕜 := ℂ) (T v) y)
  have ht := mul_le_mul_of_nonneg_left
    (htv.trans (mul_le_mul_of_nonneg_left hybound (norm_nonneg _))) (sq_nonneg u)
  have hys := congrArg (test v) hy
  have hzs := congrArg (test v) hz
  simp only [map_add, map_smul, smul_eq_mul] at hys hzs
  rw [map_sub, ← hys]
  linarith only [hzs, ht]

private theorem pencil_estimate [Nontrivial E] (B : ι → E →L[ℂ] E)
    (hs : ∀ i, IsSelfAdjoint (B i)) (u : ℝ)
    (hu : ∀ i, ‖u • B i‖ ≤ 1 / 2) (hunit : ∀ i, IsUnit (1 + u • B i))
    (v : E) (hpos : 0 ≤ (inner ℂ (pencil B u v) v).re) :
    u * test v ((∑ i, B i) v) ≤ ‖v‖ ^ 2 + 2 * u ^ 2 * ∑ i, ‖B i v‖ ^ 2 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    one_edge_remainder (B i) (hs i) u (hu i) (hunit i) v
  have h0 : 0 ≤ test v (pencil B u v) := by
    exact hpos.trans_eq (inner_re_symm (𝕜 := ℂ) _ _)
  have hself : test v v = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [pencil, add_apply, one_apply_eq_self, sum_apply, sub_apply, map_add, map_sum,
    hself] at h0
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [sum_apply, map_sum]
  linarith only [hsum, h0]

variable [DecidableEq ι]

/-- Common-bound form of the transfer estimate. -/
theorem noncommuting_transfer_bound (B : ι → E →L[ℂ] E) (hs : ∀ i, IsSelfAdjoint (B i))
    (P : E →L[ℂ] E) (hP : IsStarProjection P) (m : ℝ≥0)
    (hn : ∀ i, ‖B i‖ ≤ (m : ℝ))
    (hq : ∀ x, P x = x → ∑ i, ‖B i x‖ ^ 2 ≤ (m : ℝ) ^ 2 * ‖x‖ ^ 2)
    (hr : spectralRadius ℂ (nonbacktrackingOp B) ≤ (m : ℝ≥0∞)) :
    ‖P * (∑ i, B i) * P‖ ≤ 3 * (m : ℝ) := by
  nontriviality E
  rcases eq_zero_or_pos m with h | hm
  · have hz i := norm_eq_zero.mp (le_antisymm ((hn i).trans_eq (by simp [h])) (norm_nonneg _))
    simp [hz, h]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let t := (2 * (m : ℝ))⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have htm : t * (m : ℝ) = 1 / 2 := by dsimp [t]; field_simp
  have ht' : t < (m : ℝ)⁻¹ := by
    apply (inv_lt_inv₀ (by positivity) hm').mpr
    linarith
  have hsmall (u : ℝ) (hu : |u| ≤ t) (i : ι) : ‖u • B i‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, ← htm]
    exact mul_le_mul hu (hn i) (norm_nonneg _) ht.le
  have hedge (u : ℝ) (hu : |u| ≤ t) (i : ι) : IsUnit (1 + u • B i) := by
    have he : ‖-(u • B i)‖ < 1 := by simpa using (hsmall u hu i).trans_lt (by norm_num)
    simpa using isUnit_one_sub_of_norm_lt_one he
  have hnbi (u : ℝ) (hu : |u| ≤ t) : IsUnit (1 - (u : ℂ) • nonbacktrackingOp B) := by
    apply spectrum.isUnit_one_sub_smul_of_lt_inv_radius (𝕜 := ℂ) (a := nonbacktrackingOp B) (z := (u : ℂ))
    apply lt_of_lt_of_le _ (ENNReal.inv_le_inv.mpr hr)
    rw [← ENNReal.coe_inv hm.ne']
    apply ENNReal.coe_lt_coe.mpr
    change ‖(u : ℂ)‖₊ < m⁻¹
    exact_mod_cast (show ‖(u : ℂ)‖ < ((m⁻¹ : ℝ≥0) : ℝ) by simpa using hu.trans_lt ht')
  have hform (v : E) (hv : P v = v) :
      |test v ((∑ i, B i) v)| ≤ 3 * (m : ℝ) * ‖v‖ ^ 2 := by
    have huform (u : ℝ) (hu : |u| ≤ t) :
        u * test v ((∑ i, B i) v) ≤ ‖v‖ ^ 2 + 2 * u ^ 2 * ((m : ℝ)^2 * ‖v‖^2) := by
      have hh (s : ℝ) (hs' : s ∈ Set.Icc (0 : ℝ) 1) : |s * u| ≤ t := by
        rw [abs_mul, abs_of_nonneg hs'.1]
        exact (mul_le_of_le_one_left (abs_nonneg u) hs'.2).trans hu
      have hpos := pencil_nonneg B hs u (fun s hs' => hedge _ (hh s hs'))
        (fun s hs' => hnbi _ (hh s hs')) v
      exact (pencil_estimate B hs u (hsmall u hu) (hedge u hu) v hpos).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq v hv) (show 0 ≤ 2 * u ^ 2 by positivity)))
    have h₁ := huform t (abs_of_pos ht).le
    have h₂ := huform (-t) (by rw [abs_neg, abs_of_pos ht])
    have hbudget : ‖v‖ ^ 2 + 2 * t ^ 2 * ((m : ℝ)^2 * ‖v‖^2) =
        t * (3 * (m : ℝ) * ‖v‖ ^ 2) := by dsimp [t]; field_simp; ring
    rw [hbudget] at h₁
    rw [neg_sq, hbudget, neg_mul] at h₂
    exact abs_le.mpr ⟨by
      apply le_of_mul_le_mul_left (a := t) _ ht
      linarith only [h₂, mul_neg t (3 * (m : ℝ) * ‖v‖ ^ 2)], (mul_le_mul_iff_right₀ ht).mp h₁⟩
  let S := ∑ i, B i
  have hS : IsSelfAdjoint S := isSelfAdjoint_sum _ (fun i _ => hs i)
  have hcomp : IsSelfAdjoint (P*S*P) := by
    change star (P*S*P) = P*S*P
    simp [star_mul, hP.isSelfAdjoint.star_eq, hS.star_eq, mul_assoc]
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hcomp.isSymmetric]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hfx : P (P x) = P x := congrArg (fun T : E →L[ℂ] E => T x) hP.isIdempotentElem.eq
  have hpx : ‖P x‖ ≤ ‖x‖ := (P.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le P hP))
  have he : (inner ℂ ((P*S*P) x) x).re = test (P x) (S (P x)) :=
    (congrArg Complex.re (hP.isSelfAdjoint.isSymmetric (S (P x)) x)).trans
      (inner_re_symm (𝕜 := ℂ) _ _)
  have := hform (P x) hfx
  change |(inner ℂ ((P*S*P) x) x).re / ‖x‖^2| ≤ _
  rw [abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx)), he]
  exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpx 2)
    (by positivity))

/-- Lemma `q:noncommuting` with the norm bound, projected square bound, and
nonbacktracking spectral radius stated separately. -/
theorem noncommuting_transfer (B : ι → E →L[ℂ] E) (hs : ∀ i, IsSelfAdjoint (B i))
    (P : E →L[ℂ] E) (hP : IsStarProjection P) (a b : ℝ≥0)
    (hn : ∀ i, ‖B i‖ ≤ (a : ℝ))
    (hq : ∀ x, P x = x → ∑ i, ‖B i x‖ ^ 2 ≤ (b : ℝ) ^ 2 * ‖x‖ ^ 2) :
    ‖P * (∑ i, B i) * P‖ ≤
      3 * ((max a (max b (spectralRadius ℂ (nonbacktrackingOp B)).toNNReal) : ℝ≥0) : ℝ) := by
  let ρ := spectralRadius ℂ (nonbacktrackingOp B)
  let m := max a (max b ρ.toNNReal)
  have ha : a ≤ m := le_max_left _ _
  have hb : b ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hρ : ρ ≠ ⊤ := ((spectralRadius_le_nnNorm (𝕜 := ℂ) (nonbacktrackingOp B)).trans_lt ENNReal.coe_lt_top).ne
  apply noncommuting_transfer_bound B hs P hP m (fun i => (hn i).trans (by exact_mod_cast ha))
  · intro x hx
    exact (hq x hx).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ b.coe_nonneg (by exact_mod_cast hb) 2) (sq_nonneg _))
  · change ρ ≤ (m : ℝ≥0∞)
    calc
      ρ = (ρ.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hρ).symm
      _ ≤ _ := ENNReal.coe_le_coe.mpr ((le_max_right b ρ.toNNReal).trans (le_max_right a _))

end AllScalesEPSElliott.DirectedSpectral
