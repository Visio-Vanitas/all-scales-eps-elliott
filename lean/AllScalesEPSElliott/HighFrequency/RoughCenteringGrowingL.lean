import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.HighFrequency

open Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section
local notation "𝕋" => AddCircle (1 : ℝ)
local notation "haar" => (@AddCircle.haarAddCircle 1 inferInstance)

/-- Fourier coefficients of the indicator of one class modulo a positive integer. -/
def residueCoeff {l : ℕ} [NeZero l] (b a : ZMod l) : ℂ :=
  (l : ℂ)⁻¹ * ZMod.stdAddChar (a * (-b))

theorem residue_indicator {l : ℕ} [NeZero l] (b x : ZMod l) :
    ∑ a, residueCoeff b a * ZMod.stdAddChar (a * x) = if x = b then 1 else 0 := by
  have he (a : ZMod l) : residueCoeff b a * ZMod.stdAddChar (a*x) =
      (l : ℂ)⁻¹ * ZMod.stdAddChar (a*(x-b)) := by
    rw [residueCoeff, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [he]
  rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l), ZMod.card]
  by_cases hx : x = b <;> simp [hx, sub_eq_zero]

theorem residue_coeff_l1 {l : ℕ} [NeZero l] (b : ZMod l) :
    ∑ a : ZMod l, ‖residueCoeff b a‖ = 1 := by
  simp [residueCoeff, ZMod.stdAddChar_apply, Circle.norm_coe, ZMod.card]

/-- Splitting a sum by shift residues costs at most one factor of the modulus. -/
theorem split_shift_residues {l : ℕ} [NeZero l] (s : Finset ℕ) (f : ℕ → ℂ)
    (C : ℝ) (hc : ∀ r : ZMod l, ‖∑ z ∈ s.filter (fun z : ℕ => (z : ZMod l) = r), f z‖ ≤ C) :
    ‖∑ z ∈ s, f z‖ ≤ (l : ℝ) * C := by
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod l)))
    (g := fun z : ℕ => (z : ZMod l)) (fun _ _ => mem_univ _) f]
  apply (norm_sum_le _ _).trans
  simpa [ZMod.card] using (sum_le_sum (s := (univ : Finset (ZMod l))) (g := fun _ => C)
    (fun r _ => hc r))

/-- Trigonometric polynomial of finitely many labelled frequencies. -/
def trigSum {I : Type*} (s : Finset I) (k : I → ℤ) (w : I → ℂ) : C(𝕋, ℂ) :=
  ∑ i ∈ s, w i • fourier (k i)

private theorem moment_two {I : Type*} (s : Finset I) (k : I → ℤ) (w : I → ℂ) :
    ((∫ θ, ‖trigSum s k w θ‖^2 ∂haar : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, if k i = k j then conj (w i) * w j else 0 := by
  let P := trigSum s k w
  have mapP : ContinuousMap.toLp 2 haar ℂ P = ∑ i ∈ s, w i • fourierLp 2 (k i) := by
    simp [P, trigSum, fourierLp, map_sum, map_smul]
  change ((∫ θ, ‖P θ‖ ^ 2 ∂haar : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj]
  rw [← MeasureTheory.ContinuousMap.inner_toLp haar, mapP, sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  apply sum_congr rfl
  intro j _
  rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))]
  split <;> simp [mul_comm]

private theorem squared_trigSum (s : Finset ℕ) (w : ℕ → ℂ) (h : ℤ) (θ : 𝕋) :
    (trigSum s (fun z => h*z) w θ)^2 = trigSum (s ×ˢ s)
      (fun p => h*(p.1+p.2 : ℤ)) (fun p => w p.1*w p.2) θ := by
  simp only [trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, sq,
    Finset.sum_product, sum_mul, mul_sum, mul_add, fourier_add]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Additive energy as a count of ordered pairs of representations with equal sum. -/
def shiftEnergy (s : Finset ℕ) : ℕ :=
  ∑ p ∈ s ×ˢ s, ((s ×ˢ s).filter (fun q => p.1 + p.2 = q.1 + q.2)).card

/-- The fourth moment with complex weights is bounded by additive energy.
The stride disappears from the equality imposing conservation of frequency. -/
theorem weighted_rough_fourth_moment (s : Finset ℕ) (a : ℕ → ℂ) (h : ℤ) (hh : h ≠ 0)
    (D : ℕ) (hD : 0 < D) (hz : ∀ z ∈ s, D ≤ z) (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) :
    (∫ θ, ‖trigSum s (fun z => h*z) (fun z => a z / z) θ‖ ^ 4 ∂haar)
      ≤ (shiftEnergy s : ℝ) * ((D : ℝ)⁻¹)^4 := by
  let w (z : ℕ) := a z / (z : ℂ)
  let t := s ×ˢ s
  let f (p : ℕ × ℕ) := h*(p.1+p.2 : ℤ)
  let b (p : ℕ × ℕ) := w p.1*w p.2
  have hw (z : ℕ) (hs : z ∈ s) : ‖w z‖ ≤ (D : ℝ)⁻¹ := by
    change ‖a z / (z : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
    exact (mul_le_of_le_one_left (by positivity) (ha z hs)).trans
      (inv_anti₀ (by exact_mod_cast hD) (by exact_mod_cast hz z hs))
  have hb (p : ℕ × ℕ) (hp : p ∈ t) : ‖b p‖ ≤ ((D : ℝ)⁻¹)^2 := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    simpa [b, sq] using mul_le_mul (hw _ h₁) (hw _ h₂) (norm_nonneg _) (by positivity)
  have hp4 (θ : 𝕋) : ‖trigSum s (fun z => h*z) w θ‖^4 = ‖trigSum t f b θ‖ ^ 2 := by
    rw [← squared_trigSum]
    simp [norm_pow, ← pow_mul]
  change (∫ θ, ‖trigSum s (fun z => h*z) w θ‖ ^ 4 ∂haar) ≤ _
  simp_rw [hp4]
  have hi : 0 ≤ (∫ θ, ‖trigSum t f b θ‖^2 ∂haar) := integral_nonneg fun _ => sq_nonneg _
  rw [← Complex.norm_of_nonneg hi, moment_two]
  apply (norm_sum_le _ _).trans
  simp only [shiftEnergy, Nat.cast_sum]
  refine sum_le_sum ?_ |>.trans_eq (Finset.sum_mul ..).symm
  intro p hp
  apply (norm_sum_le _ _).trans
  have hfreq (q : ℕ × ℕ) : f p = f q ↔ p.1 + p.2 = q.1 + q.2 := by
    change h * _ = h * _ ↔ _
    rw [mul_right_inj' hh]
    exact_mod_cast Iff.rfl
  calc
    _ ≤ ∑ q ∈ t, if p.1+p.2=q.1+q.2 then ((D : ℝ)⁻¹)^4 else 0 := by
      apply sum_le_sum
      intro q hq
      simp only [hfreq]
      split
      · rw [norm_mul, Complex.norm_conj]
        simpa only [← pow_add] using mul_le_mul (hb p hp) (hb q hq) (norm_nonneg _) (sq_nonneg _)
      · simp
    _ = _ := by simp [← sum_filter, t]

/-- A fixed residue indicator in a family of short sums keeps the same mean
bound, uniform over the dual frequencies. -/
theorem short_sum_with_residue {l : ℕ} [NeZero l] {V M : Type*}
    (v : Finset V) (s : Finset M) (x : V → M → ZMod l) (b : ZMod l)
    (f : V → M → ℂ) (C : ℝ)
    (hz : ∀ a : ZMod l, ∑ t ∈ v, ‖∑ n ∈ s, f t n * ZMod.stdAddChar (a*x t n)‖ ≤ C) :
    ∑ t ∈ v, ‖∑ n ∈ s, (if x t n = b then f t n else 0)‖ ≤ C := by
  have he (t n) : (if x t n = b then f t n else 0) =
      ∑ a, residueCoeff b a * (f t n * ZMod.stdAddChar (a*x t n)) := by
    have h := congrArg (fun z => f t n * z) (residue_indicator b (x t n))
    simp only [mul_sum] at h
    rw [← Finset.sum_congr rfl (fun a (_ : a ∈ (univ : Finset (ZMod l))) =>
      (mul_left_comm (f t n) (residueCoeff b a) (ZMod.stdAddChar (a*x t n)))), h]
    split <;> simp_all
  simp_rw [he]
  have ht (t) : ‖∑ n ∈ s, ∑ a, residueCoeff b a * (f t n * ZMod.stdAddChar (a*x t n))‖ ≤
      ∑ a, ‖residueCoeff b a‖ * ‖∑ n ∈ s, f t n * ZMod.stdAddChar (a*x t n)‖ := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    simpa [norm_mul] using norm_sum_le univ
      (fun a => residueCoeff b a * ∑ n ∈ s, f t n * ZMod.stdAddChar (a*x t n))
  apply (sum_le_sum fun t _ => ht t).trans
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ a : ZMod l, ‖residueCoeff b a‖ * C := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hz a) (norm_nonneg _)
    _ = C := by rw [← sum_mul, residue_coeff_l1, one_mul]

/-- Combining the dyadic residue estimates with the actual extraction weights.
The set of shifts can depend on the bin, subset and extracted factor. -/
theorem residue_bin_sum_bound {l : ℕ} [NeZero l] {J I Q : Type*}
    (bins : Finset J) (subsets : Finset I) (factors : J → I → Finset Q)
    (weight : J → I → Q → ℝ) (shifts : J → I → Q → Finset ℕ) (f : J → I → Q → ℕ → ℂ)
    (SV C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ j ∈ bins, ∀ i ∈ subsets, ∀ q ∈ factors j i, 0 ≤ weight j i q)
    (hs : ∀ j ∈ bins, ∀ i ∈ subsets, ∑ q ∈ factors j i, weight j i q ≤ SV)
    (hf : ∀ j ∈ bins, ∀ i ∈ subsets, ∀ q ∈ factors j i, ∀ a : ZMod l,
      ‖∑ z ∈ (shifts j i q).filter (fun z : ℕ => (z : ZMod l) = a), f j i q z‖ ≤ C) :
    ‖∑ j ∈ bins, ∑ i ∈ subsets, ∑ q ∈ factors j i,
      (weight j i q : ℂ) * ∑ z ∈ shifts j i q, f j i q z‖ ≤
       bins.card * (subsets.card * (SV * ((l : ℝ)*C))) := by
  have hl : 0 ≤ (l : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hC
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ bins, ∑ _i ∈ subsets, SV * ((l : ℝ)*C) := by
      apply sum_le_sum
      intro j hj
      apply (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro i hi
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ q ∈ factors j i, weight j i q * ((l : ℝ)*C) := by
          apply sum_le_sum
          intro q hq
          rw [norm_mul, Complex.norm_of_nonneg (hw j hj i hi q hq)]
          exact mul_le_mul_of_nonneg_left
            (split_shift_residues _ _ C (hf j hj i hi q hq)) (hw j hj i hi q hq)
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hs j hj i hi) hl
    _ = _ := by simp

/-- The `L/η` bins consume one power of the rough-shift saving. -/
theorem centering_budget {SV L η X bins subsets pieces full remainder : ℝ} {l J : ℕ}
    (hSV : 0 ≤ SV) (hL : 0 < L) (hη : 0 < η)
    (hb : bins ≤ L / η) (hs : subsets ≤ 2^J) (hs₀ : 0 ≤ subsets)
    (hp₀ : 0 ≤ pieces) (hp : pieces ≤ L ^ (-(21:ℝ)/20))
    (hf : full ≤ SV*(η + X⁻¹ + L^(-8:ℤ)))
    (hpart : remainder ≤ bins * (subsets * (SV * ((l : ℝ)*pieces)))) :
    full + remainder ≤ SV * (η + X⁻¹ + L^(-8:ℤ) +
        (l : ℝ)*2^J*η⁻¹*L^(-(1:ℝ)/20)) := by
  have hpart' : remainder ≤ (L/η) * (2^J * (SV * ((l : ℝ)*L^(-(21:ℝ)/20)))) := by
    apply hpart.trans
    gcongr
  have he : L * L^(-(21:ℝ)/20) = L^(-(1:ℝ)/20) := by
    conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL]
    norm_num
  rw [← he]
  exact (add_le_add hf hpart').trans_eq (by ring)

end

end AllScalesEPSElliott.HighFrequency
