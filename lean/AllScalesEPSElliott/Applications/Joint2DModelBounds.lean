import AllScalesEPSElliott.Applications.Joint2DModelLLT
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Quantitative 2D independent-prime local limit theorem (`O(V^{-3/2})` uniformly in `(k₁, k₂) ∈ ℤ²`),
small-prime `{2, 3}` peel-off, and Lipschitz/parameter-variation bounds for `gaussian2D U k₁ k₂`.
-/

namespace AllScalesEPSElliott

open MeasureTheory Real Finset
open scoped Classical

noncomputable section

private theorem prod_sub_prod_le {α : Type*} [DecidableEq α] (s : Finset α) (a b : α → ℂ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ * ∏ j ∈ s.erase i, max ‖a j‖ ‖b j‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Finset.erase_insert hx]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => le_max_left _ _)
    · rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hi
      have hne : x ≠ i := fun h => hx (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hx])]
      have h1 : ‖b x‖ ≤ max ‖a x‖ ‖b x‖ := le_max_right _ _
      calc ‖b x‖ * (‖a i - b i‖ * ∏ j ∈ s.erase i, max ‖a j‖ ‖b j‖)
          = ‖a i - b i‖ * (‖b x‖ * ∏ j ∈ s.erase i, max ‖a j‖ ‖b j‖) := by ring
        _ ≤ ‖a i - b i‖ * (max ‖a x‖ ‖b x‖ * ∏ j ∈ s.erase i, max ‖a j‖ ‖b j‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
              (Finset.prod_nonneg fun _ _ => le_trans (norm_nonneg _) (le_max_left _ _))) (norm_nonneg _)

private def env2D (u₁ u₂ : ℝ) : ℝ :=
  exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2) *
    (120 * (|u₁| + |u₂|) + 1600 * (u₁ ^ 2 + u₂ ^ 2) + 1600 * (|u₁| ^ 3 + |u₂| ^ 3))

private theorem env2D_integrable : Integrable (fun p : ℝ × ℝ => env2D p.1 p.2) := by
  have h1 (k : ℕ) (hk : k ≤ 3) : Integrable (fun u : ℝ => |u| ^ k * exp (-2 * u ^ 2)) := by
    have hdom : Integrable (fun u : ℝ => 4 * exp (-1 * u ^ 2)) :=
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul 4
    refine hdom.mono' (by fun_prop) (.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp : (1 + u ^ 2 / 2) ^ 2 ≤ exp (u ^ 2) := by
      have hle : 1 + u ^ 2 / 2 ≤ exp (u ^ 2 / 2) := by linarith [add_one_le_exp (u ^ 2 / 2)]
      have h' := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + u ^ 2 / 2) hle 2
      rwa [← Real.exp_nat_mul, show (2 : ℕ) * (u ^ 2 / 2) = u ^ 2 by push_cast; ring] at h'
    have hpow : |u| ^ k ≤ 4 * (1 + u ^ 2 / 2) ^ 2 := by
      have hu4 : |u| ^ k ≤ 1 + |u| ^ 4 := by
        by_cases h1 : |u| ≤ 1
        · linarith [pow_le_one₀ (abs_nonneg u) h1 (n := k), pow_nonneg (abs_nonneg u) 4]
        · have hge : 1 ≤ |u| := by linarith
          linarith [pow_le_pow_right₀ hge (by omega : k ≤ 4)]
      have hsq4 : |u| ^ 4 = (u ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
      nlinarith [sq_nonneg (u ^ 2), hu4, hsq4]
    calc |u| ^ k * exp (-2 * u ^ 2)
        ≤ (4 * exp (u ^ 2)) * exp (-2 * u ^ 2) := mul_le_mul_of_nonneg_right (hpow.trans (by linarith)) (exp_pos _).le
      _ = 4 * (exp (u ^ 2) * exp (-2 * u ^ 2)) := by ring
      _ = 4 * exp (-1 * u ^ 2) := by rw [← Real.exp_add]; congr 2; ring
  have hprod (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ 3) (hk₂ : k₂ ≤ 3) :
      Integrable (fun p : ℝ × ℝ => (|p.1| ^ k₁ * exp (-2 * p.1 ^ 2)) * (|p.2| ^ k₂ * exp (-2 * p.2 ^ 2))) :=
    (h1 k₁ hk₁).mul_prod (h1 k₂ hk₂)
  have heq : (fun p : ℝ × ℝ => env2D p.1 p.2) = fun p =>
      120 * ((|p.1| ^ 1 * exp (-2 * p.1 ^ 2)) * (|p.2| ^ 0 * exp (-2 * p.2 ^ 2))) +
      120 * ((|p.1| ^ 0 * exp (-2 * p.1 ^ 2)) * (|p.2| ^ 1 * exp (-2 * p.2 ^ 2))) +
      1600 * ((|p.1| ^ 2 * exp (-2 * p.1 ^ 2)) * (|p.2| ^ 0 * exp (-2 * p.2 ^ 2))) +
      1600 * ((|p.1| ^ 0 * exp (-2 * p.1 ^ 2)) * (|p.2| ^ 2 * exp (-2 * p.2 ^ 2))) +
      1600 * ((|p.1| ^ 3 * exp (-2 * p.1 ^ 2)) * (|p.2| ^ 0 * exp (-2 * p.2 ^ 2))) +
      1600 * ((|p.1| ^ 0 * exp (-2 * p.1 ^ 2)) * (|p.2| ^ 3 * exp (-2 * p.2 ^ 2))) := by
    ext ⟨u₁, u₂⟩; dsimp only [env2D]; simp only [pow_zero, pow_one, sq_abs]; ring
  rw [heq]
  exact ((((((hprod 1 0 (by decide) (by decide)).const_mul 120).add
    ((hprod 0 1 (by decide) (by decide)).const_mul 120)).add
    ((hprod 2 0 (by decide) (by decide)).const_mul 1600)).add
    ((hprod 0 2 (by decide) (by decide)).const_mul 1600)).add
    ((hprod 3 0 (by decide) (by decide)).const_mul 1600)).add
    ((hprod 0 3 (by decide) (by decide)).const_mul 1600)

private def g2DHat (V a₁ a₂ : ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (V : ℂ) * (a₁ : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (a₁ : ℂ) ^ 2) *
  Complex.exp (2 * π * Complex.I * (V : ℂ) * (a₂ : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (a₂ : ℂ) ^ 2)

private theorem small_freq_algebra {V W s a₁ a₂ : ℝ} (hW0 : 0 ≤ W) (hs1 : 1 ≤ s) (hs2 : s ^ 2 = V) :
    (2 * W * (|2 * π * a₁| + |2 * π * a₂|) + 8 * W * ((2 * π * a₁) ^ 2 + (2 * π * a₂) ^ 2) +
      V * (|2 * π * a₁| ^ 3 + |2 * π * a₂| ^ 3)) *
      (3 * (exp (-2 * (s * a₁) ^ 2) * exp (-2 * (s * a₂) ^ 2))) ≤
      ((1 + W) / s) * env2D (s * a₁) (s * a₂) := by
  set t₁ := 2 * π * a₁ with ht₁_def
  set t₂ := 2 * π * a₂ with ht₂_def
  set u₁ := s * a₁ with hu₁_def
  set u₂ := s * a₂ with hu₂_def
  have hspos : 0 < s := by linarith
  have h1 : |t₁| + |t₂| = (2 * π / s) * (|u₁| + |u₂|) := by
    rw [ht₁_def, ht₂_def, hu₁_def, hu₂_def]
    simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hspos]
    field_simp [hspos.ne']
  have h2 : t₁ ^ 2 + t₂ ^ 2 = (4 * π ^ 2 / s ^ 2) * (u₁ ^ 2 + u₂ ^ 2) := by
    rw [ht₁_def, ht₂_def, hu₁_def, hu₂_def]; field_simp [hspos.ne']; ring
  have h3 : V * (|t₁| ^ 3 + |t₂| ^ 3) = (8 * π ^ 3 / s) * (|u₁| ^ 3 + |u₂| ^ 3) := by
    rw [ht₁_def, ht₂_def, hu₁_def, hu₂_def]
    simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hspos]
    rw [← hs2]; field_simp [hspos.ne']; ring
  have hW_le : W ≤ 1 + W := by linarith
  have h1_le : 1 ≤ 1 + W := by linarith
  have hpi4 : π ≤ 4 := pi_lt_four.le
  have hpi2 : π ^ 2 ≤ 16 := by nlinarith [pi_pos, hpi4]
  have hpi3 : π ^ 3 ≤ 64 := by nlinarith [pi_pos, hpi4, hpi2]
  have hA : 3 * (2 * W * (|t₁| + |t₂|)) ≤ ((1 + W) / s) * (120 * (|u₁| + |u₂|)) := by
    rw [h1]; have : 6 * (2 * π) ≤ 120 := by linarith
    have := mul_le_mul (mul_le_mul hW_le this (by positivity) (by linarith)) (le_rfl : |u₁| + |u₂| ≤ |u₁| + |u₂|) (by positivity) (by positivity)
    have hdiv := div_le_div_of_nonneg_right this hspos.le
    linarith only [hdiv, show 3 * (2 * W * (2 * π / s * (|u₁| + |u₂|))) = W * (6 * (2 * π)) * (|u₁| + |u₂|) / s by ring,
      show (1 + W) / s * (120 * (|u₁| + |u₂|)) = (1 + W) * 120 * (|u₁| + |u₂|) / s by ring]
  have hB : 3 * (8 * W * (t₁ ^ 2 + t₂ ^ 2)) ≤ ((1 + W) / s) * (1600 * (u₁ ^ 2 + u₂ ^ 2)) := by
    rw [h2]; have hsle : 1 / s ^ 2 ≤ 1 / s := div_le_div_of_nonneg_left zero_le_one hspos (by nlinarith)
    have h24 : 24 * (4 * π ^ 2) ≤ 1600 := by linarith
    have h1' := mul_le_mul_of_nonneg_left hsle (show 0 ≤ 24 * W * (4 * π ^ 2) * (u₁ ^ 2 + u₂ ^ 2) by positivity)
    have h2' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hW_le h24 (by positivity) (by linarith)) (add_nonneg (sq_nonneg u₁) (sq_nonneg u₂))) hspos.le
    linarith only [h1', h2',
      show 3 * (8 * W * (4 * π ^ 2 / s ^ 2 * (u₁ ^ 2 + u₂ ^ 2))) = 24 * W * (4 * π ^ 2) * (u₁ ^ 2 + u₂ ^ 2) * (1 / s ^ 2) by ring,
      show 24 * W * (4 * π ^ 2) * (u₁ ^ 2 + u₂ ^ 2) * (1 / s) = W * (24 * (4 * π ^ 2)) * (u₁ ^ 2 + u₂ ^ 2) / s by ring,
      show (1 + W) / s * (1600 * (u₁ ^ 2 + u₂ ^ 2)) = (1 + W) * 1600 * (u₁ ^ 2 + u₂ ^ 2) / s by ring]
  have hC : 3 * (V * (|t₁| ^ 3 + |t₂| ^ 3)) ≤ ((1 + W) / s) * (1600 * (|u₁| ^ 3 + |u₂| ^ 3)) := by
    rw [h3]; have h24 : 24 * π ^ 3 ≤ 1600 := by linarith
    have h2' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul h1_le h24 (by positivity) (by linarith)) (by positivity : 0 ≤ |u₁| ^ 3 + |u₂| ^ 3)) hspos.le
    linarith only [h2',
      show 3 * (8 * π ^ 3 / s * (|u₁| ^ 3 + |u₂| ^ 3)) = 1 * (24 * π ^ 3) * (|u₁| ^ 3 + |u₂| ^ 3) / s by ring,
      show (1 + W) / s * (1600 * (|u₁| ^ 3 + |u₂| ^ 3)) = (1 + W) * 1600 * (|u₁| ^ 3 + |u₂| ^ 3) / s by ring]
  have hcomb : 3 * (2 * W * (|t₁| + |t₂|) + 8 * W * (t₁ ^ 2 + t₂ ^ 2) + V * (|t₁| ^ 3 + |t₂| ^ 3)) ≤
      ((1 + W) / s) * (120 * (|u₁| + |u₂|) + 1600 * (u₁ ^ 2 + u₂ ^ 2) + 1600 * (|u₁| ^ 3 + |u₂| ^ 3)) := by
    linarith only [hA, hB, hC]
  dsimp only [env2D]
  calc (2 * W * (|t₁| + |t₂|) + 8 * W * (t₁ ^ 2 + t₂ ^ 2) + V * (|t₁| ^ 3 + |t₂| ^ 3)) *
        (3 * (exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2)))
      = (3 * (2 * W * (|t₁| + |t₂|) + 8 * W * (t₁ ^ 2 + t₂ ^ 2) + V * (|t₁| ^ 3 + |t₂| ^ 3))) *
        (exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2)) := by ring
    _ ≤ (((1 + W) / s) * (120 * (|u₁| + |u₂|) + 1600 * (u₁ ^ 2 + u₂ ^ 2) + 1600 * (|u₁| ^ 3 + |u₂| ^ 3))) *
        (exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2)) := mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = ((1 + W) / s) * (exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2) *
        (120 * (|u₁| + |u₂|) + 1600 * (u₁ ^ 2 + u₂ ^ 2) + 1600 * (|u₁| ^ 3 + |u₂| ^ 3))) := by ring

/-- Small-frequency (`|2π a₁| ≤ 1, |2π a₂| ≤ 1`) product comparison on `p ≥ 5`. -/
private theorem small_freq_product_err (m₁ m₂ : PrimeCountMode) (S : Finset ℕ)
    (hS5 : ∀ p ∈ S, 5 ≤ p) (V W s : ℝ)
    (hV : V = ∑ p ∈ S, ((p : ℝ))⁻¹) (hW : W = ∑ p ∈ S, ((p : ℝ)⁻¹) ^ 2) (hs : s = sqrt V)
    (hV1 : 1 ≤ V) (a₁ a₂ : ℝ)
    (ht₁ : |2 * π * a₁| ≤ 1) (ht₂ : |2 * π * a₂| ≤ 1) :
    ‖(∏ q : S, factor2D m₁ m₂ ((q : ℕ) : ℝ)⁻¹ (2 * π * a₁) (2 * π * a₂)) - g2DHat V a₁ a₂‖ ≤
      ((1 + W) / s) * env2D (s * a₁) (s * a₂) := by
  set t₁ := 2 * π * a₁ with ht₁_def
  set t₂ := 2 * π * a₂ with ht₂_def
  set u₁ := s * a₁ with hu₁_def
  set u₂ := s * a₂ with hu₂_def
  have hVpos : 0 < V := by linarith
  have hs1 : 1 ≤ s := hs ▸ Real.one_le_sqrt.mpr hV1
  have hspos : 0 < s := by linarith
  have hs2 : s ^ 2 = V := by rw [hs, sq_sqrt hVpos.le]
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht₁π : |t₁| ≤ π := ht₁.trans (by linarith [pi_gt_three])
  have ht₂π : |t₂| ≤ π := ht₂.trans (by linarith [pi_gt_three])
  have hexp_eq : exp (-V * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) = exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2) := by
    rw [← Real.exp_add]; congr 1; rw [ht₁_def, ht₂_def, hu₁_def, hu₂_def, ← hs2]; field_simp [pi_ne_zero]; ring
  let fac (q : ℕ) : ℂ := factor2D m₁ m₂ ((q : ℝ))⁻¹ t₁ t₂
  let gfac (q : ℕ) : ℂ := Complex.exp (((((q : ℝ)⁻¹ : ℝ) : ℂ)) * (Complex.I * (t₁ : ℂ) - (t₁ : ℂ) ^ 2 / 2) +
      ((((q : ℝ)⁻¹ : ℝ) : ℂ)) * (Complex.I * (t₂ : ℂ) - (t₂ : ℂ) ^ 2 / 2))
  have hgprod : g2DHat V a₁ a₂ = ∏ q : S, gfac (q : ℕ) := by
    rw [Finset.prod_coe_sort S gfac]; unfold gfac g2DHat
    rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
    have hsum_eq : (∑ q ∈ S, (((((q : ℝ)⁻¹ : ℝ) : ℂ)) * (Complex.I * (t₁ : ℂ) - (t₁ : ℂ) ^ 2 / 2) +
        ((((q : ℝ)⁻¹ : ℝ) : ℂ)) * (Complex.I * (t₂ : ℂ) - (t₂ : ℂ) ^ 2 / 2))) =
        (V : ℂ) * ((Complex.I * (t₁ : ℂ) - (t₁ : ℂ) ^ 2 / 2) + (Complex.I * (t₂ : ℂ) - (t₂ : ℂ) ^ 2 / 2)) := by
      simp_rw [← mul_add]; rw [← Finset.sum_mul, hV]; push_cast; rfl
    rw [hsum_eq, ht₁_def, ht₂_def]; push_cast; ring
  rw [hgprod]
  have htel := prod_sub_prod_le (Finset.univ : Finset S) (fun q => fac q.1) (fun q => gfac q.1)
  refine htel.trans ?_
  have hr4 (q : S) : ((q : ℕ) : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ (q : ℕ) by have := hS5 q q.2; omega))
  have hmax (q : S) : max ‖fac q.1‖ ‖gfac q.1‖ ≤ exp (-((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) := by
    apply max_le (norm_factor2D_le m₁ m₂ (by positivity) (hr4 q) ht₁π ht₂π)
    dsimp only [gfac]; rw [Complex.norm_exp, exp_le_exp]
    have hre : ((((((q : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) * (Complex.I * (t₁ : ℂ) - (t₁ : ℂ) ^ 2 / 2) +
        (((((q : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) * (Complex.I * (t₂ : ℂ) - (t₂ : ℂ) ^ 2 / 2)).re = -((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / 2 := by
      simp [Complex.mul_re, Complex.mul_im, sq]; ring
    rw [hre]; have hpi2 : 1 ≤ π ^ 2 := by nlinarith [pi_gt_three]
    rw [show -((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / 2 = -(((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / 2) by ring,
      show -((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2) = -(((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) by ring,
      neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hprod_erase (q : S) : (∏ j ∈ (Finset.univ : Finset S).erase q, max ‖fac j.1‖ ‖gfac j.1‖) ≤
      3 * (exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2)) := by
    have h1 : (∏ j ∈ (Finset.univ : Finset S).erase q, max ‖fac j.1‖ ‖gfac j.1‖) ≤
        ∏ j ∈ (Finset.univ : Finset S).erase q, exp (-((j : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) :=
      Finset.prod_le_prod₀ (fun _ _ => le_trans (norm_nonneg _) (le_max_left _ _)) (fun j _ => hmax j)
    refine h1.trans ?_
    rw [← Real.exp_sum, ← hexp_eq]
    have hsum_er : (∑ j ∈ (Finset.univ : Finset S).erase q, -((j : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) =
        -V * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2) + ((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2) := by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset S)
        (fun j : S => -((j : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) (mem_univ q)
      have htot : (∑ j : S, -((j : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) = -V * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2) := by
        rw [Finset.sum_coe_sort S (fun j : ℕ => -((j : ℝ))⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)),
          ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_neg_distrib, ← hV]
      have hneg_q : -((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2) =
          -(((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) := by ring
      linarith only [hadd, htot, hneg_q]
    rw [hsum_er, Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have hle1 : ((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2) ≤ 1 := by
      have h1sq : t₁ ^ 2 ≤ π ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht₁π 2
      have h2sq : t₂ ^ 2 ≤ π ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht₂π 2
      have hts : t₁ ^ 2 + t₂ ^ 2 ≤ 2 * π ^ 2 := by linarith
      rw [div_le_one (by positivity)]; nlinarith [hr4 q]
    exact (exp_le_exp.mpr hle1).trans (by linarith [exp_one_lt_d9])
  have hterm (q : S) : ‖fac q.1 - gfac q.1‖ * ∏ j ∈ (Finset.univ : Finset S).erase q, max ‖fac j.1‖ ‖gfac j.1‖ ≤
      (2 * ((q : ℕ) : ℝ)⁻¹ ^ 2 * (|t₁| + |t₂|) + 8 * ((q : ℕ) : ℝ)⁻¹ ^ 2 * (t₁ ^ 2 + t₂ ^ 2) +
        ((q : ℕ) : ℝ)⁻¹ * (|t₁| ^ 3 + |t₂| ^ 3)) * (3 * (exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2))) := by
    have hq0 : (0 : ℝ) ≤ ((q : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hf : ‖fac q.1 - gfac q.1‖ ≤ 2 * ((q : ℕ) : ℝ)⁻¹ ^ 2 * (|t₁| + |t₂|) +
        8 * ((q : ℕ) : ℝ)⁻¹ ^ 2 * (t₁ ^ 2 + t₂ ^ 2) + ((q : ℕ) : ℝ)⁻¹ * (|t₁| ^ 3 + |t₂| ^ 3) :=
      factor2D_sub_gauss_le m₁ m₂ hq0 (hr4 q) ht₁ ht₂
    exact mul_le_mul hf (hprod_erase q)
      (Finset.prod_nonneg fun _ _ => le_trans (norm_nonneg _) (le_max_left _ _)) (by positivity)
  have hsum_id : (∑ q : S, (2 * ((q : ℕ) : ℝ)⁻¹ ^ 2 * (|t₁| + |t₂|) + 8 * ((q : ℕ) : ℝ)⁻¹ ^ 2 * (t₁ ^ 2 + t₂ ^ 2) +
        ((q : ℕ) : ℝ)⁻¹ * (|t₁| ^ 3 + |t₂| ^ 3))) =
      2 * W * (|t₁| + |t₂|) + 8 * W * (t₁ ^ 2 + t₂ ^ 2) + V * (|t₁| ^ 3 + |t₂| ^ 3) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_coe_sort S (fun q : ℕ => ((q : ℝ)⁻¹) ^ 2), Finset.sum_coe_sort S (fun q : ℕ => (q : ℝ)⁻¹),
      ← hW, ← hV]
  refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
  rw [← Finset.sum_mul, hsum_id]
  exact small_freq_algebra hW0 hs1 hs2

/-- Uniform 2D independent-prime LLT on primes `p ≥ 5`: error `O((1 + W) / V^{3/2})`. -/
theorem primeModel2D_uniform_llt_ge5 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m₁ m₂ : PrimeCountMode) (S : Finset ℕ),
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, 5 ≤ p) →
      let V := ∑ p ∈ S, ((p : ℝ))⁻¹
      1 ≤ V → ∀ k₁ k₂ : ℤ,
        |(primeModel2D m₁ m₂ S).real {(k₁, k₂)} - gaussian2D V k₁ k₂| ≤
          K * (1 + ∑ p ∈ S, ((p : ℝ)⁻¹) ^ 2) / V ^ (3 / 2 : ℝ) := by
  let K : ℝ := ∫ p : ℝ × ℝ, env2D p.1 p.2
  refine ⟨K, integral_nonneg fun p => by dsimp only [env2D]; positivity, ?_⟩
  intro m₁ m₂ S hSp hS5 V hV1 k₁ k₂
  have hVpos : 0 < V := by linarith
  let s : ℝ := sqrt V
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hV1
  have hspos : 0 < s := by linarith
  have hs2 : s ^ 2 = V := sq_sqrt hVpos.le
  have hs3 : s ^ 3 = V ^ (3 / 2 : ℝ) := by
    rw [show s = V ^ (1 / 2 : ℝ) from sqrt_eq_rpow V, ← rpow_natCast, ← rpow_mul hVpos.le]; norm_num
  let W : ℝ := ∑ p ∈ S, ((p : ℝ)⁻¹) ^ 2
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let probs (p : S) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hSp p p.2).two_le))
  have hprob : IsProbabilityMeasure (primeModel2D m₁ m₂ S) := by
    unfold primeModel2D independentJumpLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  let Q : Set (ℝ × ℝ) := Set.Ioc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Ioc (-(1 / 2) : ℝ) (1 / 2)
  have hQ : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Ioc
  let win (p : ℝ × ℝ) : ℂ := Q.indicator (fun q => charFun2D (primeModel2D m₁ m₂ S) q.1 q.2) p
  have hinv : ((primeModel2D m₁ m₂ S).real {(k₁, k₂)} : ℂ) =
      ∫ p : ℝ × ℝ, additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * win p := by
    rw [lattice2D_fourier_inversion (primeModel2D m₁ m₂ S) k₁ k₂, ← integral_indicator hQ]
    apply integral_congr_ae; filter_upwards with p
    by_cases hp : p ∈ Q <;> simp [win, hp]
  have hgauss : (gaussian2D V k₁ k₂ : ℂ) =
      ∫ p : ℝ × ℝ, additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * g2DHat V p.1 p.2 := by
    have hpt (p : ℝ × ℝ) : additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * g2DHat V p.1 p.2 =
        (additiveChar p.1 (-k₁) * Complex.exp (2 * π * Complex.I * (V : ℂ) * (p.1 : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (p.1 : ℂ) ^ 2)) *
        (additiveChar p.2 (-k₂) * Complex.exp (2 * π * Complex.I * (V : ℂ) * (p.2 : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (p.2 : ℂ) ^ 2)) := by
      unfold g2DHat; ring
    simp_rw [hpt]
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul
        (f := fun a => additiveChar a (-k₁) * Complex.exp (2 * π * Complex.I * (V : ℂ) * (a : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (a : ℂ) ^ 2))
        (g := fun a => additiveChar a (-k₂) * Complex.exp (2 * π * Complex.I * (V : ℂ) * (a : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (a : ℂ) ^ 2)),
      gaussian1D_fourier_integral hVpos k₁, gaussian1D_fourier_integral hVpos k₂]
    unfold gaussian2D; push_cast; rfl
  have hpt_err (p : ℝ × ℝ) :
      ‖win p - g2DHat V p.1 p.2‖ ≤ ((1 + W) / s) * env2D (s * p.1) (s * p.2) := by
    let a₁ := p.1; let a₂ := p.2; let t₁ := 2 * π * a₁; let t₂ := 2 * π * a₂
    let u₁ := s * a₁; let u₂ := s * a₂
    have hexp_eq : exp (-V * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) = exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp [t₁, t₂, u₁, u₂]; rw [← hs2]; field_simp [pi_ne_zero]; ring
    have hg_norm : ‖g2DHat V a₁ a₂‖ = exp (-2 * π ^ 2 * V * (a₁ ^ 2 + a₂ ^ 2)) := by
      unfold g2DHat; rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]; congr 1
      have hre (a : ℝ) : (2 * (π : ℂ) * Complex.I * (V : ℂ) * (a : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (a : ℂ) ^ 2).re =
          -2 * π ^ 2 * V * a ^ 2 := by simp [Complex.mul_re, Complex.mul_im, sq]
      rw [hre a₁, hre a₂]; ring
    have hg_le : ‖g2DHat V a₁ a₂‖ ≤ exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2) := by
      rw [hg_norm, ← hexp_eq, exp_le_exp]
      dsimp [t₁, t₂]
      have h1 : -V * ((2 * π * a₁) ^ 2 + (2 * π * a₂) ^ 2) / (2 * π ^ 2) = -(2 * V * (a₁ ^ 2 + a₂ ^ 2)) := by
        field_simp [pi_ne_zero]
      rw [h1]
      have hpi2 : 1 ≤ π ^ 2 := by nlinarith [pi_gt_three]
      nlinarith [mul_nonneg hVpos.le (add_nonneg (sq_nonneg a₁) (sq_nonneg a₂))]
    have hcase_outer (hbig : 1 ≤ |t₁| + |t₂|) :
        2 * (exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2)) ≤ ((1 + W) / s) * env2D u₁ u₂ := by
      have hu_ge : 1 ≤ 2 * π * (|u₁| + |u₂|) / s := by
        have h1 : |t₁| + |t₂| = 2 * π * (|u₁| + |u₂|) / s := by
          simp only [t₁, t₂, u₁, u₂, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hspos]
          field_simp [hspos.ne']
        linarith
      have h2pi : 2 * (2 * π) ≤ 120 := by linarith [pi_lt_four]
      have h1W : 1 ≤ 1 + W := by linarith
      dsimp only [env2D]
      have hnn : 0 ≤ exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2) := by positivity
      have hmid : 2 ≤ ((1 + W) / s) * (120 * (|u₁| + |u₂|) + 1600 * (u₁ ^ 2 + u₂ ^ 2) + 1600 * (|u₁| ^ 3 + |u₂| ^ 3)) := by
        have hA : 2 ≤ 2 * (2 * π * (|u₁| + |u₂|) / s) := by linarith
        have hB : 2 * (2 * π * (|u₁| + |u₂|) / s) ≤ ((1 + W) / s) * (120 * (|u₁| + |u₂|)) := by
          have : 2 * (2 * π * (|u₁| + |u₂|) / s) = (1 / s) * ((4 * π) * (|u₁| + |u₂|)) := by ring
          rw [this]
          exact mul_le_mul (div_le_div_of_nonneg_right h1W hspos.le) (by nlinarith [abs_nonneg u₁, abs_nonneg u₂, pi_lt_four])
            (by positivity) (by positivity)
        have hC : 0 ≤ ((1 + W) / s) * (1600 * (u₁ ^ 2 + u₂ ^ 2) + 1600 * (|u₁| ^ 3 + |u₂| ^ 3)) := by positivity
        linarith
      calc 2 * (exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2))
          ≤ (((1 + W) / s) * (120 * (|u₁| + |u₂|) + 1600 * (u₁ ^ 2 + u₂ ^ 2) + 1600 * (|u₁| ^ 3 + |u₂| ^ 3))) *
              (exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2)) := mul_le_mul_of_nonneg_right hmid hnn
        _ = _ := by ring
    by_cases hpQ : p ∈ Q
    · rw [show win p = charFun2D (primeModel2D m₁ m₂ S) a₁ a₂ from Set.indicator_of_mem hpQ _,
        charFun2D_primeModel2D m₁ m₂ S hSp a₁ a₂]
      have ht₁π : |t₁| ≤ π := by
        have := hpQ.1; rw [abs_le]; dsimp [t₁, a₁]; constructor <;> nlinarith [pi_pos, this.1, this.2]
      have ht₂π : |t₂| ≤ π := by
        have := hpQ.2; rw [abs_le]; dsimp [t₂, a₂]; constructor <;> nlinarith [pi_pos, this.1, this.2]
      by_cases hsmall : |t₁| ≤ 1 ∧ |t₂| ≤ 1
      · exact small_freq_product_err m₁ m₂ S hS5 V W s rfl rfl rfl hV1 a₁ a₂ hsmall.1 hsmall.2
      · have hbig : 1 ≤ |t₁| + |t₂| := by
          rw [not_and_or, not_le, not_le] at hsmall
          rcases hsmall with h1 | h2 <;> linarith [abs_nonneg t₁, abs_nonneg t₂]
        have hprod_dec : ‖∏ q : S, factor2D m₁ m₂ ((q : ℕ) : ℝ)⁻¹ t₁ t₂‖ ≤ exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2) := by
          rw [norm_prod]
          calc ∏ q : S, ‖factor2D m₁ m₂ ((q : ℕ) : ℝ)⁻¹ t₁ t₂‖
              ≤ ∏ q : S, exp (-((q : ℕ) : ℝ)⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun q _ =>
                  norm_factor2D_le m₁ m₂ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ (q : ℕ) by have := hS5 q q.2; omega))) ht₁π ht₂π
            _ = exp (-V * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) := by
                rw [← Real.exp_sum, Finset.sum_coe_sort S (fun q : ℕ => -((q : ℝ))⁻¹ * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)),
                  ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_neg_distrib]
            _ = exp (-2 * u₁ ^ 2) * exp (-2 * u₂ ^ 2) := hexp_eq
        exact ((norm_sub_le _ _).trans (by linarith only [hprod_dec, hg_le])).trans (hcase_outer hbig)
    · rw [show win p = 0 from Set.indicator_of_notMem hpQ _, zero_sub, norm_neg]
      have hbig : 1 ≤ |t₁| + |t₂| := by
        simp only [Q, Set.mem_prod, Set.mem_Ioc, not_and_or, not_lt, not_le] at hpQ
        have h1 : 1 ≤ |t₁| ∨ 1 ≤ |t₂| := by
          rcases hpQ with (h | h) | (h | h)
          · exact Or.inl (le_abs.mpr (Or.inr (by dsimp [t₁, a₁]; nlinarith [pi_gt_three])))
          · exact Or.inl (le_abs.mpr (Or.inl (by dsimp [t₁, a₁]; nlinarith [pi_gt_three])))
          · exact Or.inr (le_abs.mpr (Or.inr (by dsimp [t₂, a₂]; nlinarith [pi_gt_three])))
          · exact Or.inr (le_abs.mpr (Or.inl (by dsimp [t₂, a₂]; nlinarith [pi_gt_three])))
        rcases h1 with h | h <;> linarith [abs_nonneg t₁, abs_nonneg t₂]
      exact (hg_le.trans (by linarith [mul_pos (exp_pos (-2 * u₁ ^ 2)) (exp_pos (-2 * u₂ ^ 2))])).trans (hcase_outer hbig)
  have hwin_int : Integrable (fun p : ℝ × ℝ => additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * win p) := by
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num⟩
    have hcont : Continuous (fun p : ℝ × ℝ => charFun2D (primeModel2D m₁ m₂ S) p.1 p.2) := by
      have hfac (q : S) : Continuous (fun p : ℝ × ℝ => factor2D m₁ m₂ ((q : ℕ) : ℝ)⁻¹ (2 * π * p.1) (2 * π * p.2)) :=
        continuous_factor2D m₁ m₂ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hSp q q.2).two_le))
      have hprod_cont (T : Finset S) : Continuous (fun p : ℝ × ℝ => ∏ q ∈ T, factor2D m₁ m₂ ((q : ℕ) : ℝ)⁻¹ (2 * π * p.1) (2 * π * p.2)) := by
        induction T using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert q T hq ih =>
            convert (hfac q).mul ih using 1
            ext p; exact Finset.prod_insert hq
      have : (fun p : ℝ × ℝ => charFun2D (primeModel2D m₁ m₂ S) p.1 p.2) =
          fun p => ∏ q : S, factor2D m₁ m₂ ((q : ℕ) : ℝ)⁻¹ (2 * π * p.1) (2 * π * p.2) := by
        ext p; exact charFun2D_primeModel2D m₁ m₂ S hSp p.1 p.2
      rw [this]; exact hprod_cont Finset.univ
    have hwin' : Integrable win := by
      unfold win; rw [integrable_indicator_iff hQ]
      exact Integrable.of_bound hcont.aestronglyMeasurable 1 (.of_forall fun p => by
        unfold charFun2D
        calc ‖∫ x : ℤ × ℤ, additiveChar p.1 x.1 * additiveChar p.2 x.2 ∂primeModel2D m₁ m₂ S‖
            ≤ ∫ x : ℤ × ℤ, ‖additiveChar p.1 x.1 * additiveChar p.2 x.2‖ ∂primeModel2D m₁ m₂ S :=
              norm_integral_le_integral_norm _
          _ = ∫ _ : ℤ × ℤ, (1 : ℝ) ∂primeModel2D m₁ m₂ S := by
              congr 1; ext x; rw [norm_mul, norm_additiveChar, norm_additiveChar, mul_one]
          _ = 1 := by simp)
    exact hwin'.bdd_mul (by unfold additiveChar; fun_prop) (.of_forall fun p => by
      rw [norm_mul, norm_additiveChar, norm_additiveChar, mul_one])
  have hg_int : Integrable (fun p : ℝ × ℝ => additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * g2DHat V p.1 p.2) := by
    have h1 : Integrable (fun a : ℝ => Complex.exp (2 * π * Complex.I * (V : ℂ) * (a : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (a : ℂ) ^ 2)) := by
      refine (integrable_exp_neg_mul_sq (b := 2 * π ^ 2 * V) (by positivity)).mono' (by fun_prop) (.of_forall fun a => ?_)
      rw [Complex.norm_exp]; have hre : (2 * (π : ℂ) * Complex.I * (V : ℂ) * (a : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (a : ℂ) ^ 2).re = -2 * π ^ 2 * V * a ^ 2 := by simp [Complex.mul_re, Complex.mul_im, sq]
      rw [hre]; exact le_of_eq (by congr 1; ring)
    exact (h1.mul_prod h1).bdd_mul (by unfold additiveChar; fun_prop) (.of_forall fun p => by
      rw [norm_mul, norm_additiveChar, norm_additiveChar, mul_one])
  have hsub_eq : (((primeModel2D m₁ m₂ S).real {(k₁, k₂)} - gaussian2D V k₁ k₂ : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * (win p - g2DHat V p.1 p.2) := by
    push_cast; rw [hinv, hgauss, ← integral_sub hwin_int hg_int]
    apply integral_congr_ae; filter_upwards with p; ring
  have hsc_int : Integrable (fun p : ℝ × ℝ => env2D (s * p.1) (s * p.2)) := by
    have heq : (fun p : ℝ × ℝ => env2D (s * p.1) (s * p.2)) = fun p => env2D (s • p).1 (s • p).2 := rfl
    rw [heq]; exact env2D_integrable.comp_smul hspos.ne'
  have hsc_val : (∫ p : ℝ × ℝ, env2D (s * p.1) (s * p.2)) = (s ^ 2)⁻¹ * K := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by simpa [Measure.volume_eq_prod] using hsc_int)]
    have hinner (a₁ : ℝ) : (∫ a₂ : ℝ, env2D (s * a₁) (s * a₂)) = s⁻¹ * ∫ u₂ : ℝ, env2D (s * a₁) u₂ := by
      rw [Measure.integral_comp_mul_left (g := fun u => env2D (s * a₁) u), abs_of_pos (inv_pos.mpr hspos), smul_eq_mul]
    simp_rw [hinner]; rw [integral_const_mul, Measure.integral_comp_mul_left (g := fun u₁ => ∫ u₂ : ℝ, env2D u₁ u₂),
      abs_of_pos (inv_pos.mpr hspos), smul_eq_mul, ← mul_assoc, ← mul_inv, ← sq]
    congr 1; dsimp only [K]; rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by simpa [Measure.volume_eq_prod] using env2D_integrable)]
  have habs : |(primeModel2D m₁ m₂ S).real {(k₁, k₂)} - gaussian2D V k₁ k₂| ≤
      ∫ p : ℝ × ℝ, ((1 + W) / s) * env2D (s * p.1) (s * p.2) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsub_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hsc_int.const_mul _) (.of_forall fun p => ?_)
    dsimp only; rw [norm_mul, norm_mul, norm_additiveChar, norm_additiveChar, one_mul, one_mul]
    exact hpt_err p
  refine habs.trans ?_
  rw [integral_const_mul, hsc_val, ← hs3]; dsimp only [W]
  exact le_of_eq (by field_simp [hspos.ne'])

end
end AllScalesEPSElliott
