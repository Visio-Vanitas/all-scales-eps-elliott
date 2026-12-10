import AllScalesEPSElliott.Applications.Joint2DModelBounds
import AllScalesEPSElliott.LowFrequency.DyadicSmoothing
import AllScalesEPSElliott.LowFrequency.SmoothedModel
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Gaussian Lipschitz/parameter-variation bounds, small-prime `{2, 3}` peel-off for `primeModel2D`,
2D product Schwartz smoothing error `O(δ + R / U^{3/2})`, and 2D Fourier point-mass unsmoothing
for the All-Scales 2D Joint Erdős–Kac Local Limit Theorem.
-/

namespace AllScalesEPSElliott

open MeasureTheory Real Finset
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-! ### 1D and 2D Gaussian Lipschitz & parameter-variation bounds -/

theorem gaussian1D_le_inv_sqrt {U : ℝ} (hU : 0 < U) (k : ℤ) :
    gaussian1D U k ≤ 1 / sqrt (2 * π * U) := by
  unfold gaussian1D
  exact div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    (sqrt_nonneg _)

theorem gaussian1D_shift_lipschitz {U : ℝ} (hU : 0 < U) (k : ℤ) (a : ℤ) :
    |gaussian1D U (k - a) - gaussian1D U k| ≤ |(a : ℝ)| / U := by
  let f (x : ℝ) : ℝ := exp (-(x - U) ^ 2 / (2 * U)) / sqrt (2 * π * U)
  have hf (x : ℝ) : HasDerivAt f (-(x - U) / U * exp (-(x - U) ^ 2 / (2 * U)) / sqrt (2 * π * U)) x := by
    have h1 : HasDerivAt (fun y : ℝ => -(y - U) ^ 2 / (2 * U)) (-(x - U) / U) x := by
      have hsq : HasDerivAt (fun y : ℝ => (y - U) ^ 2) (2 * (x - U)) x := by
        have hd := (hasDerivAt_id x).sub_const U
        convert hd.mul hd using 1
        · ext y; exact sq _
        · dsimp only [id]; ring
      convert (hsq.neg.div_const (2 * U)) using 1; field_simp [hU.ne']
    convert (h1.exp.div_const (sqrt (2 * π * U))) using 1; ring
  have hderiv_le (x : ℝ) : |-(x - U) / U * exp (-(x - U) ^ 2 / (2 * U)) / sqrt (2 * π * U)| ≤ 1 / U := by
    have hE : |(x - U) / sqrt U| * exp (-((x - U) / sqrt U) ^ 2 / 2) ≤ 1 := by
      set u := |(x - U) / sqrt U|
      have h1 : u ≤ exp (u ^ 2 / 2) := by nlinarith [add_one_le_exp (u ^ 2 / 2), sq_nonneg (u - 1)]
      rw [show ((x - U) / sqrt U) ^ 2 = u ^ 2 by rw [sq_abs], neg_div, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      exact h1
    have hsq_id : -(x - U) ^ 2 / (2 * U) = -((x - U) / sqrt U) ^ 2 / 2 := by
      rw [div_pow, sq_sqrt hU.le]; ring
    have hpi : 1 ≤ sqrt (2 * π) := Real.one_le_sqrt.mpr (by linarith [pi_gt_three])
    rw [abs_div, abs_mul, abs_div, abs_neg, abs_of_pos hU, abs_of_pos (exp_pos _), abs_of_pos (sqrt_pos.mpr (by positivity)),
      sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) U, hsq_id]
    have hlhs : |x - U| / U * exp (-((x - U) / sqrt U) ^ 2 / 2) / (sqrt (2 * π) * sqrt U) =
        (|(x - U) / sqrt U| * exp (-((x - U) / sqrt U) ^ 2 / 2)) / (sqrt (2 * π) * U) := by
      rw [abs_div, abs_of_pos (sqrt_pos.mpr hU)]
      field_simp [hU.ne', (sqrt_pos.mpr hU).ne', (sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne']
    rw [hlhs]
    calc (|(x - U) / sqrt U| * exp (-((x - U) / sqrt U) ^ 2 / 2)) / (sqrt (2 * π) * U)
        ≤ 1 / (sqrt (2 * π) * U) := div_le_div_of_nonneg_right hE (by positivity)
      _ ≤ 1 / (1 * U) := div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_right hpi hU.le)
      _ = 1 / U := by rw [one_mul]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (f := f)
    (f' := fun x => -(x - U) / U * exp (-(x - U) ^ 2 / (2 * U)) / sqrt (2 * π * U)) (C := 1 / U)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => (Real.norm_eq_abs _).trans_le (hderiv_le x))
    convex_univ (Set.mem_univ (k : ℝ)) (Set.mem_univ ((k - a : ℤ) : ℝ))
  simp only [Real.norm_eq_abs, Int.cast_sub, sub_sub_cancel_left, abs_neg] at hmvt
  simpa only [f, gaussian1D, Int.cast_sub, one_div_mul_eq_div] using hmvt

theorem gaussian2D_shift_lipschitz {U : ℝ} (hU : 0 < U) (k₁ k₂ a₁ a₂ : ℤ) :
    |gaussian2D U (k₁ - a₁) (k₂ - a₂) - gaussian2D U k₁ k₂| ≤
      (|(a₁ : ℝ)| + |(a₂ : ℝ)|) / U ^ (3 / 2 : ℝ) := by
  have hg1 : gaussian1D U (k₂ - a₂) ≤ 1 / sqrt U :=
    (gaussian1D_le_inv_sqrt hU _).trans (div_le_div_of_nonneg_left zero_le_one (sqrt_pos.mpr hU) (sqrt_le_sqrt (by nlinarith [pi_gt_three])))
  have hg2 : gaussian1D U k₁ ≤ 1 / sqrt U :=
    (gaussian1D_le_inv_sqrt hU _).trans (div_le_div_of_nonneg_left zero_le_one (sqrt_pos.mpr hU) (sqrt_le_sqrt (by nlinarith [pi_gt_three])))
  rw [show gaussian2D U (k₁ - a₁) (k₂ - a₂) - gaussian2D U k₁ k₂ =
      (gaussian1D U (k₁ - a₁) - gaussian1D U k₁) * gaussian1D U (k₂ - a₂) +
      gaussian1D U k₁ * (gaussian1D U (k₂ - a₂) - gaussian1D U k₂) by unfold gaussian2D; ring]
  have h1 : |(gaussian1D U (k₁ - a₁) - gaussian1D U k₁) * gaussian1D U (k₂ - a₂)| ≤ |(a₁ : ℝ)| / (U * sqrt U) := by
    rw [abs_mul, abs_of_nonneg (gaussian1D_nonneg _ _)]
    exact (mul_le_mul (gaussian1D_shift_lipschitz hU k₁ a₁) hg1 (gaussian1D_nonneg _ _) (by positivity)).trans_eq (by ring)
  have h2 : |gaussian1D U k₁ * (gaussian1D U (k₂ - a₂) - gaussian1D U k₂)| ≤ |(a₂ : ℝ)| / (U * sqrt U) := by
    rw [abs_mul, abs_of_nonneg (gaussian1D_nonneg _ _)]
    exact (mul_le_mul hg2 (gaussian1D_shift_lipschitz hU k₂ a₂) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [← show U * sqrt U = U ^ (3 / 2 : ℝ) by rw [sqrt_eq_rpow, ← rpow_one_add' hU.le (by norm_num)]; norm_num, add_div]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem gaussian1D_var_V {V U : ℝ} (hU : 1 ≤ U) (hV : U / 2 ≤ V) (k : ℤ) :
    |gaussian1D V k - gaussian1D U k| ≤ 4 * |V - U| / U := by
  have hUpos : 0 < U := by linarith
  have hVpos : 0 < V := by linarith
  let f (t : ℝ) : ℝ := exp (-((k : ℝ) - t) ^ 2 / (2 * t)) / sqrt (2 * π * t)
  let f' (t : ℝ) : ℝ :=
    ((((k : ℝ) - t) / t + ((k : ℝ) - t) ^ 2 / (2 * t ^ 2)) - 1 / (2 * t)) * f t
  have hderiv (t : ℝ) (ht : t ∈ Set.Ici (U / 2)) : HasDerivAt f (f' t) t := by
    have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht
    have hnum : HasDerivAt (fun x : ℝ => -((k : ℝ) - x) ^ 2 / (2 * x))
        (((k : ℝ) - t) / t + ((k : ℝ) - t) ^ 2 / (2 * t ^ 2)) t := by
      have h1 : HasDerivAt (fun x : ℝ => -((k : ℝ) - x) ^ 2) (2 * ((k : ℝ) - t)) t := by
        have hs : HasDerivAt (fun x : ℝ => ((k : ℝ) - x) ^ 2) (2 * ((k : ℝ) - t) * (-1)) t := by
          have hd := (hasDerivAt_const t (k : ℝ)).sub (hasDerivAt_id t)
          convert hd.mul hd using 1
          · ext x; exact sq _
          · dsimp only [Pi.sub_apply, id]; ring
        convert hs.neg using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      convert h1.div h2 (by positivity : 2 * t ≠ 0) using 1; field_simp [ht0.ne']; ring
    have hden : HasDerivAt (fun x : ℝ => sqrt (2 * π * x)) (π / sqrt (2 * π * t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by simpa using (hasDerivAt_id t).const_mul (2 * π)
      convert h1.sqrt (by positivity : 2 * π * t ≠ 0) using 1; field_simp [(sqrt_pos.mpr (by positivity : 0 < 2 * π * t)).ne']
    convert hnum.exp.div hden (sqrt_pos.mpr (by positivity : 0 < 2 * π * t)).ne' using 1
    dsimp only [f, f']
    field_simp [ht0.ne', (sqrt_pos.mpr (by positivity : 0 < 2 * π * t)).ne']
    simp only [show t * 2 * π = 2 * π * t by ring, sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π * t)]; ring
  have hbound (t : ℝ) (ht : t ∈ Set.Ici (U / 2)) : |f' t| ≤ 4 / U := by
    have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht
    set u := |((k : ℝ) - t) / sqrt t|
    have hE1 : u * exp (-u ^ 2 / 2) ≤ 1 := by
      have h1 : u ≤ exp (u ^ 2 / 2) := by linarith [add_one_le_exp (u ^ 2 / 2), sq_nonneg (u - 1)]
      rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; exact h1
    have hE2 : (u ^ 2 / 2) * exp (-u ^ 2 / 2) ≤ 1 := by
      rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; linarith [add_one_le_exp (u ^ 2 / 2)]
    have hE0 : exp (-u ^ 2 / 2) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (by norm_num))
    have hsq_id : -((k : ℝ) - t) ^ 2 / (2 * t) = -u ^ 2 / 2 := by
      dsimp [u]; rw [sq_abs, div_pow, sq_sqrt ht0.le]; ring
    have hpi : 2 ≤ sqrt (2 * π) :=
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)] : (2 : ℝ) = sqrt 4).trans_le
        (sqrt_le_sqrt (by linarith [pi_gt_three]))
    have ht_ge : U / 2 ≤ t := ht
    have h1 : |(((k : ℝ) - t) / t) * f t| ≤ 1 / (2 * t) := by
      dsimp only [f]; rw [hsq_id, abs_mul, abs_div, abs_div, abs_of_pos ht0, abs_of_pos (exp_pos _),
        abs_of_pos (sqrt_pos.mpr (by positivity)), sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) t]
      have hlhs : |(k : ℝ) - t| / t * (exp (-u ^ 2 / 2) / (sqrt (2 * π) * sqrt t)) =
          (u * exp (-u ^ 2 / 2)) / (sqrt (2 * π) * t) := by
        dsimp [u]; rw [abs_div, abs_of_pos (sqrt_pos.mpr ht0)]
        field_simp [ht0.ne', (sqrt_pos.mpr ht0).ne', (sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne']
      rw [hlhs]
      calc (u * exp (-u ^ 2 / 2)) / (sqrt (2 * π) * t) ≤ 1 / (sqrt (2 * π) * t) := div_le_div_of_nonneg_right hE1 (by positivity)
        _ ≤ 1 / (2 * t) := div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_right hpi ht0.le)
    have h2 : |(((k : ℝ) - t) ^ 2 / (2 * t ^ 2)) * f t| ≤ 1 / t := by
      dsimp only [f]; rw [hsq_id, abs_mul, abs_div, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity : 0 < 2 * t ^ 2),
        abs_of_pos (exp_pos _), abs_of_pos (sqrt_pos.mpr (by positivity))]
      have hu2 : ((k : ℝ) - t) ^ 2 / (2 * t ^ 2) = (u ^ 2 / 2) / t := by
        dsimp [u]; rw [sq_abs, div_pow, sq_sqrt ht0.le]; field_simp [ht0.ne']
      rw [hu2]
      have hge1 : 1 ≤ sqrt (2 * π * t) := Real.one_le_sqrt.mpr (by nlinarith [pi_gt_three, ht_ge, hU])
      have hd : t ≤ t * sqrt (2 * π * t) := le_mul_of_one_le_right ht0.le hge1
      calc (u ^ 2 / 2) / t * (exp (-u ^ 2 / 2) / sqrt (2 * π * t))
          = ((u ^ 2 / 2) * exp (-u ^ 2 / 2)) / (t * sqrt (2 * π * t)) := by ring
        _ ≤ 1 / (t * sqrt (2 * π * t)) := div_le_div_of_nonneg_right hE2 (by positivity)
        _ ≤ 1 / t := div_le_div_of_nonneg_left zero_le_one ht0 hd
    have h3 : |(1 / (2 * t)) * f t| ≤ 1 / (2 * t) := by
      dsimp only [f]; rw [hsq_id, abs_mul, abs_div, abs_div, abs_one, abs_of_pos (by positivity : 0 < 2 * t),
        abs_of_pos (exp_pos _), abs_of_pos (sqrt_pos.mpr (by positivity))]
      have hge1 : 1 ≤ sqrt (2 * π * t) := Real.one_le_sqrt.mpr (by nlinarith [pi_gt_three, ht_ge, hU])
      calc 1 / (2 * t) * (exp (-u ^ 2 / 2) / sqrt (2 * π * t)) ≤ 1 / (2 * t) * (1 / 1) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one hE0 zero_lt_one hge1) (by positivity)
        _ = 1 / (2 * t) := by ring
    dsimp only [f']
    have hsp : (((k : ℝ) - t) / t + ((k : ℝ) - t) ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * f t =
        (((k : ℝ) - t) / t) * f t + (((k : ℝ) - t) ^ 2 / (2 * t ^ 2)) * f t - (1 / (2 * t)) * f t := by ring
    rw [hsp]
    have htri := (abs_sub ((((k : ℝ) - t) / t) * f t + (((k : ℝ) - t) ^ 2 / (2 * t ^ 2)) * f t) ((1 / (2 * t)) * f t)).trans
      (add_le_add (abs_add_le ((((k : ℝ) - t) / t) * f t) ((((k : ℝ) - t) ^ 2 / (2 * t ^ 2)) * f t)) le_rfl)
    have h2t : 2 / t ≤ 4 / U := by rw [div_le_div_iff₀ ht0 hUpos]; linarith
    have hsum_t : 1 / (2 * t) + 1 / t + 1 / (2 * t) = 2 / t := by field_simp [ht0.ne']; ring
    linarith only [htri, h1, h2, h3, h2t, hsum_t]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Ici (U / 2)) (f := f) (f' := f') (C := 4 / U)
    (fun t ht => (hderiv t ht).hasDerivWithinAt) (fun t ht => (Real.norm_eq_abs _).trans_le (hbound t ht))
    (convex_Ici _) (show U ∈ Set.Ici (U / 2) by simp; linarith) hV
  simpa only [Real.norm_eq_abs, f, gaussian1D, div_mul_eq_mul_div] using hmvt

theorem gaussian2D_var_V {V U : ℝ} (hU : 1 ≤ U) (hV : U / 2 ≤ V) (k₁ k₂ : ℤ) :
    |gaussian2D V k₁ k₂ - gaussian2D U k₁ k₂| ≤ 12 * |V - U| / U ^ (3 / 2 : ℝ) := by
  have hUpos : 0 < U := by linarith
  have hVpos : 0 < V := by linarith
  have hgV : gaussian1D V k₂ ≤ 1 / sqrt U :=
    (gaussian1D_le_inv_sqrt hVpos _).trans (div_le_div_of_nonneg_left zero_le_one (sqrt_pos.mpr hUpos) (sqrt_le_sqrt (by nlinarith [pi_gt_three])))
  have hgU : gaussian1D U k₁ ≤ 1 / sqrt U :=
    (gaussian1D_le_inv_sqrt hUpos _).trans (div_le_div_of_nonneg_left zero_le_one (sqrt_pos.mpr hUpos) (sqrt_le_sqrt (by nlinarith [pi_gt_three])))
  rw [show gaussian2D V k₁ k₂ - gaussian2D U k₁ k₂ =
      (gaussian1D V k₁ - gaussian1D U k₁) * gaussian1D V k₂ +
      gaussian1D U k₁ * (gaussian1D V k₂ - gaussian1D U k₂) by unfold gaussian2D; ring]
  have h1 : |(gaussian1D V k₁ - gaussian1D U k₁) * gaussian1D V k₂| ≤ 4 * |V - U| / (U * sqrt U) := by
    rw [abs_mul, abs_of_nonneg (gaussian1D_nonneg _ _)]
    exact (mul_le_mul (gaussian1D_var_V hU hV k₁) hgV (gaussian1D_nonneg _ _) (by positivity)).trans_eq (by ring)
  have h2 : |gaussian1D U k₁ * (gaussian1D V k₂ - gaussian1D U k₂)| ≤ 4 * |V - U| / (U * sqrt U) := by
    rw [abs_mul, abs_of_nonneg (gaussian1D_nonneg _ _)]
    exact (mul_le_mul hgU (gaussian1D_var_V hU hV k₂) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hU32 : U * sqrt U = U ^ (3 / 2 : ℝ) := by rw [sqrt_eq_rpow, ← rpow_one_add' hUpos.le (by norm_num)]; norm_num
  have h8 : 8 * |V - U| / U ^ (3 / 2 : ℝ) ≤ 12 * |V - U| / U ^ (3 / 2 : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [abs_nonneg (V - U)]) (by positivity)
  rw [hU32] at h1 h2
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (by linarith only [h8,
    show 4 * |V - U| / U ^ (3 / 2 : ℝ) + 4 * |V - U| / U ^ (3 / 2 : ℝ) = 8 * |V - U| / U ^ (3 / 2 : ℝ) by ring])

/-! ### Small-prime `{2, 3}` peel-off for `primeModel2D` -/

private def totalLaw2 (S : Finset ℕ) := independentJumpLaw .total (fun p : S => (p : ℕ))

private theorem split_law2 (S B : Finset ℕ) (hd : Disjoint S B) (hp : ∀ p ∈ S ∪ B, p.Prime) :
    MeasurePreserving (MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℤ) hd)
      ((totalLaw2 S).prod (totalLaw2 B)) (totalLaw2 (S ∪ B)) := by
  let ν (i : ℕ) := if i.Prime then jumpLaw .total (i : ℝ)⁻¹ else Measure.dirac (0 : ℤ)
  have (i : ℕ) : IsProbabilityMeasure (ν i) := by
    by_cases hi : i.Prime
    · simp only [ν, hi, ite_true]
      exact jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hi.two_le))
    · simpa only [ν, hi, ite_false] using (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : ℤ)))
  simpa only [totalLaw2, independentJumpLaw, ν, hp _ (mem_union_left _ (Subtype.property _)),
    hp _ (mem_union_right _ (Subtype.property _)), hp _ (Subtype.property _), ite_true]
    using measurePreserving_piFinsetUnion hd ν

/-- Full-prime 2D model LLT peeling off `{2, 3}`: error `O(1 / V_{≥5}^{3/2})`. -/
theorem primeModel2D_allPrimes_llt :
    ∃ K : ℝ, 0 < K ∧ ∀ (m₁ m₂ : PrimeCountMode) (S : Finset ℕ),
      (∀ p ∈ S, p.Prime) →
      let S5 := S.filter (5 ≤ ·)
      let V := ∑ p ∈ S5, ((p : ℝ))⁻¹
      1 ≤ V → ∀ k₁ k₂ : ℤ,
        |(primeModel2D m₁ m₂ S).real {(k₁, k₂)} - gaussian2D V k₁ k₂| ≤ K / V ^ (3 / 2 : ℝ) := by
  obtain ⟨K₀, hK₀, hge5⟩ := primeModel2D_uniform_llt_ge5
  have hps : 0 ≤ primeSquareConstant := tsum_nonneg fun _ => by positivity
  refine ⟨K₀ * (1 + primeSquareConstant) + 16 + 1, by positivity, ?_⟩
  intro m₁ m₂ S hSp S5 V hV1 k₁ k₂
  have hVpos : 0 < V := by linarith
  let Ssm := S.filter (fun p => ¬ 5 ≤ p)
  have hd : Disjoint Ssm S5 := Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hun : Ssm ∪ S5 = S := by ext p; simp only [Ssm, S5, mem_union, mem_filter]; tauto
  have hW_le : ∑ p ∈ S5, ((p : ℝ)⁻¹) ^ 2 ≤ primeSquareConstant := by
    have H : Summable (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) := by
      simpa only [inv_pow] using (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    exact H.sum_le_tsum S5 (fun _ _ => by positivity)
  have h5_err (a₁ a₂ : ℤ) : |(primeModel2D m₁ m₂ S5).real {(a₁, a₂)} - gaussian2D V a₁ a₂| ≤
      K₀ * (1 + primeSquareConstant) / V ^ (3 / 2 : ℝ) := by
    have h := hge5 m₁ m₂ S5 (fun p hp => hSp p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2) hV1 a₁ a₂
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK₀) (by positivity))
  -- Convolution identity: `(primeModel2D S).real {(k₁, k₂)} = ∫ a, (primeModel2D S5).real {(k₁ - a.1, k₂ - a.2)} ∂(primeModel2D Ssm)`
  have : ∀ p : S, IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) := fun p =>
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hSp p p.2).two_le))
  have : ∀ p : Ssm, IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) := fun p =>
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hSp p (mem_filter.mp p.2).1).two_le))
  have : ∀ p : S5, IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) := fun p =>
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hSp p (mem_filter.mp p.2).1).two_le))
  have : IsProbabilityMeasure (totalLaw2 Ssm) := by unfold totalLaw2 independentJumpLaw; infer_instance
  have : IsProbabilityMeasure (totalLaw2 S5) := by unfold totalLaw2 independentJumpLaw; infer_instance
  have : IsProbabilityMeasure (totalLaw2 S) := by unfold totalLaw2 independentJumpLaw; infer_instance
  let φ (T : Finset ℕ) (x : T → ℤ) : ℤ × ℤ :=
    (∑ p : T, (pairCoord m₁ (-x p).toNat : ℤ), ∑ p : T, (pairCoord m₂ (x p).toNat : ℤ))
  have hconv : (primeModel2D m₁ m₂ S).real {(k₁, k₂)} =
      ∫ x : Ssm → ℤ, (primeModel2D m₁ m₂ S5).real {(k₁ - (φ Ssm x).1, k₂ - (φ Ssm x).2)} ∂totalLaw2 Ssm := by
    let e := MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℤ) hd
    have hmp : MeasurePreserving e ((totalLaw2 Ssm).prod (totalLaw2 S5)) (totalLaw2 (Ssm ∪ S5)) :=
      split_law2 Ssm S5 hd (fun p hp => hSp p (hun ▸ hp))
    have hcast : MeasurePreserving (fun (x : ↥(Ssm ∪ S5) → ℤ) (p : S) => x ⟨p.1, hun.symm ▸ p.2⟩)
        (totalLaw2 (Ssm ∪ S5)) (totalLaw2 S) := by
      refine ⟨measurable_of_countable _, ?_⟩
      have h : ∀ (T' : Finset ℕ) (heq : Ssm ∪ S5 = T'),
          (totalLaw2 (Ssm ∪ S5)).map (fun (x : ↥(Ssm ∪ S5) → ℤ) (p : T') => x ⟨p.1, heq.symm ▸ p.2⟩) = totalLaw2 T' := by
        intro T' heq; subst heq; simp
      exact h S hun
    have hcomp := hcast.comp hmp
    have hφ_add (xy : (Ssm → ℤ) × (S5 → ℤ)) :
        φ S ((fun (x : ↥(Ssm ∪ S5) → ℤ) (p : S) => x ⟨p.1, hun.symm ▸ p.2⟩) (e xy)) =
          ((φ Ssm xy.1).1 + (φ S5 xy.2).1, (φ Ssm xy.1).2 + (φ S5 xy.2).2) := by
      have hsum_split (g : ℤ → ℤ) :
          (∑ p : S, g (e xy ⟨p.1, hun.symm ▸ p.2⟩)) = (∑ p : Ssm, g (xy.1 p)) + (∑ p : S5, g (xy.2 p)) := by
        have h1 : (∑ p : S, g (e xy ⟨p.1, hun.symm ▸ p.2⟩)) = ∑ p : ↥(Ssm ∪ S5), g (e xy p) := by
          refine Finset.sum_bij (fun (p : S) _ => (⟨p.1, hun.symm ▸ p.2⟩ : ↥(Ssm ∪ S5))) (fun _ _ => mem_univ _)
            (fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : ↥(Ssm ∪ S5) → ℕ) h))
            (fun b _ => ⟨⟨b.1, hun ▸ b.2⟩, mem_univ _, Subtype.ext rfl⟩) (fun _ _ => rfl)
        rw [h1]
        have h2 : (∑ p : ↥(Ssm ∪ S5), g (e xy p)) =
            ∑ p ∈ Ssm ∪ S5, if h : p ∈ Ssm ∪ S5 then g (e xy ⟨p, h⟩) else 0 := by
          rw [← Finset.sum_attach (Ssm ∪ S5)]; apply sum_congr rfl; intro p _; rw [dite_eq_left p.2]
        rw [h2, Finset.sum_union hd]
        congr 1
        · rw [← Finset.sum_attach Ssm]; apply sum_congr rfl; intro p _
          rw [dite_eq_left (mem_union_left S5 p.2)]
          congr 1; exact Equiv.piFinsetUnion_left (fun _ : ℕ => ℤ) hd p.2 (mem_union_left S5 p.2)
        · rw [← Finset.sum_attach S5]; apply sum_congr rfl; intro p _
          rw [dite_eq_left (mem_union_right Ssm p.2)]
          congr 1; exact Equiv.piFinsetUnion_right (fun _ : ℕ => ℤ) hd p.2 (mem_union_right Ssm p.2)
      exact Prod.ext (hsum_split fun z => (pairCoord m₁ (-z).toNat : ℤ)) (hsum_split fun z => (pairCoord m₂ z.toNat : ℤ))
    have hpre : (primeModel2D m₁ m₂ S).real {(k₁, k₂)} =
        ∫ xy : (Ssm → ℤ) × (S5 → ℤ),
          (if (φ Ssm xy.1).1 + (φ S5 xy.2).1 = k₁ ∧ (φ Ssm xy.1).2 + (φ S5 xy.2).2 = k₂ then (1 : ℝ) else 0)
          ∂((totalLaw2 Ssm).prod (totalLaw2 S5)) := by
      unfold primeModel2D
      rw [← integral_indicator_one (measurableSet_singleton (k₁, k₂)),
        integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      change (∫ x, _ ∂totalLaw2 S) = _
      rw [← hcomp.map_eq, integral_map hcomp.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      apply integral_congr_ae; filter_upwards with xy
      change Set.indicator {(k₁, k₂)} (1 : ℤ × ℤ → ℝ) (φ S _) = _
      dsimp only [Function.comp_apply]; rw [hφ_add xy]; simp [Set.indicator, Prod.ext_iff]
    rw [hpre, MeasureTheory.integral_prod _ (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall fun xy => by split_ifs <;> simp))]
    apply integral_congr_ae; filter_upwards with x
    unfold primeModel2D
    rw [← integral_indicator_one (measurableSet_singleton _),
      integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    apply integral_congr_ae; filter_upwards with y
    simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply, Prod.ext_iff]
    by_cases h1 : (φ Ssm x).1 + (φ S5 y).1 = k₁ ∧ (φ Ssm x).2 + (φ S5 y).2 = k₂
    · have h2 : (φ S5 y).1 = k₁ - (φ Ssm x).1 ∧ (φ S5 y).2 = k₂ - (φ Ssm x).2 := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬((φ S5 y).1 = k₁ - (φ Ssm x).1 ∧ (φ S5 y).2 = k₂ - (φ Ssm x).2) := fun h => h1 ⟨by omega, by omega⟩
      rw [ite_eq_right h1, ite_eq_right h2]
  -- Also extract `Integrable` and `E[|φ₁| + |φ₂|] ≤ 16` in one joint `have` to avoid duplicating the coordinate bound
  have hphi_int_and_le : Integrable (fun x : Ssm → ℤ => |((φ Ssm x).1 : ℝ)| + |((φ Ssm x).2 : ℝ)|) (totalLaw2 Ssm) ∧
      (∫ x : Ssm → ℤ, (|((φ Ssm x).1 : ℝ)| + |((φ Ssm x).2 : ℝ)|) ∂totalLaw2 Ssm) ≤ 16 := by
    have hpt_le (x : Ssm → ℤ) : |((φ Ssm x).1 : ℝ)| + |((φ Ssm x).2 : ℝ)| ≤ ∑ p : Ssm, (|(x p : ℝ)| : ℝ) := by
      have h1 : |((φ Ssm x).1 : ℝ)| ≤ ∑ p : Ssm, ((pairCoord m₁ (-x p).toNat : ℕ) : ℝ) := by
        dsimp only [φ]; rw [Int.cast_sum, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
        exact le_of_eq (Finset.sum_congr rfl fun _ _ => by simp)
      have h2 : |((φ Ssm x).2 : ℝ)| ≤ ∑ p : Ssm, ((pairCoord m₂ (x p).toNat : ℕ) : ℝ) := by
        dsimp only [φ]; rw [Int.cast_sum, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
        exact le_of_eq (Finset.sum_congr rfl fun _ _ => by simp)
      have h3 (p : Ssm) : ((pairCoord m₁ (-x p).toNat : ℕ) : ℝ) + ((pairCoord m₂ (x p).toNat : ℕ) : ℝ) ≤ |(x p : ℝ)| := by
        have hpc (m : PrimeCountMode) (v : ℕ) : pairCoord m v ≤ v := by cases m <;> simp [pairCoord]; split_ifs <;> omega
        have hnat : pairCoord m₁ (-x p).toNat + pairCoord m₂ (x p).toNat ≤ (x p).natAbs := by
          have := hpc m₁ (-x p).toNat; have := hpc m₂ (x p).toNat; omega
        have hna : ((x p).natAbs : ℝ) = |(x p : ℝ)| := by
          rcases Int.natAbs_eq (x p) with h | h <;>
            · conv_rhs => rw [h]
              simp only [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        have : ((pairCoord m₁ (-x p).toNat + pairCoord m₂ (x p).toNat : ℕ) : ℝ) ≤ ((x p).natAbs : ℝ) := by exact_mod_cast hnat
        push_cast at this; linarith
      calc |((φ Ssm x).1 : ℝ)| + |((φ Ssm x).2 : ℝ)|
          ≤ (∑ p : Ssm, ((pairCoord m₁ (-x p).toNat : ℕ) : ℝ)) + (∑ p : Ssm, ((pairCoord m₂ (x p).toNat : ℕ) : ℝ)) := add_le_add h1 h2
        _ = ∑ p : Ssm, (((pairCoord m₁ (-x p).toNat : ℕ) : ℝ) + ((pairCoord m₂ (x p).toNat : ℕ) : ℝ)) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ p : Ssm, |(x p : ℝ)| := Finset.sum_le_sum fun p _ => h3 p
    have hint_coord (p : Ssm) : Integrable (fun x : Ssm → ℤ => |(x p : ℝ)|) (totalLaw2 Ssm) ∧
        (∫ x : Ssm → ℤ, |(x p : ℝ)| ∂totalLaw2 Ssm) ≤ 4 := by
      let r : ℝ := ((p : ℕ) : ℝ)⁻¹
      have hpr : (p : ℕ).Prime := hSp p (mem_filter.mp p.2).1
      have hmp : MeasurePreserving (fun x : Ssm → ℤ => x p) (totalLaw2 Ssm) (jumpLaw .total r) :=
        MeasureTheory.measurePreserving_eval _ p
      have hr0 : (0 : ℝ) ≤ r := by positivity
      have hr2 : r ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hpr.two_le)
      have hr1 : r < 1 := by linarith
      have hmn (j : ℤ) : 0 ≤ jumpMass .total r j := by rw [← jumpLaw_singleton .total hr0 hr2]; exact measureReal_nonneg
      have ht : HasSum (fun n : ℕ => jumpMass .total r (n : ℤ) * |(n : ℝ)|) (r / (1 - r)) := by
        have H := (hasSum_coe_mul_geometric_of_norm_lt_one (r := r)
          (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)).mul_left (1 - r)
        convert H using 1
        · ext n; cases n with
          | zero => simp
          | succ n =>
            have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
            have hmj : jumpMass .total r ((n + 1 : ℕ) : ℤ) = (1 - r) * r ^ (n + 1) := by
              dsimp only [r]
              rw [← jumpLaw_singleton .total hr0 hr2, prime_jump_cardinality_law .total (p : ℕ) hpr,
                ite_eq_right hne, Int.natAbs_natCast]
            rw [hmj, abs_of_nonneg (Nat.cast_nonneg _)]; ring
        · field_simp [(sub_pos.mpr hr1).ne']
      have hm : HasSum (fun n : ℕ => jumpMass .total r (-(n : ℤ)) * |((-(n : ℤ) : ℤ) : ℝ)|) (r / (1 - r)) := by
        simpa [jumpMass_neg] using ht
      have res := ht.of_nat_of_neg (f := fun j : ℤ => jumpMass .total r j * |(j : ℝ)|) hm
      have hfin : HasFiniteIntegral (fun j : ℤ => |(j : ℝ)|) (jumpLaw .total r) := by
        unfold HasFiniteIntegral jumpLaw; rw [lintegral_sum_measure]
        simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_abs]
        simp_rw [← ENNReal.ofReal_mul (hmn _)]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hmn j) (abs_nonneg _)) res.summable]
        exact ENNReal.ofReal_lt_top
      have hint_j : Integrable (fun j : ℤ => |(j : ℝ)|) (jumpLaw .total r) :=
        ⟨(measurable_of_countable _).aestronglyMeasurable, hfin⟩
      have hint_x : Integrable (fun x : Ssm → ℤ => |(x p : ℝ)|) (totalLaw2 Ssm) :=
        (integrable_map_measure (g := fun j : ℤ => |(j : ℝ)|)
          (measurable_of_countable _).aestronglyMeasurable hmp.measurable.aemeasurable).mp
          (hmp.map_eq.symm ▸ hint_j)
      refine ⟨hint_x, ?_⟩
      have heq_int : (∫ x : Ssm → ℤ, |(x p : ℝ)| ∂totalLaw2 Ssm) = ∫ j : ℤ, |(j : ℝ)| ∂jumpLaw .total r := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      rw [heq_int, jumpLaw, integral_sum_dirac (by simp)]
      simp only [ENNReal.toReal_ofReal (hmn _), smul_eq_mul]; rw [res.tsum_eq]
      have hle2 : r / (1 - r) ≤ 1 := (div_le_one (sub_pos.mpr hr1)).mpr (by linarith)
      linarith
    have hsum_ind (T : Finset Ssm) : Integrable (fun x : Ssm → ℤ => ∑ p ∈ T, |(x p : ℝ)|) (totalLaw2 Ssm) ∧
        (∫ x : Ssm → ℤ, (∑ p ∈ T, |(x p : ℝ)|) ∂totalLaw2 Ssm) = ∑ p ∈ T, ∫ x : Ssm → ℤ, |(x p : ℝ)| ∂totalLaw2 Ssm :=
      Finset.induction_on T ⟨by simp, by simp⟩ fun p T hp ih => by
        have hadd : Integrable (fun x : Ssm → ℤ => |(x p : ℝ)| + ∑ q ∈ T, |(x q : ℝ)|) (totalLaw2 Ssm) :=
          (hint_coord p).1.add ih.1
        refine ⟨by simp_rw [Finset.sum_insert hp]; exact hadd, ?_⟩
        simp_rw [Finset.sum_insert hp]; rw [integral_add (hint_coord p).1 ih.1, ih.2]
    have hint_sum := (hsum_ind Finset.univ).1
    have hint_phi : Integrable (fun x : Ssm → ℤ => |((φ Ssm x).1 : ℝ)| + |((φ Ssm x).2 : ℝ)|) (totalLaw2 Ssm) :=
      hint_sum.mono' (measurable_of_countable _).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt_le x)
    have hcard : Ssm.card ≤ 2 := by
      have hsub : Ssm ⊆ ({2, 3} : Finset ℕ) := fun p hp => by
        have hpr := hSp p (mem_filter.mp hp).1; have hlt : p < 5 := Nat.lt_of_not_ge (mem_filter.mp hp).2
        have hge := hpr.two_le; have hne4 : p ≠ 4 := fun h4 => by subst h4; exact (by decide : ¬ Nat.Prime 4) hpr
        simp only [mem_insert, mem_singleton]; omega
      exact (card_le_card hsub).trans (by decide)
    refine ⟨hint_phi, ?_⟩
    calc (∫ x : Ssm → ℤ, (|((φ Ssm x).1 : ℝ)| + |((φ Ssm x).2 : ℝ)|) ∂totalLaw2 Ssm)
        ≤ ∫ x : Ssm → ℤ, (∑ p : Ssm, |(x p : ℝ)|) ∂totalLaw2 Ssm := integral_mono hint_phi hint_sum hpt_le
      _ = ∑ p : Ssm, ∫ x : Ssm → ℤ, |(x p : ℝ)| ∂totalLaw2 Ssm := (hsum_ind Finset.univ).2
      _ ≤ ∑ _p : Ssm, (4 : ℝ) := Finset.sum_le_sum fun p _ => (hint_coord p).2
      _ = (Ssm.card : ℝ) * 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ 2 * 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
      _ ≤ 16 := by norm_num
  have hint_m5 : Integrable (fun x : Ssm → ℤ => (primeModel2D m₁ m₂ S5).real {(k₁ - (φ Ssm x).1, k₂ - (φ Ssm x).2)}) (totalLaw2 Ssm) := by
    have : IsProbabilityMeasure (primeModel2D m₁ m₂ S5) := by
      unfold primeModel2D
      exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
        (show IsProbabilityMeasure (totalLaw2 S5) by infer_instance)
    exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := primeModel2D m₁ m₂ S5)]
      exact measureReal_mono (Set.subset_univ _))
  have hint_diff : Integrable (fun x : Ssm → ℤ => (primeModel2D m₁ m₂ S5).real {(k₁ - (φ Ssm x).1, k₂ - (φ Ssm x).2)} - gaussian2D V k₁ k₂) (totalLaw2 Ssm) :=
    hint_m5.sub (integrable_const _)
  have hint_rhs : Integrable (fun x : Ssm → ℤ => K₀ * (1 + primeSquareConstant) / V ^ (3 / 2 : ℝ) +
      (|((φ Ssm x).1 : ℝ)| + |((φ Ssm x).2 : ℝ)|) / V ^ (3 / 2 : ℝ)) (totalLaw2 Ssm) :=
    (integrable_const _).add (hphi_int_and_le.1.div_const _)
  have hsub_int : (primeModel2D m₁ m₂ S).real {(k₁, k₂)} - gaussian2D V k₁ k₂ =
      ∫ x : Ssm → ℤ, ((primeModel2D m₁ m₂ S5).real {(k₁ - (φ Ssm x).1, k₂ - (φ Ssm x).2)} - gaussian2D V k₁ k₂) ∂totalLaw2 Ssm := by
    rw [hconv, integral_sub hint_m5 (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hsub_int]
  have habs_int : |∫ x : Ssm → ℤ, ((primeModel2D m₁ m₂ S5).real {(k₁ - (φ Ssm x).1, k₂ - (φ Ssm x).2)} - gaussian2D V k₁ k₂) ∂totalLaw2 Ssm| ≤
      ∫ x : Ssm → ℤ, |(primeModel2D m₁ m₂ S5).real {(k₁ - (φ Ssm x).1, k₂ - (φ Ssm x).2)} - gaussian2D V k₁ k₂| ∂totalLaw2 Ssm := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x : Ssm → ℤ => (primeModel2D m₁ m₂ S5).real {(k₁ - (φ Ssm x).1, k₂ - (φ Ssm x).2)} - gaussian2D V k₁ k₂)
  have hpt_bound (x : Ssm → ℤ) :
      |(primeModel2D m₁ m₂ S5).real {(k₁ - (φ Ssm x).1, k₂ - (φ Ssm x).2)} - gaussian2D V k₁ k₂| ≤
        K₀ * (1 + primeSquareConstant) / V ^ (3 / 2 : ℝ) +
          (|((φ Ssm x).1 : ℝ)| + |((φ Ssm x).2 : ℝ)|) / V ^ (3 / 2 : ℝ) :=
    (abs_sub_le _ (gaussian2D V (k₁ - (φ Ssm x).1) (k₂ - (φ Ssm x).2)) _).trans
      (add_le_add (h5_err _ _) (gaussian2D_shift_lipschitz hVpos k₁ k₂ _ _))
  have hint_abs : Integrable (fun x : Ssm → ℤ =>
      |(primeModel2D m₁ m₂ S5).real {(k₁ - (φ Ssm x).1, k₂ - (φ Ssm x).2)} - gaussian2D V k₁ k₂|) (totalLaw2 Ssm) :=
    hint_diff.norm
  have hstep := habs_int.trans (integral_mono hint_abs hint_rhs hpt_bound)
  rw [integral_add (integrable_const _) (hphi_int_and_le.1.div_const _),
    integral_const, probReal_univ, one_smul, integral_div] at hstep
  have h16 : (∫ x : Ssm → ℤ, (|((φ Ssm x).1 : ℝ)| + |((φ Ssm x).2 : ℝ)|) ∂totalLaw2 Ssm) / V ^ (3 / 2 : ℝ) ≤
      16 / V ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_right hphi_int_and_le.2 (by positivity)
  have h1p : (0 : ℝ) ≤ 1 / V ^ (3 / 2 : ℝ) := by positivity
  linarith only [hstep, h16, h1p,
    show (K₀ * (1 + primeSquareConstant) + 16 + 1) / V ^ (3 / 2 : ℝ) =
      K₀ * (1 + primeSquareConstant) / V ^ (3 / 2 : ℝ) + 16 / V ^ (3 / 2 : ℝ) + 1 / V ^ (3 / 2 : ℝ) by ring]

end
end AllScalesEPSElliott
