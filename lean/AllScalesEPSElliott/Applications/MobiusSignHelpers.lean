import AllScalesEPSElliott.Applications.SquarefreePairsPositivity
import AllScalesEPSElliott.Applications.ModQFourierCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
All-scales Möbius non-zero sign patterns `(μ(n), μ(n + h)) = (ε₁, ε₂) ∈ {-1, 1}²`
on `[1, X]` and near-full closed intervals `[X, X + H]` (`X (log X)^{-c₀} ≤ H ≤ X`),
uniformly over moving shifts `1 ≤ h ≤ (log X)^{θ_h}` and moving arithmetic progressions
`n ≡ b (mod l)` (`1 ≤ l ≤ (log X)^{θ_l}`), with explicit singular-series density
`sqfPairDensity h l b / 4` (uniformly `≥ 1/400 > 0` for `l = 1`) and power-of-`log X` error.
-/

namespace AllScalesEPSElliott

open Finset Filter Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

/-- Count of `n ∈ [1, X]` with `n ≡ b [ZMOD l]` and `(μ(n), μ(n + h)) = (ε₁, ε₂)`. -/
def mobiusPatternPrefixCount (ε₁ ε₂ : ℤ) (X : ℝ) (h l : ℕ) (b : ℤ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ μ n = ε₁ ∧ μ (n + h) = ε₂).card

/-- Count of `n ∈ [X, X + H]` with `n ≡ b [ZMOD l]` and `(μ(n), μ(n + h)) = (ε₁, ε₂)`. -/
def mobiusPatternClosedCount (ε₁ ε₂ : ℤ) (X H : ℝ) (h l : ℕ) (b : ℤ) : ℕ :=
  ((Icc ⌈X⌉₊ ⌊X + H⌋₊).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ μ n = ε₁ ∧ μ (n + h) = ε₂).card

theorem moebius_mul_bdd' : IsOneBoundedMultiplicative (fun n : ℕ => (μ n : ℂ)) := by
  refine ⟨by simp, fun n _ => ?_, fun m n _ _ hco => by dsimp only; rw [← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hco]⟩
  rw [Complex.norm_intCast]
  by_cases hsf : Squarefree n
  · rw [moebius_apply_of_squarefree hsf]; simp
  · rw [moebius_eq_zero_of_not_squarefree hsf]; simp

theorem moebiusSq_mul_bdd' : IsOneBoundedMultiplicative (fun n : ℕ => (μ n : ℂ) ^ 2) := by
  refine ⟨by simp, fun n _ => ?_, fun m n _ _ hco => by dsimp only; rw [← mul_pow, ← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hco]⟩
  rw [norm_pow, Complex.norm_intCast]
  by_cases hsf : Squarefree n
  · rw [moebius_apply_of_squarefree hsf]; simp
  · rw [moebius_eq_zero_of_not_squarefree hsf]; simp

/-- Exact algebraic expansion of `1_{μ(n) = ε₁ ∧ μ(n+h) = ε₂}` for `ε₁, ε₂ ∈ {-1, 1}`. -/
private theorem moebius_pair_expansion (n h : ℕ) {ε₁ ε₂ : ℤ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    (if μ n = ε₁ ∧ μ (n + h) = ε₂ then (1 : ℂ) else 0) =
      ((1 : ℂ) / 4) * ((μ n : ℂ) ^ 2 * (μ (n + h) : ℂ) ^ 2 +
        (ε₁ : ℂ) * ((μ n : ℂ) * (μ (n + h) : ℂ) ^ 2) +
        (ε₂ : ℂ) * ((μ n : ℂ) ^ 2 * (μ (n + h) : ℂ)) +
        ((ε₁ * ε₂ : ℤ) : ℂ) * ((μ n : ℂ) * (μ (n + h) : ℂ))) := by
  have hvals (m : ℕ) : μ m = 0 ∨ μ m = 1 ∨ μ m = -1 := by
    by_cases hsf : Squarefree m
    · rw [moebius_apply_of_squarefree hsf]
      rcases Nat.even_or_odd (cardFactors m) with ⟨k, hk⟩ | ⟨k, hk⟩
      · right; left; rw [hk, ← two_mul, pow_mul]; norm_num
      · right; right; rw [hk, pow_add, pow_one, pow_mul]; norm_num
    · left; exact moebius_eq_zero_of_not_squarefree hsf
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
    rcases hvals n with h1 | h1 | h1 <;> rcases hvals (n + h) with h2 | h2 | h2 <;>
    simp [h1, h2] <;> norm_num

/-- Auxiliary geometric error bound for the Möbius squarefree-pair sieve truncation `D`. -/
theorem mobius_geom_err {X H c₀ c : ℝ} {l D : ℕ}
    (hX : 16 ≤ X) (hc₀ : 0 < c₀) (hc : c = c₀ / 4) (hc_le : c ≤ 1 / 4)
    (hsqrtX : 10 * (log X) ^ 4 ≤ sqrt X)
    (hlb_c : (l : ℝ) ≤ (log X) ^ (c / 4))
    (hDhi : (D : ℝ) ≤ 2 * (log X) ^ (3 * c / 2))
    (hHlo : X * (log X) ^ (-c₀ / 2) ≤ H) :
    (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (3 * X) + 1) / H ≤ 3 * (log X) ^ (-c) := by
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ log X := (le_log_iff_exp_le hXpos).mpr (exp_one_lt_three.le.trans (by linarith))
  have hlogp : 0 < log X := zero_lt_one.trans_le hlog1
  have hHpos : 0 < H := (mul_pos hXpos (rpow_pos_of_pos hlogp _)).trans_le hHlo
  have hsq3 : sqrt (3 * X) ≤ 2 * sqrt X := by
    have h4 : 2 * sqrt X = sqrt (4 * X) := by
      rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    rw [h4]; exact sqrt_le_sqrt (by linarith)
  have hDsq : (D : ℝ) ^ 2 ≤ 4 * (log X) ^ (3 * c) := by
    calc (D : ℝ) ^ 2 ≤ (2 * (log X) ^ (3 * c / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg D) hDhi 2
         _ = 4 * ((log X) ^ (3 * c / 2)) ^ 2 := by ring
         _ = 4 * (log X) ^ (3 * c) := by rw [← rpow_mul_natCast hlogp.le]; congr 2; ring
  have h1 : (l : ℝ) * (3 * (D : ℝ) ^ 2 + 1) ≤ 13 * (log X) ^ (13 * c / 4) := by
    have h1p : (1 : ℝ) ≤ (log X) ^ (3 * c) := one_le_rpow hlog1 (by linarith)
    calc (l : ℝ) * (3 * (D : ℝ) ^ 2 + 1) ≤ (log X) ^ (c / 4) * (13 * (log X) ^ (3 * c)) :=
            mul_le_mul hlb_c (by linarith) (by positivity) (by positivity)
         _ = 13 * (log X) ^ (13 * c / 4) := by rw [mul_left_comm, ← rpow_add hlogp]; congr 2; ring
  have h2 : (l : ℝ) * ((3 * (D : ℝ) + 3) * sqrt (3 * X)) ≤ 18 * (log X) ^ (7 * c / 4) * sqrt X := by
    have h1p : (1 : ℝ) ≤ (log X) ^ (3 * c / 2) := one_le_rpow hlog1 (by linarith)
    calc (l : ℝ) * ((3 * (D : ℝ) + 3) * sqrt (3 * X))
        ≤ (log X) ^ (c / 4) * ((9 * (log X) ^ (3 * c / 2)) * (2 * sqrt X)) :=
          mul_le_mul hlb_c (mul_le_mul (by linarith) hsq3 (sqrt_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = 18 * (log X) ^ (7 * c / 4) * sqrt X := by
          rw [show (log X) ^ (c / 4) * (9 * (log X) ^ (3 * c / 2) * (2 * sqrt X)) =
            18 * ((log X) ^ (c / 4) * (log X) ^ (3 * c / 2)) * sqrt X by ring, ← rpow_add hlogp]
          congr 3; ring
  have hnum1 : 13 * (log X) ^ (13 * c / 4) / H ≤ (log X) ^ (-c) := by
    rw [div_le_iff₀ hHpos]
    have h4 : (log X) ^ (13 * c / 4) ≤ (log X) ^ (8 - c₀ / 2 - c) :=
      rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have h8 : (log X) ^ (8 - c₀ / 2 - c) = ((log X) ^ 4 * (log X) ^ 4) * (log X) ^ (-c₀ / 2 - c) := by
      rw [show (log X) ^ 4 = (log X) ^ (4 : ℝ) by norm_cast, ← rpow_add hlogp, ← rpow_add hlogp]
      congr 1; ring
    have hsq' : 100 * ((log X) ^ 4 * (log X) ^ 4) ≤ sqrt X * sqrt X := by
      have := mul_le_mul hsqrtX hsqrtX (by positivity) (sqrt_nonneg X); linarith
    calc 13 * (log X) ^ (13 * c / 4)
        ≤ 100 * ((log X) ^ 4 * (log X) ^ 4) * (log X) ^ (-c₀ / 2 - c) := by
          rw [mul_assoc, ← h8]; have : 0 ≤ (log X) ^ (8 - c₀ / 2 - c) := rpow_nonneg hlogp.le _; linarith
      _ ≤ (sqrt X * sqrt X) * (log X) ^ (-c₀ / 2 - c) :=
          mul_le_mul_of_nonneg_right hsq' (rpow_nonneg hlogp.le _)
      _ = X * (log X) ^ (-c₀ / 2) * (log X) ^ (-c) := by
          rw [mul_self_sqrt hXpos.le, show (log X) ^ (-c₀ / 2 - c) = (log X) ^ (-c₀ / 2) * (log X) ^ (-c) by
            rw [← rpow_add hlogp, sub_eq_add_neg], mul_assoc]
      _ ≤ (log X) ^ (-c) * H := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hHlo (rpow_nonneg hlogp.le _)
  have hnum2 : 18 * (log X) ^ (7 * c / 4) * sqrt X / H ≤ 2 * (log X) ^ (-c) := by
    rw [div_le_iff₀ hHpos]
    have h4 : (log X) ^ (7 * c / 4) ≤ (log X) ^ (4 - c₀ / 2 - c) :=
      rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have h4e : (log X) ^ (4 - c₀ / 2 - c) = (log X) ^ 4 * (log X) ^ (-c₀ / 2 - c) := by
      rw [show (log X) ^ 4 = (log X) ^ (4 : ℝ) by norm_cast, ← rpow_add hlogp]; congr 1; ring
    calc 18 * (log X) ^ (7 * c / 4) * sqrt X
        ≤ 2 * (10 * (log X) ^ 4 * sqrt X) * (log X) ^ (-c₀ / 2 - c) := by
          have : 18 * (log X) ^ (7 * c / 4) ≤ 20 * (log X) ^ (4 - c₀ / 2 - c) := by
            have := rpow_nonneg hlogp.le (7 * c / 4); linarith
          have hmul := mul_le_mul_of_nonneg_right this (sqrt_nonneg X)
          rw [h4e] at hmul; linarith
      _ ≤ 2 * (sqrt X * sqrt X) * (log X) ^ (-c₀ / 2 - c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsqrtX (sqrt_nonneg X)) (by norm_num)) (rpow_nonneg hlogp.le _)
      _ = 2 * (log X) ^ (-c) * (X * (log X) ^ (-c₀ / 2)) := by
          rw [mul_self_sqrt hXpos.le, show (log X) ^ (-c₀ / 2 - c) = (log X) ^ (-c) * (log X) ^ (-c₀ / 2) by
            rw [← rpow_add hlogp]; congr 1; ring]; ring
      _ ≤ 2 * (log X) ^ (-c) * H := mul_le_mul_of_nonneg_left hHlo (by positivity)
  calc (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (3 * X) + 1) / H
      = ((l : ℝ) * (3 * (D : ℝ) ^ 2 + 1)) / H + ((l : ℝ) * ((3 * (D : ℝ) + 3) * sqrt (3 * X))) / H := by ring
    _ ≤ 13 * (log X) ^ (13 * c / 4) / H + 18 * (log X) ^ (7 * c / 4) * sqrt X / H :=
        add_le_add (div_le_div_of_nonneg_right h1 hHpos.le) (div_le_div_of_nonneg_right h2 hHpos.le)
    _ ≤ (log X) ^ (-c) + 2 * (log X) ^ (-c) := add_le_add hnum1 hnum2
    _ = 3 * (log X) ^ (-c) := by ring

/-- Algebraic combination of the squarefree main term and three binary Möbius correlations. -/
theorem mobius_pattern_combine {s : Finset ℕ} {w dens E₀ E₁ : ℝ} {ε₁ ε₂ : ℤ} {h l : ℕ} {b : ℤ}
    (hw : 0 ≤ w) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hmain : |w * (∑ n ∈ s.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]),
        ((μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2)) - dens| ≤ E₀)
    (hc1 : w * ‖∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) * (μ (n + h) : ℂ) ^ 2 else 0‖ ≤ E₁)
    (hc2 : w * ‖∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) ^ 2 * (μ (n + h) : ℂ) else 0‖ ≤ E₁)
    (hc3 : w * ‖∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) * (μ (n + h) : ℂ) else 0‖ ≤ E₁) :
    |w * ((s.filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ μ n = ε₁ ∧ μ (n + h) = ε₂).card : ℝ) -
        dens / 4| ≤ (E₀ + 3 * E₁) / 4 := by
  have hexp : ((s.filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ μ n = ε₁ ∧ μ (n + h) = ε₂).card : ℂ) =
      ((1 : ℂ) / 4) *
        ((((∑ n ∈ s.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]),
            ((μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2)) : ℝ) : ℂ) +
         (ε₁ : ℂ) * (∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) * (μ (n + h) : ℂ) ^ 2 else 0) +
         (ε₂ : ℂ) * (∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) ^ 2 * (μ (n + h) : ℂ) else 0) +
         ((ε₁ * ε₂ : ℤ) : ℂ) * (∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) * (μ (n + h) : ℂ) else 0)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    have hpt (n : ℕ) : (if (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ μ n = ε₁ ∧ μ (n + h) = ε₂ then (1 : ℂ) else 0) =
        ((1 : ℂ) / 4) *
          ((if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) ^ 2 * (μ (n + h) : ℂ) ^ 2 else 0) +
           (ε₁ : ℂ) * (if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) * (μ (n + h) : ℂ) ^ 2 else 0) +
           (ε₂ : ℂ) * (if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) ^ 2 * (μ (n + h) : ℂ) else 0) +
           ((ε₁ * ε₂ : ℤ) : ℂ) * (if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) * (μ (n + h) : ℂ) else 0)) := by
      by_cases hm : (n : ℤ) ≡ b [ZMOD (l : ℤ)]
      · simp only [hm, true_and, ↓reduceIte]; exact moebius_pair_expansion n h hε₁ hε₂
      · simp [hm]
    simp_rw [hpt, ← mul_sum, sum_add_distrib, ← mul_sum]
    congr 1; congr 1; congr 1; congr 1
    rw [← sum_filter]; push_cast; rfl
  have hdiff : ((w * ((s.filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ μ n = ε₁ ∧ μ (n + h) = ε₂).card : ℝ) -
      dens / 4 : ℝ) : ℂ) =
      ((1 : ℂ) / 4) *
        ((((w * (∑ n ∈ s.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]),
            ((μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2)) - dens : ℝ) : ℂ) +
         (ε₁ : ℂ) * ((w : ℂ) * (∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) * (μ (n + h) : ℂ) ^ 2 else 0)) +
         (ε₂ : ℂ) * ((w : ℂ) * (∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) ^ 2 * (μ (n + h) : ℂ) else 0)) +
         ((ε₁ * ε₂ : ℤ) : ℂ) * ((w : ℂ) * (∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) * (μ (n + h) : ℂ) else 0)))) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, hexp]; push_cast; ring
  have hnorm_eps (ε : ℤ) (hε : ε = 1 ∨ ε = -1) : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hn := congrArg norm hdiff
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, show ‖((1 : ℂ) / 4)‖ = 1 / 4 by norm_num] at hn
  rw [hn]
  have htri : ‖(((w * (∑ n ∈ s.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]),
            ((μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2)) - dens : ℝ) : ℂ) +
         (ε₁ : ℂ) * ((w : ℂ) * (∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) * (μ (n + h) : ℂ) ^ 2 else 0)) +
         (ε₂ : ℂ) * ((w : ℂ) * (∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) ^ 2 * (μ (n + h) : ℂ) else 0)) +
         ((ε₁ * ε₂ : ℤ) : ℂ) * ((w : ℂ) * (∑ n ∈ s, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then (μ n : ℂ) * (μ (n + h) : ℂ) else 0)))‖ ≤
      E₀ + 3 * E₁ := by
    refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)) le_rfl).trans ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, abs_of_nonneg hw,
      hnorm_eps ε₁ hε₁, hnorm_eps ε₂ hε₂, Int.cast_mul, one_mul]
    linarith
  linarith


end
end AllScalesEPSElliott
