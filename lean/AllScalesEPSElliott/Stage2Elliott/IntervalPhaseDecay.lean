import AllScalesEPSElliott.Stage2Elliott.SymmetricElliott
import AllScalesEPSElliott.Community.ClassicalPNTPrimeSumProof
import AllScalesEPSElliott.LowFrequency.SmoothPairSieveCRT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Reusable analytic bridges from Symmetric Stage 2 to all-scales applications:
1. `elliottIntervalDistanceLower_of_phase`: lifts `three_regime_phase_distance` to
   `ElliottIntervalDistanceLower f X (α^2 * log (log X) / 32)` for any multiplicative `f`
   taking a non-trivial constant phase `e(α)` on primes `p > w`.
2. Elementary arithmetic progression count on `[1, X]` and closed intervals `[X, X + H]`.
3. Shifted single-factor closed-interval cancellation for `f(n + h)` on `n ∈ [X, X + H], n ≡ b (mod l)`.
4. Symmetric dyadic high-frequency correlation bound (`stage1_high_frequency_symmetric`)
   needed for the 2D joint Erdős–Kac local limit theorem.
-/

namespace AllScalesEPSElliott

open Finset Filter Real
open scoped Classical ComplexConjugate

noncomputable section

/-- Constant-phase multiplicative functions satisfy `ElliottIntervalDistanceLower` at scale
`α^2 * log (log X) / 32` for all sufficiently large `X`. -/
theorem elliottIntervalDistanceLower_of_phase (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) :
    ∀ᶠ X : ℝ in atTop, ∀ (w α : ℝ) (f : ℕ → ℂ),
      w ≤ log (log X) → (log (log X)) ^ (-(1 / 4) : ℝ) ≤ |α| → |α| ≤ 1 / 2 →
      (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      ElliottIntervalDistanceLower f X (max (α ^ 2 * log (log X)) (sqrt (log (log X))) / 32) := by
  have h2X : Tendsto (fun X : ℝ => 2 * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hut := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [h2X.eventually (three_regime_phase_distance hM hV hP),
    h2X.eventually (dyadic_distance_loss hM), eventually_ge_atTop (16 : ℝ),
    (tendsto_sqrt_atTop.comp hut).eventually_ge_atTop (64 * (log 4 + 2))]
    with X hdist hloss hX hsqrt w α f hw hα hα' hf hfp q hq hq' χ t ht
  let : NeZero q := ⟨hq.ne'⟩
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < log X := log_pos (by linarith)
  have hlog2X : log X ≤ log (2 * X) := log_le_log hXpos (by linarith)
  have hU : log (log X) ≤ log (log (2 * X)) := log_le_log hlogX hlog2X
  have hUpos : 0 < log (log X) := log_pos ((lt_log_iff_exp_lt hXpos).mpr (by linarith [exp_one_lt_three]))
  have hα2 : (log (log (2 * X))) ^ (-(1 / 4) : ℝ) ≤ |α| :=
    (rpow_le_rpow_of_nonpos hUpos hU (by norm_num)).trans hα
  have h3 := hdist w α f q χ t (hw.trans hU) hα2 hα' hf hfp hq hq' ht
  have hcut : √(2 * X) / 2 ≤ X / 2 := by
    have hsq := sq_sqrt (show 0 ≤ 2 * X by positivity)
    nlinarith only [hsq, hX, sq_nonneg (√(2 * X) - 2)]
  have hmono := squaredDistance_mono_of_bounded f (twistedChar χ t) hf (norm_twistedChar_le χ t) hcut
  have hl := hloss f (twistedChar χ t) hf (norm_twistedChar_le χ t)
  rw [show (2 * X) / 2 = X by ring] at h3 hl
  have hMle : max (α ^ 2 * log (log X)) (√(log (log X))) ≤
      max (α ^ 2 * log (log (2 * X))) (√(log (log (2 * X)))) :=
    max_le_max (mul_le_mul_of_nonneg_left hU (sq_nonneg α)) (sqrt_le_sqrt hU)
  change 64 * (log 4 + 2) ≤ √(log (log X)) at hsqrt
  have hMbig : 2 * (log 4 + 2) ≤ max (α ^ 2 * log (log X)) (√(log (log X))) / 32 := by
    have h1 := le_max_right (α ^ 2 * log (log X)) (√(log (log X)))
    linarith only [hsqrt, h1]
  linarith only [h3, hmono, hl, hMle, hMbig]

/-- Elementary count of integers in a closed real interval `[X, X + H]` congruent to `b (mod l)`. -/
theorem card_closedInterval_modEq_error {X H : ℝ} (hX : 1 ≤ X) (hH : 0 ≤ H) {l : ℕ}
    (hl : 1 ≤ l) (b : ℤ) :
    |(((Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card : ℝ) -
      H / (l : ℝ)| ≤ 3 := by
  let a : ℤ := (⌈X⌉₊ : ℤ) - 1
  let c : ℤ := (⌊X + H⌋₊ : ℤ)
  have hl0 : l ≠ 0 := by omega
  have hlr : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have h1l : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  by_cases hac : a ≤ c
  · let : NeZero l := ⟨hl0⟩
    have hbij : ((Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card =
        ((Ioc a c).filter (fun n : ℤ => (n : ZMod l) = (b : ZMod l))).card := by
      apply Finset.card_nbij' (fun n : ℕ => (n : ℤ)) Int.toNat
      · intro n hn
        obtain ⟨hi, hm⟩ := mem_filter.mp hn
        obtain ⟨h1, h2⟩ := mem_Icc.mp hi
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [a]; omega, by dsimp [c]; omega⟩, ?_⟩
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm
      · intro n hn
        obtain ⟨hi, hm⟩ := mem_filter.mp hn
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hi
        have hn0 : 0 ≤ n := by dsimp [a] at h1; omega
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [a] at h1; omega, by dsimp [c] at h2; omega⟩, ?_⟩
        rw [Int.toNat_of_nonneg hn0]
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hm
      · intro n _; simp
      · intro n hn
        have h1 := (mem_Ioc.mp (mem_filter.mp hn).1).1
        exact Int.toNat_of_nonneg (by dsimp [a] at h1; omega)
    rw [hbij]
    have hs := sieve_interval_residue hl0 a c hac (b : ZMod l)
    have hceil1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have hceil2 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    have hfl1 : (⌊X + H⌋₊ : ℝ) ≤ X + H := Nat.floor_le (by linarith)
    have hfl2 : X + H < (⌊X + H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (X + H)
    have hlen : |(((c : ℝ) - (a : ℝ)) - H)| ≤ 2 := by
      dsimp [a, c]; push_cast; rw [abs_le]; constructor <;> linarith
    have hdiv : |((c : ℝ) - (a : ℝ)) / (l : ℝ) - H / (l : ℝ)| ≤ 2 := by
      rw [← sub_div, abs_div, abs_of_pos hlr]
      exact (div_le_of_le_mul₀ hlr.le (by norm_num) (by nlinarith [hlen, h1l]))
    exact (abs_sub_le _ (((c : ℝ) - (a : ℝ)) / (l : ℝ)) _).trans (by linarith)
  · have hempty : (Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]) = ∅ := by
      rw [filter_eq_empty_iff]; intro n hn; exfalso
      obtain ⟨h1, h2⟩ := mem_Icc.mp hn; dsimp [a, c] at hac; omega
    rw [hempty, card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (div_nonneg hH hlr.le)]
    have hHsmall : H ≤ 2 := by
      have h1 : (⌊X + H⌋₊ : ℝ) < (⌈X⌉₊ : ℝ) - 1 := by
        have : c < a := lt_of_not_ge hac
        exact_mod_cast this
      have hceil2 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
      have hfl2 : X + H < (⌊X + H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (X + H)
      linarith
    exact (div_le_self hH h1l).trans (by linarith)

/-- Elementary count of integers in `[1, X]` congruent to `b (mod l)`. -/
theorem card_prefix_modEq_error {X : ℝ} (hX : 1 ≤ X) {l : ℕ} (hl : 1 ≤ l) (b : ℤ) :
    |(((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card : ℝ) -
      X / (l : ℝ)| ≤ 3 := by
  have h1 : ⌈(1 : ℝ)⌉₊ = 1 := by norm_num
  have h := card_closedInterval_modEq_error (X := 1) (H := X - 1) le_rfl (by linarith) hl b
  rw [h1, show (1 : ℝ) + (X - 1) = X by ring] at h
  have hlr : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have h1l : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hd : |(X - 1) / (l : ℝ) - X / (l : ℝ)| ≤ 1 := by
    rw [← sub_div, show X - 1 - X = -1 by ring, abs_div, abs_neg, abs_one, abs_of_pos hlr]
    exact div_le_one_of_le₀ h1l hlr.le
  -- Tighter direct bound via `sieve_interval_residue` on `(0, ⌊X⌋]`
  have hl0 : l ≠ 0 := by omega
  let : NeZero l := ⟨hl0⟩
  have hbij : ((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card =
      ((Ioc (0 : ℤ) (⌊X⌋₊ : ℤ)).filter (fun n : ℤ => (n : ZMod l) = (b : ZMod l))).card := by
    apply Finset.card_nbij' (fun n : ℕ => (n : ℤ)) Int.toNat
    · intro n hn; obtain ⟨hi, hm⟩ := mem_filter.mp hn; obtain ⟨h1', h2'⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm⟩
    · intro n hn; obtain ⟨hi, hm⟩ := mem_filter.mp hn; obtain ⟨h1', h2'⟩ := mem_Ioc.mp hi
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]; exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hm
    · intro n _; simp
    · intro n hn; exact Int.toNat_of_nonneg (by have := (mem_Ioc.mp (mem_filter.mp hn).1).1; omega)
  rw [hbij]
  have hs := sieve_interval_residue hl0 0 (⌊X⌋₊ : ℤ) (Int.natCast_nonneg _) (b : ZMod l)
  simp only [Int.cast_zero, sub_zero, Int.cast_natCast] at hs
  have hfl1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hfl2 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hdiff : |(⌊X⌋₊ : ℝ) / (l : ℝ) - X / (l : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hlr]
    exact div_le_one_of_le₀ ((abs_le.mpr ⟨by linarith, by linarith⟩).trans h1l) hlr.le
  exact (abs_sub_le _ ((⌊X⌋₊ : ℝ) / (l : ℝ)) _).trans (by linarith)

/-- Shifting a single-factor closed-interval sum `∑ f(n + h)` to `∑ f(m) * 1` costs at most `2h + 2`. -/
theorem closedInterval_shift_single_factor {X H : ℝ} (hX : 1 ≤ X) (_hH : 0 ≤ H)
    {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (h l : ℕ) (b : ℤ) :
    ‖elliottClosedIntervalSum (fun _ => (1 : ℂ)) f X H h l b -
      elliottClosedIntervalSum f (fun _ => (1 : ℂ)) X H 1 l (b + h)‖ ≤ 2 * (h : ℝ) := by
  unfold elliottClosedIntervalSum
  simp only [one_mul, mul_one]
  let A := ⌈X⌉₊
  let B := ⌊X + H⌋₊
  let F (m : ℕ) : ℂ := if (m : ℤ) ≡ b + h [ZMOD (l : ℤ)] then f m else 0
  have h1 : (∑ n ∈ Icc A B, if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then f (n + h) else 0) =
      ∑ m ∈ Icc (A + h) (B + h), F m := by
    apply Finset.sum_nbij' (· + h) (· - h)
    · intro n hn; obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm; obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n _; omega
    · intro m hm; have := (mem_Icc.mp hm).1; omega
    · intro n _
      dsimp only [F]
      have heq : ((n + h : ℕ) : ℤ) ≡ b + h [ZMOD (l : ℤ)] ↔ (n : ℤ) ≡ b [ZMOD (l : ℤ)] := by
        push_cast; exact ⟨Int.ModEq.add_right_cancel' (h : ℤ), fun hm => hm.add_right (h : ℤ)⟩
      simp only [heq]
  rw [h1]
  have hApos : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hFn (m : ℕ) (hm : 1 ≤ m) : ‖F m‖ ≤ 1 := by
    dsimp [F]; split <;> [exact hf m hm; simp]
  let S₁ := Icc (A + h) (B + h)
  let S₂ := Icc A B
  have hdiff : (∑ m ∈ S₁, F m) - ∑ m ∈ S₂, F m =
      (∑ m ∈ S₁ \ S₂, F m) - ∑ m ∈ S₂ \ S₁, F m := by
    have hsp1 : ∑ m ∈ S₁, F m = (∑ m ∈ S₁ \ S₂, F m) + ∑ m ∈ S₁ ∩ S₂, F m := by
      rw [← sum_union (disjoint_sdiff_inter S₁ S₂), sdiff_union_inter]
    have hsp2 : ∑ m ∈ S₂, F m = (∑ m ∈ S₂ \ S₁, F m) + ∑ m ∈ S₂ ∩ S₁, F m := by
      rw [← sum_union (disjoint_sdiff_inter S₂ S₁), sdiff_union_inter]
    rw [hsp1, hsp2, inter_comm S₂ S₁]; abel
  rw [hdiff]
  have hsub1 : S₁ \ S₂ ⊆ Ioc B (B + h) := by
    intro m hm; obtain ⟨hm1, hm2⟩ := mem_sdiff.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm1
    have hgt : B < m := by
      by_contra hle; exact hm2 (mem_Icc.mpr ⟨by omega, by omega⟩)
    exact mem_Ioc.mpr ⟨hgt, hhi⟩
  have hsub2 : S₂ \ S₁ ⊆ Ico A (A + h) := by
    intro m hm; obtain ⟨hm1, hm2⟩ := mem_sdiff.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm1
    have hlt : m < A + h := by
      by_contra hge; exact hm2 (mem_Icc.mpr ⟨by omega, by omega⟩)
    exact mem_Ico.mpr ⟨hlo, hlt⟩
  have hb1 : ‖∑ m ∈ S₁ \ S₂, F m‖ ≤ (h : ℝ) := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _m ∈ S₁ \ S₂, (1 : ℝ) := sum_le_sum fun m hm =>
            hFn m (by have := (mem_Icc.mp (mem_sdiff.mp hm).1).1; omega)
         _ = ((S₁ \ S₂).card : ℝ) := by simp
         _ ≤ ((Ioc B (B + h)).card : ℝ) := by exact_mod_cast card_le_card hsub1
         _ = (h : ℝ) := by simp
  have hb2 : ‖∑ m ∈ S₂ \ S₁, F m‖ ≤ (h : ℝ) := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _m ∈ S₂ \ S₁, (1 : ℝ) := sum_le_sum fun m hm =>
            hFn m (by have := (mem_Icc.mp (mem_sdiff.mp hm).1).1; omega)
         _ = ((S₂ \ S₁).card : ℝ) := by simp
         _ ≤ ((Ico A (A + h)).card : ℝ) := by exact_mod_cast card_le_card hsub2
         _ = (h : ℝ) := by simp
  exact (norm_sub_le ..).trans (by linarith)

/-- Shifting a single-factor prefix sum `∑_{n ≤ X} f(n + h)` to `∑_{m ≤ X} f(m)` costs at most `2h`. -/
theorem prefix_shift_single_factor {X : ℝ} (hX : 1 ≤ X)
    {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (h l : ℕ) (b : ℤ) :
    ‖elliottProgressionSum (fun _ => (1 : ℂ)) f X h l b -
      elliottProgressionSum f (fun _ => (1 : ℂ)) X 1 l (b + h)‖ ≤ 2 * (h : ℝ) := by
  have h1 : ⌈(1 : ℝ)⌉₊ = 1 := by norm_num
  have heq (f₁ f₂ : ℕ → ℂ) (hh : ℕ) (bb : ℤ) :
      elliottProgressionSum f₁ f₂ X hh l bb =
        elliottClosedIntervalSum f₁ f₂ 1 (X - 1) hh l bb := by
    simp only [elliottProgressionSum, elliottClosedIntervalSum, h1, show (1 : ℝ) + (X - 1) = X by ring]
  rw [heq, heq]
  exact closedInterval_shift_single_factor (X := 1) (H := X - 1) le_rfl (by linarith) hf h l b

/-- Right-factor high-frequency dyadic bound matching `stage1_high_frequency_of_elliott_rate`:
controls `∑_{N ≤ n < 2N} f(n) g(n + h)` whenever the second factor `g` has constant phase `e(α)`
on primes `p > w` with `|α| ≥ U^{-1/4}` and `1 ≤ h ≤ exp (c_h * sqrt U)`. -/
theorem dyadic_high_frequency_symmetric (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ c > (0 : ℝ), ∃ ch > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N)
      ∀ (h : ℕ), 1 ≤ h → (h : ℝ) ≤ exp (ch * sqrt U) →
      ∀ (a : ℝ), 1 / U ^ (1 / 4 : ℝ) ≤ |a| → |a| ≤ 1 / 2 →
      ∀ (l : ℕ) (b : ℤ), 1 ≤ l →
      ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
        ((∀ p : ℕ, p.Prime → ⌊U⌋₊ < p → f p = additiveChar a 1) →
          ‖∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then f n * g (n + h) else 0‖ ≤
            B * N * exp (-c * sqrt U)) ∧
        ((∀ p : ℕ, p.Prime → ⌊U⌋₊ < p → g p = additiveChar a 1) →
          ‖∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then f n * g (n + h) else 0‖ ≤
            B * N * exp (-c * sqrt U)) := by
  have hM := proved_mertens_input
  have hP := classical_pnt_prime_sum_of_mod_five hθ
  obtain ⟨A, hA, lam, hlam, C, hC, _, rateL, rateR⟩ := stage2_unnormalized_rate_symmetric hθ hMRT h007
  let ch : ℝ := min (1 / (100 * A)) (1 / 64000 : ℝ)
  let c : ℝ := min 1 (min (lam / A) (lam / 640))
  have hch : 0 < ch := lt_min (by positivity) (by norm_num)
  have hc : 0 < c := lt_min one_pos (lt_min (div_pos hlam (by linarith)) (by positivity))
  refine ⟨c, hc, ch, hch, 3 * C + 2, by positivity, ?_⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (elliott_high_frequency_distance hM hV hP)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop X₀,
    hut.eventually_ge_atTop 1, eventually_ge_atTop (3 : ℕ)] with N hcut hU hN U h hh hhB a ha ha' l b hl f g hf hg
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : 1 < (N : ℝ) := by linarith only [hN']
  have hu : 0 < U := zero_lt_one.trans_le hU
  have hhalf_diff : ‖∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then f n * g (n + h) else 0‖ ≤
      ‖elliottProgressionSum f g ((2 * N : ℕ) : ℝ) h l b‖ +
        ‖elliottProgressionSum f g (N : ℝ) h l b‖ + 2 := by
    let F (n : ℕ) : ℂ := if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then f n * g (n + h) else 0
    have hnorm {n : ℕ} (hn0 : 0 < n) : ‖F n‖ ≤ 1 := by
      dsimp [F]; split
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 n hn0)).trans (hg.2.1 _ (by omega))
      · simp
    have hP_eq (x : ℕ) (hx : 0 < x) : elliottProgressionSum f g (x : ℝ) h l b =
        (∑ n ∈ Ico 1 x, F n) + F x := by
      simp only [elliottProgressionSum, Nat.floor_natCast, ← Ico_succ_right_eq_Icc]
      exact sum_Ico_succ_top hx F
    have hsum := sum_Ico_consecutive F (by omega : 0 < N) (show N ≤ 2 * N by omega)
    have he : (∑ n ∈ Ico N (2 * N), F n) =
        (elliottProgressionSum f g ((2 * N : ℕ) : ℝ) h l b -
          elliottProgressionSum f g (N : ℝ) h l b) + (F N - F (2 * N)) := by
      rw [hP_eq _ (by omega), hP_eq _ (by omega), ← hsum]; abel
    change ‖∑ n ∈ Ico N (2 * N), F n‖ ≤ _
    rw [he]
    exact (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans
      (by linarith only [hnorm (by omega : 0 < N), hnorm (by omega : 0 < 2 * N)]))
  have hscale_of {Y : ℕ} (hNY : N ≤ Y) {φ : ℕ → ℂ} (hφ : IsOneBoundedMultiplicative φ)
      (hφp : ∀ p : ℕ, p.Prime → ⌊U⌋₊ < p → φ p = additiveChar a 1) :
      (h : ℝ) ≤ (elliottScaleL A (1 / 40) φ (Y : ℝ)) ^ (1 / 100 : ℝ) ∧
      (elliottScaleL A (1 / 40) φ (Y : ℝ)) ^ (-lam) ≤ exp (-c * sqrt U) := by
    have hY : (N : ℝ) ≤ Y := by exact_mod_cast hNY
    have hY3 : (3 : ℝ) ≤ Y := hN'.trans hY
    have hY1 : 1 < (Y : ℝ) := by linarith
    let V := log (log (Y : ℝ))
    have huv : U ≤ V := log_le_log (log_pos hn) (log_le_log (zero_lt_one.trans hn) hY)
    have hw : (⌊U⌋₊ : ℝ) ≤ V := (Nat.floor_le hu.le).trans huv
    have ha0 : V ^ (-(1 / 4) : ℝ) ≤ |a| :=
      (rpow_le_rpow_of_nonpos hu huv (by norm_num)).trans (by simpa only [rpow_neg hu.le, one_div] using ha)
    have hd := hX₀ (Y : ℝ) (hcut.trans hY) (⌊U⌋₊ : ℝ) a φ hw ha0 ha' (fun p hp => hφ.2.1 p hp.pos)
      (fun p hp hlt => hφp p hp (by exact_mod_cast hlt))
    have hm : sqrt U / 16 ≤ elliottMStar φ (Y : ℝ) :=
      (div_le_div_of_nonneg_right ((sqrt_le_sqrt huv).trans (le_max_right ..)) (by norm_num)).trans hd
    have hroot : sqrt U ≤ U := sqrt_le_self_iff.mpr (Or.inr hU)
    have hLlow : exp (100 * ch * sqrt U) ≤ elliottScaleL A (1 / 40) φ (Y : ℝ) := by
      apply le_min
      · rw [rpow_def_of_pos (log_pos hY1), exp_le_exp]
        have hchA : 100 * ch ≤ 1 / A := by
          have := min_le_left (1 / (100 * A)) (1 / 64000 : ℝ)
          dsimp [ch]; field_simp [show A ≠ 0 by linarith] at this ⊢; linarith
        calc 100 * ch * sqrt U ≤ (1 / A) * sqrt U := mul_le_mul_of_nonneg_right hchA (sqrt_nonneg U)
             _ ≤ (1 / A) * V := mul_le_mul_of_nonneg_left (hroot.trans huv) (by positivity)
             _ = V * (1 / A) := by ring
      · rw [exp_le_exp]
        have hch2 : 100 * ch ≤ 1 / 640 := by
          have := min_le_right (1 / (100 * A)) (1 / 64000 : ℝ)
          dsimp [ch]; linarith
        linarith only [hm, mul_le_mul_of_nonneg_right hch2 (sqrt_nonneg U)]
    refine ⟨?_, ?_⟩
    · apply hhB.trans
      have heq : exp (ch * sqrt U) = (exp (100 * ch * sqrt U)) ^ (1 / 100 : ℝ) := by
        rw [← exp_mul]; congr 1; ring
      rw [heq]
      exact rpow_le_rpow (exp_pos _).le hLlow (by norm_num)
    · rw [elliott_scale_absorption hY1 hlam.le]
      apply max_le
      · rw [rpow_def_of_pos (log_pos hY1), exp_le_exp]
        have hc₁ : c ≤ lam / A := (min_le_right ..).trans (min_le_left ..)
        have hbound := mul_le_mul_of_nonneg_left (hroot.trans huv) (div_nonneg hlam.le (by linarith only [hA] : (0 : ℝ) ≤ A))
        have hcoef := mul_le_mul_of_nonneg_right hc₁ (sqrt_nonneg U)
        change V * (-lam / A) ≤ -c * sqrt U
        linarith only [hbound, hcoef, show V * (-lam / A) = -(lam / A * V) by ring]
      · rw [exp_le_exp]
        have hc₂ : c ≤ lam / 640 := (min_le_right ..).trans (min_le_right ..)
        have h₁ := mul_le_mul_of_nonneg_left hm hlam.le
        have h₂ := mul_le_mul_of_nonneg_right hc₂ (sqrt_nonneg U)
        linarith only [h₁, h₂]
  have hdom : 1 ≤ (N : ℝ) * exp (-c * sqrt U) := by
    have hle : c * sqrt U ≤ log N := (mul_le_of_le_one_left (sqrt_nonneg _) (min_le_left ..)).trans
      ((sqrt_le_self_iff.mpr (Or.inr hU)).trans (log_le_self (log_pos hn).le))
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul]
    exact (exp_le_exp.mpr hle).trans_eq (exp_log (zero_lt_one.trans hn))
  constructor
  · intro hfp
    have sb (Y : ℕ) (hNY : N ≤ Y) : ‖elliottProgressionSum f g (Y : ℝ) h l b‖ ≤ C * Y * exp (-c * sqrt U) := by
      have ⟨hhY, hdY⟩ := hscale_of hNY hf hfp
      have hY3 : (3 : ℝ) ≤ Y := hN'.trans (by exact_mod_cast hNY)
      have hYpos : (0 : ℝ) < Y := by linarith
      have hr := rateL (Y : ℝ) hY3 f g hf hg h l b hh hhY hl
      have hr' := mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hdY hC.le)) hYpos.le
      convert hr' using 1 <;> field_simp [hYpos.ne']
    have h₁ := sb N le_rfl; have h₂ := sb (2 * N) (by omega)
    apply hhalf_diff.trans; push_cast at h₂ ⊢; linarith only [h₁, h₂, hdom]
  · intro hgp
    have sb (Y : ℕ) (hNY : N ≤ Y) : ‖elliottProgressionSum f g (Y : ℝ) h l b‖ ≤ C * Y * exp (-c * sqrt U) := by
      have ⟨hhY, hdY⟩ := hscale_of hNY hg hgp
      have hY3 : (3 : ℝ) ≤ Y := hN'.trans (by exact_mod_cast hNY)
      have hYpos : (0 : ℝ) < Y := by linarith
      have hr := rateR (Y : ℝ) hY3 f g hf hg h l b hh hhY hl
      have hr' := mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hdY hC.le)) hYpos.le
      convert hr' using 1 <;> field_simp [hYpos.ne']
    have h₁ := sb N le_rfl; have h₂ := sb (2 * N) (by omega)
    apply hhalf_diff.trans; push_cast at h₂ ⊢; linarith only [h₁, h₂, hdom]

end
end AllScalesEPSElliott
