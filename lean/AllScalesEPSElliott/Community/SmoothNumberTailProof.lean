import AllScalesEPSElliott.Community.SmoothNumberTailSieve
import AllScalesEPSElliott.Community.GoldbachProofs.CanfieldErdosPomerance1983SmoothNumbersUniform

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Unconditional discharge of `SmoothNumberTailInput` assembling Piece A (`SmoothNumberTailSieve`),
Subcase B1 (`SmoothNumberTailSieve`), and Subcase B2 (Canfield–Erdős–Pomerance uniform bound).
-/

namespace AllScalesEPSElliott

open Finset Real Filter

noncomputable section

private theorem smooth_tail_pieceB2 {X₀ z_M : ℕ} {U₀ C_M : ℝ}
    (hX₀16 : 16 ≤ X₀) (_hCM : 0 < C_M)
    (hMz4 : ∀ z : ℕ, max 3 z_M ≤ z →
      (∏ p ∈ (Nat.primesLE (z ^ 4)).filter (z < ·), (1 - (p : ℝ)⁻¹)⁻¹) ≤ C_M)
    (hCEP : ∀ N Y : ℕ, X₀ ≤ N → 2 ≤ Y →
      (log (N : ℝ)) ^ (1 + (1 / 4 : ℝ)) ≤ (Y : ℝ) →
      U₀ ≤ log (N : ℝ) / log (Y : ℝ) →
      let u : ℝ := log (N : ℝ) / log (Y : ℝ)
      let psi : ℝ := ((@Finset.filter ℕ (fun n : ℕ => ∀ p ∈ n.primeFactors, p ≤ Y)
        (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ)
      (N : ℝ) * u ^ (-(1 + (1 / 4 : ℝ)) * u) ≤ psi ∧ psi ≤ (N : ℝ) * u ^ (-(1 - (1 / 4 : ℝ)) * u))
    {N z : ℕ} {T : ℝ} (hz100 : 100 ≤ z) (hzX0 : X₀ ≤ z) (hzM : max 3 z_M ≤ z)
    (hTpos : 0 < T) (hTN : T ≤ (N : ℝ))
    (hu10000 : 10000 < log T / log (z : ℝ)) (huU0 : 4 * U₀ + 8 < log T / log (z : ℝ))
    (hscaleN : (log (N : ℝ)) ^ (1 + (1 / 4 : ℝ)) ≤ (z : ℝ)) :
    (((Finset.Icc 1 N).filter (fun n => (N : ℝ) / (z : ℝ) ^ 4 < (smoothPart z n : ℝ))).card : ℝ) ≤
      exp 5 * C_M * (N : ℝ) * exp (-(log T / log (z : ℝ))) := by
  have hz : 2 ≤ z := by omega
  have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz_pos : 0 < log (z : ℝ) := log_pos (by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hTpos hTN
  have hlogN_ge_T : log T ≤ log (N : ℝ) := log_le_log hTpos hTN
  let u : ℝ := log T / log (z : ℝ)
  have hsumB := card_smooth_large_le_sum_psi N z hz
  let Rset := (Nat.primesLE (z ^ 4)).filter (z < ·)
  have heulerR : ∑ m ∈ supportedOn Rset (z ^ 4), (m : ℝ)⁻¹ ≤ C_M := by
    let g : ℕ → ℝ := fun m => if m = 0 then 0 else (m : ℝ)⁻¹
    have h1 := sum_supportedOn_le_euler_prod Rset
      (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2) (z ^ 4) g
      (by simp [g])
      (fun a b => by
        dsimp only [g]; by_cases ha : a = 0; · simp [ha]
        by_cases hb : b = 0; · simp [hb]
        simp only [mul_eq_zero, ha, hb, or_self, ↓reduceIte, Nat.cast_mul, mul_inv])
      (fun m => by dsimp only [g]; split_ifs <;> positivity)
      (fun p hp => by
        have hpr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
        simp only [g, hpr.ne_zero, ↓reduceIte]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hpr.one_lt))
    have hsum_eq : ∑ m ∈ supportedOn Rset (z ^ 4), (m : ℝ)⁻¹ =
        ∑ m ∈ supportedOn Rset (z ^ 4), g m := by
      apply Finset.sum_congr rfl; intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      simp [g, (show m ≠ 0 by omega)]
    have hprod_eq : (∏ p ∈ Rset, (1 - g p)⁻¹) = ∏ p ∈ Rset, (1 - (p : ℝ)⁻¹)⁻¹ := by
      apply Finset.prod_congr rfl; intro p hp
      simp [g, (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.ne_zero]
    rw [hsum_eq]; rw [hprod_eq] at h1
    exact h1.trans (hMz4 z hzM)
  have htermB : ∀ m ∈ supportedOn Rset (z ^ 4),
      (((Finset.Icc 1 (N / m)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ z)).card : ℝ) ≤
        exp 5 * (N : ℝ) * exp (-u) * (m : ℝ)⁻¹ := by
    intro m hm
    have hmI := (Finset.mem_filter.mp hm).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hm_le : m ≤ z ^ 4 := (Finset.mem_Icc.mp hmI).2
    have hmpos : 0 < m := by omega
    have hNz10 : (z : ℝ) ^ 10 ≤ (N : ℝ) := by
      have h1 : 10 * log (z : ℝ) ≤ log (N : ℝ) := by
        have huT : log T = u * log (z : ℝ) := (div_mul_cancel₀ _ hlogz_pos.ne').symm
        nlinarith
      rw [← exp_log hNpos, ← exp_log (by positivity : (0 : ℝ) < (z : ℝ) ^ 10), exp_le_exp, log_pow]
      simpa using h1
    have hNz10_nat : z ^ 10 ≤ N := by exact_mod_cast hNz10
    have hM_ge_z6 : z ^ 6 ≤ N / m := by
      refine (Nat.le_div_iff_mul_le hmpos).mpr ?_
      calc z ^ 6 * m ≤ z ^ 6 * z ^ 4 := Nat.mul_le_mul_left _ hm_le
        _ = z ^ 10 := by rw [← pow_add]
        _ ≤ N := hNz10_nat
    have hM_X0 : X₀ ≤ N / m := by
      have hz_z6 : z ≤ z ^ 6 := by
        calc z = z ^ 1 := (pow_one z).symm
          _ ≤ z ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact (hzX0.trans hz_z6).trans hM_ge_z6
    have hM_le_N : N / m ≤ N := Nat.div_le_self N m
    have hMpos : 0 < N / m := lt_of_lt_of_le (by omega) hM_X0
    have hM_ge_N5 : (N : ℝ) / (z : ℝ) ^ 5 ≤ ((N / m : ℕ) : ℝ) := by
      have h1 : N < (N / m + 1) * m := by
        have := Nat.div_add_mod N m
        have := Nat.mod_lt N hmpos
        nlinarith
      have h2 : (N / m + 1) * m ≤ 2 * (N / m) * z ^ 4 := by
        have : N / m + 1 ≤ 2 * (N / m) := by omega
        calc (N / m + 1) * m ≤ (2 * (N / m)) * m := Nat.mul_le_mul_right m this
          _ ≤ (2 * (N / m)) * z ^ 4 := Nat.mul_le_mul_left _ hm_le
      have h3 : 2 * (N / m) * z ^ 4 ≤ (N / m) * z ^ 5 := by
        have : 2 * z ^ 4 ≤ z ^ 5 := by
          rw [show z ^ 5 = z * z ^ 4 by ring]
          exact Nat.mul_le_mul_right _ (by omega)
        calc 2 * (N / m) * z ^ 4 = (N / m) * (2 * z ^ 4) := by ring
          _ ≤ (N / m) * z ^ 5 := Nat.mul_le_mul_left _ this
      have h4 : (N : ℝ) ≤ ((N / m : ℕ) : ℝ) * (z : ℝ) ^ 5 := by exact_mod_cast (h1.le.trans (h2.trans h3))
      exact (div_le_iff₀ (by positivity)).mpr h4
    have hM_scale : (log ((N / m : ℕ) : ℝ)) ^ (1 + (1 / 4 : ℝ)) ≤ (z : ℝ) := by
      have hlogM_le : log ((N / m : ℕ) : ℝ) ≤ log (N : ℝ) :=
        log_le_log (by exact_mod_cast hMpos) (by exact_mod_cast hM_le_N)
      have hlogM_nn : 0 ≤ log ((N / m : ℕ) : ℝ) :=
        log_nonneg (by exact_mod_cast (show 1 ≤ N / m by omega))
      exact (rpow_le_rpow hlogM_nn hlogM_le (by norm_num)).trans hscaleN
    have huM_ge : u - 5 ≤ log ((N / m : ℕ) : ℝ) / log (z : ℝ) := by
      have hlogM_ge : log (N : ℝ) - 5 * log (z : ℝ) ≤ log ((N / m : ℕ) : ℝ) := by
        have h1 := log_le_log (div_pos hNpos (by positivity)) hM_ge_N5
        rw [log_div hNpos.ne' (by positivity), log_pow] at h1
        simpa using h1
      have h1 : log T - 5 * log (z : ℝ) ≤ log ((N / m : ℕ) : ℝ) := by linarith
      rw [le_div_iff₀ hlogz_pos]
      have huT : u * log (z : ℝ) = log T := div_mul_cancel₀ _ hlogz_pos.ne'
      linarith
    have huM_U0 : U₀ ≤ log ((N / m : ℕ) : ℝ) / log (z : ℝ) := by linarith
    have hcep := (hCEP (N / m) z hM_X0 hz hM_scale huM_U0).2
    have hfilt_eq : @Finset.filter ℕ (fun n : ℕ => ∀ p ∈ n.primeFactors, p ≤ z)
        (fun _ => Classical.propDecidable _) (Finset.Icc 1 (N / m)) =
        (Finset.Icc 1 (N / m)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ z) := by
      ext d; simp only [Finset.mem_filter]
    rw [hfilt_eq] at hcep
    set uM := log ((N / m : ℕ) : ℝ) / log (z : ℝ)
    have huM_big : exp 2 ≤ uM := by
      have he2 : exp 2 < 9 := by
        have : exp 2 = (exp 1) ^ 2 := by rw [← exp_nat_mul]; norm_num
        rw [this]; nlinarith [exp_one_lt_three, exp_pos 1]
      linarith
    have hloguM : 2 ≤ log uM := (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos 2) huM_big)).mpr huM_big
    have hpow_le : uM ^ (-(1 - (1 / 4 : ℝ)) * uM) ≤ exp 5 * exp (-u) := by
      rw [rpow_def_of_pos (lt_of_lt_of_le (exp_pos 2) huM_big), ← exp_add, exp_le_exp]
      nlinarith
    have hM_div : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
    calc (((Finset.Icc 1 (N / m)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ z)).card : ℝ)
        ≤ ((N / m : ℕ) : ℝ) * uM ^ (-(1 - (1 / 4 : ℝ)) * uM) := hcep
      _ ≤ ((N : ℝ) / (m : ℝ)) * (exp 5 * exp (-u)) :=
          mul_le_mul hM_div hpow_le (rpow_nonneg (by linarith [exp_pos 2]) _) (by positivity)
      _ = exp 5 * (N : ℝ) * exp (-u) * (m : ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
  calc (((Finset.Icc 1 N).filter (fun n => (N : ℝ) / (z : ℝ) ^ 4 < (smoothPart z n : ℝ))).card : ℝ)
      ≤ ∑ m ∈ supportedOn Rset (z ^ 4), exp 5 * (N : ℝ) * exp (-u) * (m : ℝ)⁻¹ :=
        hsumB.trans (Finset.sum_le_sum htermB)
    _ = exp 5 * (N : ℝ) * exp (-u) * ∑ m ∈ supportedOn Rset (z ^ 4), (m : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ exp 5 * (N : ℝ) * exp (-u) * C_M := by gcongr
    _ = exp 5 * C_M * (N : ℝ) * exp (-u) := by ring

/-- Unconditional discharge of `SmoothNumberTailInput`. -/
theorem proved_smooth_number_tail_input : SmoothNumberTailInput := by
  obtain ⟨C₁, hC₁, _, _, hM13⟩ := proved_mertens_first_and_third
  obtain ⟨z_M, C_M, hCM, hMz4⟩ := mertens_z4_euler_bound
  obtain ⟨C_S, hCS, hSieve⟩ := sieved_rough_count_le
  obtain ⟨X₀, hX₀16, U₀, hU₀3, hCEP⟩ :=
    Conjectures.Goldbach.CanfieldErdosPomerance1983SmoothNumbersUniform (1 / 4) (by norm_num) (by norm_num)
  let U_cut : ℝ := max 10000 (4 * U₀ + 8)
  let z_cut : ℕ := max 100 (max X₀ z_M)
  let B₀ : ℝ := exp (U_cut / 8)
  let B₁ : ℝ := (3 : ℝ) ^ z_cut
  let B_A : ℝ := (1 + 2 * C_S) * exp (2 * (1 + C₁))
  let B_B1 : ℝ := exp 1 * exp (2 * (1 + C₁))
  let B_B2 : ℝ := exp 5 * C_M
  let B : ℝ := max B₀ (max B₁ (B_A + max B_B1 B_B2))
  have hBpos : 0 < B := lt_of_lt_of_le (exp_pos _) (le_max_left _ _)
  refine ⟨B, hBpos, 1 / 8, by norm_num, ?_⟩
  intro N z T hz hzT hTN
  have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz_pos : 0 < log (z : ℝ) := log_pos (by linarith)
  have hTpos : 0 < T := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  let u : ℝ := log T / log (z : ℝ)
  have harg : -(1 / 8 : ℝ) * log T / log (z : ℝ) = -(u / 8) := by dsimp only [u]; ring
  rw [harg]
  by_cases hu : u ≤ U_cut
  · have hcard_le : (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ) ≤ (N : ℝ) := by
      have h1 : ((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card ≤ N :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast h1
    have hB0 : B₀ ≤ B := le_max_left _ _
    have hexp_ge : 1 ≤ B₀ * exp (-(u / 8)) := by
      dsimp only [B₀]; rw [← exp_add, one_le_exp_iff]; linarith
    calc (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ)
        ≤ (N : ℝ) := hcard_le
      _ ≤ (N : ℝ) * (B₀ * exp (-(u / 8))) := le_mul_of_one_le_right hNpos.le hexp_ge
      _ = B₀ * (N : ℝ) * exp (-(u / 8)) := by ring
      _ ≤ B * (N : ℝ) * exp (-(u / 8)) := by gcongr
  push Not at hu
  have hu10000 : 10000 < u := lt_of_le_of_lt (le_max_left _ _) hu
  have huU0 : 4 * U₀ + 8 < u := lt_of_le_of_lt (le_max_right _ _) hu
  let σ : ℝ := (4 * log (z : ℝ))⁻¹
  have hTσ : T ^ (-σ) = exp (-(u / 4)) := by
    rw [rpow_def_of_pos hTpos]; congr 1; dsimp only [σ, u]; field_simp [hlogz_pos.ne']
  have hexp48 : exp (-(u / 4)) ≤ exp (-(u / 8)) := exp_le_exp.mpr (by linarith)
  by_cases hzc : z ≤ z_cut
  · have hnr := smooth_tail_naive_rankin (N := N) (z := z) (T := T) hz hTpos
    dsimp only at hnr; rw [hTσ] at hnr
    have h23 := (rankin_euler_product_ratio_le hz).1
    have hprod3 : (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤ B₁ := by
      have h1 : (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤ ∏ _p ∈ Nat.primesLE z, (3 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp => inv_nonneg.mpr (by linarith [h23 p hp])) (fun p hp => ?_)
        rw [inv_le_comm₀ (by linarith [h23 p hp]) (by norm_num)]; linarith [h23 p hp]
      rw [Finset.prod_const] at h1
      have hcardz : (Nat.primesLE z).card ≤ z_cut := by
        have hsub : Nat.primesLE z ⊆ Finset.Icc 1 z := fun p hp =>
          Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
        exact ((Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)).trans hzc
      exact h1.trans (pow_le_pow_right₀ (by norm_num) hcardz)
    have hB1 : B₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    calc (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ)
        ≤ (N : ℝ) * exp (-(u / 4)) * (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) := hnr
      _ ≤ (N : ℝ) * exp (-(u / 4)) * B₁ := by gcongr
      _ = B₁ * (N : ℝ) * exp (-(u / 4)) := by ring
      _ ≤ B * (N : ℝ) * exp (-(u / 8)) := by gcongr
  push Not at hzc
  have hz100 : 100 ≤ z := (le_max_left _ _).trans hzc.le
  have hzX0 : X₀ ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hzc.le
  have hzM : max 3 z_M ≤ z := max_le (by omega) (((le_max_right _ _).trans (le_max_right _ _)).trans hzc.le)
  have hlogz4 : 4 < log (z : ℝ) := by
    rw [lt_log_iff_exp_lt (by linarith)]
    have he4 : exp 4 < (81 : ℝ) := by
      have : exp 4 = (exp 1) ^ 4 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      calc (exp 1) ^ 4 < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ exp_one_lt_three (exp_pos 1).le (by norm_num)
        _ = 81 := by norm_num
    have hz100R : (100 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz100
    linarith
  have hratio : (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤ exp (2 * (1 + C₁)) := by
    have hr := (rankin_euler_product_ratio_le hz).2
    have hm1 := (hM13 z (by omega)).1
    have h6 : 6 * σ * ∑ p ∈ Nat.primesLE z, log (p : ℝ) / (p : ℝ) ≤ 2 * (1 + C₁) := by
      dsimp only [σ]
      have h1 : (4 * log (z : ℝ))⁻¹ * (log (z : ℝ) + C₁) ≤ (1 + C₁) / 4 := by
        rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have h2 : 6 * ((4 * log (z : ℝ))⁻¹ * ∑ p ∈ Nat.primesLE z, log (p : ℝ) / (p : ℝ)) ≤
          6 * ((4 * log (z : ℝ))⁻¹ * (log (z : ℝ) + C₁)) := by gcongr
      linarith
    exact hr.trans (exp_le_exp.mpr h6)
  have hsplit : (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n =>
        T < (smoothPart z n : ℝ) ∧ (smoothPart z n : ℝ) ≤ (N : ℝ) / (z : ℝ) ^ 4)).card : ℝ) +
      (((Finset.Icc 1 N).filter (fun n => (N : ℝ) / (z : ℝ) ^ 4 < (smoothPart z n : ℝ))).card : ℝ) := by
    have hsub : (Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ)) ⊆
        (Finset.Icc 1 N).filter (fun n =>
          T < (smoothPart z n : ℝ) ∧ (smoothPart z n : ℝ) ≤ (N : ℝ) / (z : ℝ) ^ 4) ∪
        (Finset.Icc 1 N).filter (fun n => (N : ℝ) / (z : ℝ) ^ 4 < (smoothPart z n : ℝ)) := by
      intro n hn
      obtain ⟨hnI, hT⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_union]
      by_cases hle : (smoothPart z n : ℝ) ≤ (N : ℝ) / (z : ℝ) ^ 4
      · exact Or.inl (Finset.mem_filter.mpr ⟨hnI, hT, hle⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hnI, not_le.mp hle⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hPieceA : (((Finset.Icc 1 N).filter (fun n =>
      T < (smoothPart z n : ℝ) ∧ (smoothPart z n : ℝ) ≤ (N : ℝ) / (z : ℝ) ^ 4)).card : ℝ) ≤
      B_A * (N : ℝ) * exp (-(u / 8)) := by
    have hA := smooth_tail_pieceA hCS hSieve hz100 hTpos hNpos hratio
    exact hA.trans (by dsimp only [B_A, u]; gcongr)
  have hlogN_ge : 40000 ≤ log (N : ℝ) := by
    have hlogN_ge_T : log T ≤ log (N : ℝ) := log_le_log hTpos hTN
    have huT : log T = u * log (z : ℝ) := (div_mul_cancel₀ _ hlogz_pos.ne').symm
    nlinarith
  have hPieceB : (((Finset.Icc 1 N).filter (fun n =>
      (N : ℝ) / (z : ℝ) ^ 4 < (smoothPart z n : ℝ))).card : ℝ) ≤
      max B_B1 B_B2 * (N : ℝ) * exp (-(u / 8)) := by
    by_cases hB1 : (z : ℝ) < (log (N : ℝ)) ^ (5 / 4 : ℝ)
    · have hb1 := smooth_tail_pieceB1 hz100 hTpos hTN hlogN_ge hB1 hratio
      have hBB1 : B_B1 ≤ max B_B1 B_B2 := le_max_left _ _
      exact hb1.trans (by dsimp only [B_B1, u]; gcongr)
    · have hscaleN : (log (N : ℝ)) ^ (1 + (1 / 4 : ℝ)) ≤ (z : ℝ) := by
        rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]; exact not_lt.mp hB1
      have hb2 := smooth_tail_pieceB2 hX₀16 hCM hMz4 hCEP hz100 hzX0 hzM hTpos hTN hu10000 huU0 hscaleN
      have hBB2 : B_B2 ≤ max B_B1 B_B2 := le_max_right _ _
      have hexp18 : exp (-u) ≤ exp (-(u / 8)) := exp_le_exp.mpr (by linarith)
      exact hb2.trans (by dsimp only [B_B2, u]; gcongr)
  have hB2 : B_A + max B_B1 B_B2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  calc (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ)
      ≤ B_A * (N : ℝ) * exp (-(u / 8)) + max B_B1 B_B2 * (N : ℝ) * exp (-(u / 8)) :=
        hsplit.trans (add_le_add hPieceA hPieceB)
    _ = (B_A + max B_B1 B_B2) * (N : ℝ) * exp (-(u / 8)) := by ring
    _ ≤ B * (N : ℝ) * exp (-(u / 8)) := by gcongr

end
end AllScalesEPSElliott
