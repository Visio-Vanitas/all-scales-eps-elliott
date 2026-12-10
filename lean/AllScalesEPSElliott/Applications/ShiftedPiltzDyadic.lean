import AllScalesEPSElliott.Applications.ShiftedPiltzDeletion
import AllScalesEPSElliott.Stage2Elliott.IntervalPhaseDecay
import AllScalesEPSElliott.Community.DischargedInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Dyadic asymptotic for the shifted `k`-fold Piltz divisor equation `d_k(n) = d_k(n + h)` on an
arithmetic progression `n ≡ b [ZMOD l]`, using ONLY the existing 4 Stage 1/Stage 2 interfaces.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-- Auxiliary asymptotic scale inequalities for `shifted_piltz_dyadic` (with `q` opaque). -/
private theorem shifted_piltz_scales (q l h : ℕ) {ctr chigh ch₀ : ℝ}
    (hctr : 0 < ctr) (hchigh : 0 < chigh) (hch₀ : 0 < ch₀) :
    (∀ᶠ N : ℕ in atTop, let v := (log (log (N : ℝ))) ^ (1 / 16 : ℝ)
      1 ≤ exp (ctr * v) / v ^ ((96 * q + 10 : ℕ) : ℝ)) ∧
    (∀ᶠ N : ℕ in atTop, let U := log (log (N : ℝ))
      (U ^ (6 * q + 2) * (exp (U ^ (1 / 4 : ℝ))) ^ 2) * exp (-chigh * sqrt U) ≤ 1 / U ^ (5 / 8 : ℝ)) ∧
    (∀ᶠ N : ℕ in atTop, (h : ℝ) ≤ exp (ch₀ * sqrt (log (log (N : ℝ))))) ∧
    (∀ᶠ N : ℕ in atTop, log (4 * (log (log (N : ℝ))) ^ 2) ≤ (log (log (N : ℝ))) ^ (3 / 8 : ℝ)) ∧
    (∀ᶠ N : ℕ in atTop, (l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * (log (log (N : ℝ))) ^ 2) ^ q ≤ (N : ℝ) ^ (1 / 8 : ℝ)) := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hvt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hut
  refine ⟨((tendsto_exp_mul_div_rpow_atTop (96 * q + 10 : ℕ) ctr hctr).comp hvt).eventually_ge_atTop 1, ?_, ?_, ?_, ?_⟩
  · have h1 := ((tendsto_exp_mul_div_rpow_atTop (12 * q + 10 : ℕ) (chigh / 2) (by linarith)).comp
      (tendsto_sqrt_atTop.comp hut)).eventually_ge_atTop 1
    have h2 : ∀ᶠ U : ℝ in atTop, 2 * U ^ (1 / 4 : ℝ) ≤ (chigh / 2) * sqrt U := by
      have ht : Tendsto (fun U : ℝ => U ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
      filter_upwards [ht.eventually_ge_atTop (4 / chigh), eventually_ge_atTop (1 : ℝ)] with U hU hU1
      have hU0 : 0 < U := by linarith
      have hsq : sqrt U = U ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ) := by rw [sqrt_eq_rpow, ← rpow_add hU0]; norm_num
      rw [hsq]
      have hm := mul_le_mul_of_nonneg_right hU (rpow_nonneg hU0.le (1 / 4 : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ chigh / 2 by positivity)
      have hlhs : (chigh / 2) * (4 / chigh * U ^ (1 / 4 : ℝ)) = 2 * U ^ (1 / 4 : ℝ) := by
        field_simp [hchigh.ne']; ring
      linarith only [hmul2, hlhs]
    filter_upwards [h1, hut.eventually h2, hut.eventually_ge_atTop (1 : ℝ)] with N he1 he2 hU1
    intro U
    change 1 ≤ U at hU1
    change 2 * U ^ (1 / 4 : ℝ) ≤ (chigh / 2) * sqrt U at he2
    have hU0 : 0 < U := by linarith only [hU1]
    have hspos : 0 < sqrt U := sqrt_pos.mpr hU0
    change 1 ≤ exp (chigh / 2 * sqrt U) / (sqrt U) ^ ((12 * q + 10 : ℕ) : ℝ) at he1
    rw [rpow_natCast, le_div_iff₀ (pow_pos hspos _), one_mul] at he1
    have hpow_le : U ^ (6 * q + 2) * U ^ (5 / 8 : ℝ) ≤ (sqrt U) ^ (12 * q + 10) := by
      have hsq2 : (sqrt U) ^ 2 = U := sq_sqrt hU0.le
      have h1' : (sqrt U) ^ (12 * q + 10) = U ^ (6 * q + 5) := by
        rw [show 12 * q + 10 = 2 * (6 * q + 5) by omega, pow_mul, hsq2]
      rw [h1']
      have h58 : U ^ (5 / 8 : ℝ) ≤ U := rpow_le_self_of_one_le hU1 (by norm_num)
      calc U ^ (6 * q + 2) * U ^ (5 / 8 : ℝ) ≤ U ^ (6 * q + 2) * U := mul_le_mul_of_nonneg_left h58 (by positivity)
        _ = U ^ (6 * q + 3) := by rw [← pow_succ]
        _ ≤ U ^ (6 * q + 5) := pow_le_pow_right₀ hU1 (by omega)
    have hex_comb : (exp (U ^ (1 / 4 : ℝ))) ^ 2 * exp (-chigh * sqrt U) ≤ exp (-(chigh / 2) * sqrt U) := by
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]; push_cast; linarith only [he2]
    calc (U ^ (6 * q + 2) * (exp (U ^ (1 / 4 : ℝ))) ^ 2) * exp (-chigh * sqrt U)
        = U ^ (6 * q + 2) * ((exp (U ^ (1 / 4 : ℝ))) ^ 2 * exp (-chigh * sqrt U)) := by ring
      _ ≤ U ^ (6 * q + 2) * exp (-(chigh / 2) * sqrt U) := mul_le_mul_of_nonneg_left hex_comb (by positivity)
      _ ≤ 1 / U ^ (5 / 8 : ℝ) := by
          rw [le_div_iff₀ (rpow_pos_of_pos hU0 _), neg_mul, exp_neg,
            show U ^ (6 * q + 2) * (exp (chigh / 2 * sqrt U))⁻¹ * U ^ (5 / 8 : ℝ) =
              (U ^ (6 * q + 2) * U ^ (5 / 8 : ℝ)) / exp (chigh / 2 * sqrt U) by ring,
            div_le_one (exp_pos _)]
          exact hpow_le.trans he1
  · exact (tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hch₀).mpr (tendsto_sqrt_atTop.comp hut))).eventually_ge_atTop (h : ℝ)
  · have ht : ∀ᶠ U : ℝ in atTop, log (4 * U ^ 2) ≤ U ^ (3 / 8 : ℝ) := by
      filter_upwards [(isLittleO_log_rpow_atTop (r := (3 / 8 : ℝ)) (by norm_num)).bound (show (0 : ℝ) < 1 / 4 by norm_num),
        eventually_ge_atTop (16 : ℝ)] with U hlo hU
      have hU0 : 0 < U := by linarith
      have hUrp : 0 < U ^ (3 / 8 : ℝ) := rpow_pos_of_pos hU0 _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith)), abs_of_pos hUrp] at hlo
      rw [log_mul (by norm_num) (pow_ne_zero 2 hU0.ne'), log_pow]
      have hl4 : log 4 ≤ log U := log_le_log (by norm_num) (by linarith)
      push_cast; linarith only [hlo, hl4, hUrp]
    exact hut.eventually ht
  · have hA : ∀ᶠ x : ℝ in atTop, (l : ℝ) * ((l * h : ℕ) : ℝ) ≤ x ^ (1 / 16 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop _
    have hqpos : (0 : ℝ) < 16 * ((q + 1 : ℕ) : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.succ_pos q))
    have hB' : ∀ᶠ x : ℝ in atTop, (log x) ^ q ≤ x ^ (1 / 16 : ℝ) := by
      filter_upwards [(isLittleO_log_rpow_atTop (r := 1 / (16 * ((q + 1 : ℕ) : ℝ))) (one_div_pos.mpr hqpos)).bound zero_lt_one,
        eventually_ge_atTop (2 : ℝ)] with x hlo hx
      have hx0 : 0 < x := by linarith
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith)), abs_of_pos (rpow_pos_of_pos hx0 _)] at hlo
      calc (log x) ^ q ≤ (x ^ (1 / (16 * ((q + 1 : ℕ) : ℝ)))) ^ q := pow_le_pow_left₀ (log_nonneg (by linarith)) hlo q
        _ = x ^ (1 / (16 * ((q + 1 : ℕ) : ℝ)) * (q : ℝ)) := by rw [← rpow_natCast, ← rpow_mul hx0.le]
        _ ≤ x ^ (1 / 16 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by
            rw [one_div_mul_eq_div, div_le_div_iff₀ hqpos (by norm_num)]; push_cast; linarith)
    filter_upwards [hnat.eventually hA, hnat.eventually hB', hut.eventually_ge_atTop (16 : ℝ), eventually_ge_atTop (16 : ℕ)] with N h1 h2 hU hN
    change 16 ≤ log (log (N : ℝ)) at hU
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hUpos : 0 < log (log (N : ℝ)) := by linarith only [hU]
    have h2U : 2 * (log (log (N : ℝ))) ^ 2 ≤ log (N : ℝ) := by
      have hex := Real.sum_le_exp_of_nonneg hUpos.le 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hex
      rw [exp_log (log_pos hN1)] at hex; nlinarith only [hex, hU]
    have hpow := pow_le_pow_left₀ (by positivity) h2U q
    calc (l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * (log (log (N : ℝ))) ^ 2) ^ q
        ≤ (N : ℝ) ^ (1 / 16 : ℝ) * (log (N : ℝ)) ^ q := mul_le_mul h1 hpow (by positivity) (by positivity)
      _ ≤ (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (N : ℝ) ^ (1 / 8 : ℝ) := by rw [← rpow_add (zero_lt_one.trans hN1)]; norm_num

/-- Total count of valid bad-prime residue classes across all profiles up to `T_Q ≤ 2 U²`. -/
private theorem shifted_piltz_sum_valid {l h q T_Q : ℕ} {U : ℝ} (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hU16' : 16 ≤ U) (hTQ1 : 1 ≤ T_Q) (hTQhi : (T_Q : ℝ) ≤ 2 * U ^ 2) (b : ℤ)
    (hq : (badPrimes l h).card = q) :
    (∑ ac ∈ badProfiles l h T_Q, ((badValidResidues l h b ac.1 ac.2).card : ℝ)) ≤
      ((l : ℝ) * ((l * h : ℕ) : ℝ) * 27 ^ q) * U ^ (6 * q) := by
  have hpt (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) (hac : ac ∈ badProfiles l h T_Q) :
      ((badValidResidues l h b ac.1 ac.2).card : ℝ) ≤ (l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * U ^ 2) ^ q := by
    have h1 : (badValidResidues l h b ac.1 ac.2).card ≤ badProfileMod l h ac.1 ac.2 :=
      (card_le_card (subset_univ _)).trans_eq (by simp)
    have h2 := badProfileMod_le hl hh hac; rw [max_eq_left hTQ1, hq] at h2
    have h3 : ((badValidResidues l h b ac.1 ac.2).card : ℝ) ≤ (l : ℝ) * ((l * h : ℕ) : ℝ) * (T_Q : ℝ) ^ q := by
      exact_mod_cast h1.trans h2
    exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hTQhi q) (by positivity))
  refine (sum_le_sum hpt).trans ?_; rw [sum_const, nsmul_eq_mul]
  have hcard : ((badProfiles l h T_Q).card : ℝ) ≤ (3 * U ^ 2) ^ (2 * q) := by
    have h0 := card_badProfiles_le l h T_Q; rw [hq] at h0
    have h1 : ((badProfiles l h T_Q).card : ℝ) ≤ ((T_Q : ℝ) + 1) ^ (2 * q) := by exact_mod_cast h0
    exact h1.trans (pow_le_pow_left₀ (by positivity) (by nlinarith only [hTQhi, hU16']) _)
  calc ((badProfiles l h T_Q).card : ℝ) * ((l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * U ^ 2) ^ q)
      ≤ (3 * U ^ 2) ^ (2 * q) * ((l : ℝ) * ((l * h : ℕ) : ℝ) * (3 * U ^ 2) ^ q) := by
        gcongr; nlinarith only [hU16']
    _ = (l : ℝ) * ((l * h : ℕ) : ℝ) * (3 * U ^ 2) ^ (3 * q) := by
        rw [show 3 * q = 2 * q + q by omega, pow_add]; ring
    _ = ((l : ℝ) * ((l * h : ℕ) : ℝ) * 27 ^ q) * U ^ (6 * q) := by
        rw [mul_pow, ← pow_mul, show 2 * (3 * q) = 6 * q by omega, pow_mul (3 : ℝ) 3 q]
        norm_num [show (3 : ℝ) ^ 3 = 27 by norm_num]; ring

/-- Single-scale dyadic step for `shifted_piltz_dyadic` (with `q` opaque). -/
private theorem shifted_piltz_dyadic_step
    {η : 𝓢(ℝ, ℂ)} {Kdel Ktr ctr Kper Ksm Bmod Dtail chigh Bhigh : ℝ}
    {k h l q N : ℕ} {b : ℤ}
    (hk : 2 ≤ k) (hh : 1 ≤ h) (hl : 1 ≤ l) (hq : (badPrimes l h).card = q)
    (heven : Function.Even (η : ℝ → ℂ)) (hone : ∀ y : ℝ, |y| ≤ 1 → η y = 1)
    (hoff : ∀ y : ℝ, 2 < |y| → η y = 0)
    (_hKdel : 0 < Kdel) (hKtr : 0 < Ktr) (hKper : 0 ≤ Kper) (hKsm : 0 < Ksm)
    (hBmod : 0 < Bmod) (_hDtail : 0 ≤ Dtail) (hBhigh : 0 < Bhigh)
    (hN16 : 16 ≤ N) (hhN : h ≤ N)
    (hUbig : max ((16 : ℝ) ^ 16) (((l * h : ℕ) : ℝ) + 1) ≤ log (log (N : ℝ)))
    (hR4 : 4 < (log (log (N : ℝ))) ^ (1 / 4 : ℝ))
    (heU : 1 ≤ exp (1 * log (log (N : ℝ))) / (log (log (N : ℝ))) ^ (2 : ℝ))
    (hz2 : 2 ≤ ⌊lowPrimeCutoff (N : ℝ) (log (log (N : ℝ)))⌋₊)
    (he1 : 1 ≤ exp (ctr * (log (log (N : ℝ))) ^ (1 / 16 : ℝ)) /
      ((log (log (N : ℝ))) ^ (1 / 16 : ℝ)) ^ ((96 * q + 10 : ℕ) : ℝ))
    (he2 : ((log (log (N : ℝ))) ^ (6 * q + 2) * (exp ((log (log (N : ℝ))) ^ (1 / 4 : ℝ))) ^ 2) *
      exp (-chigh * sqrt (log (log (N : ℝ)))) ≤ 1 / (log (log (N : ℝ))) ^ (5 / 8 : ℝ))
    (hlog4N : log (4 * (log (log (N : ℝ))) ^ 2) ≤ (log (log (N : ℝ))) ^ (3 / 8 : ℝ))
    (hMN8N : (l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * (log (log (N : ℝ))) ^ 2) ^ q ≤ (N : ℝ) ^ (1 / 8 : ℝ))
    (hdl : let U := log (log (N : ℝ)); let R := U ^ (1 / 4 : ℝ); let w := ⌊U⌋₊; let T_Q := ⌊U ^ 2⌋₊ + 2
      |(((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ piltzDivisor k n = piltzDivisor k (n + h)).card : ℝ) -
        ∑ ac ∈ badProfiles l h T_Q, ((piltzProfileStarts k l h N w b R U ac).card : ℝ)| ≤
      Kdel * N / U ^ (5 / 8 : ℝ))
    (hbandCap : let U := log (log (N : ℝ)); let v := U ^ (1 / 16 : ℝ); let w := ⌊U⌋₊
      let z := ⌊lowPrimeCutoff (N : ℝ) U⌋₊
      ∀ m : ℤ, (primeModelSum .total (fun p : ↥(z.primesLE \ w.primesLE) => (p : ℕ))).real {m} ≤ (Bmod + 1) / v ^ 8)
    (hGsm : let U := log (log (N : ℝ)); let R := U ^ (1 / 4 : ℝ); let w := ⌊U⌋₊
      let z := ⌊lowPrimeCutoff (N : ℝ) U⌋₊
      ∀ m : ℤ, ‖smoothedPointMass (primeModelSum .total (fun p : ↥(z.primesLE \ w.primesLE) => (p : ℕ))) η R m -
        (latticeGaussianMass U m : ℂ)‖ ≤ Ksm * R / U)
    (htail : let U := log (log (N : ℝ)); let R := U ^ (1 / 4 : ℝ); let w := ⌊U⌋₊
      1 - ∑ j ∈ tauRetainedPairs w (exp R) U, smoothPairModelMass w j ≤ Dtail / U ^ (5 / 8 : ℝ))
    (hbud : let U := log (log (N : ℝ)); let w := ⌊U⌋₊; let Q := U ^ (5 / 8 : ℝ)
      0 < w ∧ U ^ (1 / 4 : ℝ) / U ≤ 1 / Q ∧ 2 / (w : ℝ) ≤ 4 / Q)
    (hHF_use : let U := log (log (N : ℝ)); let R := U ^ (1 / 4 : ℝ); let w := ⌊U⌋₊
      ∀ (a : ℝ), 1 / R ≤ |a| → |a| ≤ 1 / 2 → ∀ (M : ℕ) (t : ℤ), 1 ≤ M →
        ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
          (∀ p : ℕ, p.Prime → w < p → f p = additiveChar a 1) →
          ‖∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ t [ZMOD (M : ℤ)] then f n * g (n + h) else 0‖ ≤
            Bhigh * N * exp (-chigh * sqrt U))
    (hper : ∀ {R : ℝ}, 0 < R → ∀ (j : ℤ) (e : ℝ), |e / R| ≤ 1 →
      ‖smoothingKernel η R ((j : ℝ) + e) - smoothingKernel η R j‖ ≤ Kper * |e / R| * latticeEnvelope R j)
    (htr : ∀ {N' z' M' h' : ℕ} {b' : ℤ} {v' : ℝ},
      1 < (N' : ℝ) → 16 ≤ v' → v' ≤ log N' / 8 → 2 ≤ z' → (z' : ℝ) ≤ (N' : ℝ) ^ (1 / v' ^ 2 : ℝ) →
      1 ≤ M' → (M' : ℝ) ≤ (N' : ℝ) ^ (1 / 8 : ℝ) → 1 ≤ h' → h' ≤ N' →
      ∀ (F : (shiftedPrimes z' M' h' → ℤ) → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖F x‖ ≤ B) →
        ‖(∑ n ∈ (Ico N' (2 * N')).filter fun n : ℕ => (n : ℤ) ≡ b' [ZMOD (M' : ℤ)],
            F (shiftedSmoothState z' M' h' (shiftedSmoothPair z' M' h' n))) -
          ((N' : ℂ) / (M' : ℂ)) * (∫ x, F x ∂independentJumpLaw .total (fun p : shiftedPrimes z' M' h' => (p : ℕ)))‖ ≤
          B * Ktr * N' * exp (-ctr * v')) :
    let U := log (log (N : ℝ))
    let Bη := (SchwartzMap.seminorm ℝ 0 0) (𝓕 η)
    let Mη := 1 + SchwartzMap.seminorm ℝ 0 0 η
    let Cprof : ℝ := (l : ℝ) * ((l * h : ℕ) : ℝ) * 27 ^ q
    let Csh : ℝ := 2 * ((k - 1 : ℕ) : ℝ) * ((q : ℝ) + 1)
    let Ctot : ℝ := Kdel + Mη * Cprof * Bhigh + Cprof * (Bη * Ktr + 4 * Kper * Ktr) +
      16 * Kper * (Bmod + 1) + (Ksm + Csh + Dtail + 4) / l + 4 * (q : ℝ) + 1
    |(((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ piltzDivisor k n = piltzDivisor k (n + h)).card : ℝ) / N -
      (cPiltzShiftAP k h l b / l) * latticeGaussianMass U 0| ≤ Ctot / U ^ (5 / 8 : ℝ) := by
  intro U Bη Mη Cprof Csh Ctot
  have hBη : 0 ≤ Bη := apply_nonneg _ _
  have hMη : 0 ≤ Mη := add_nonneg zero_le_one (apply_nonneg _ _)
  have hCprof : 0 < Cprof := by
    dsimp only [Cprof]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hl) (Nat.cast_pos.mpr (Nat.mul_pos hl hh))) (pow_pos (by norm_num) q)
  let R := U ^ (1 / 4 : ℝ); let v := U ^ (1 / 16 : ℝ); let w := ⌊U⌋₊
  let Z := lowPrimeCutoff N U; let z := ⌊Z⌋₊; let T_Q := ⌊U ^ 2⌋₊ + 2
  have hU16 : (16 : ℝ) ^ 16 ≤ U := (le_max_left ..).trans hUbig
  have hU16' : (16 : ℝ) ≤ U := le_trans (by norm_num) hU16
  have hUpos : 0 < U := by linarith only [hU16']
  have hv0 : 0 < v := rpow_pos_of_pos hUpos _
  have hv16 : 16 ≤ v := by
    have : (16 : ℝ) = ((16 : ℝ) ^ 16) ^ (1 / 16 : ℝ) := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    rw [this]; exact rpow_le_rpow (by positivity) hU16 (by norm_num)
  have hvpow (n : ℕ) : v ^ n = U ^ ((1 / 16 : ℝ) * n) := (rpow_mul_natCast hUpos.le _ _).symm
  have hU16p : U = v ^ 16 := by simpa using (hvpow 16).symm
  have hR4p : R = v ^ 4 := by dsimp [R]; rw [hvpow]; norm_num
  have h58 : U ^ (5 / 8 : ℝ) = v ^ 10 := by convert (hvpow 10).symm using 2; norm_num
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hwlh : l * h ≤ w := Nat.le_floor (by have h1 := (le_max_right ((16 : ℝ) ^ 16) (((l * h : ℕ) : ℝ) + 1)).trans hUbig; linarith only [h1])
  have hwle : (w : ℝ) ≤ U := Nat.floor_le hUpos.le
  have hTQ1 : 1 ≤ T_Q := by omega
  have hTQ2 : 2 ≤ T_Q := by omega
  have hTQlo : U ^ 2 ≤ (T_Q : ℝ) := by have := Nat.lt_floor_add_one (U ^ 2); push_cast [T_Q]; linarith
  have hTQhi : (T_Q : ℝ) ≤ 2 * U ^ 2 := by have := Nat.floor_le (sq_nonneg U); push_cast [T_Q]; nlinarith only [this, hU16']
  have hvN8 : v ≤ log N / 8 := by
    have hUlog : U ≤ log N := log_le_self (log_pos hN1).le
    have : 8 * v ≤ v ^ 16 := by
      have hv15 : 8 ≤ v ^ 15 := le_trans (by norm_num : (8 : ℝ) ≤ 16 ^ 15) (pow_le_pow_left₀ (by norm_num) hv16 15)
      nlinarith only [hv15, hv0, show v ^ 16 = v ^ 15 * v by ring]
    linarith only [hUlog, hU16p, this]
  have hZpos : 0 < Z := rpow_pos_of_pos hN0 _
  have hZeq : Z = (N : ℝ) ^ (1 / v ^ 2 : ℝ) := by
    dsimp only [Z, lowPrimeCutoff, v]; congr 1
    rw [← rpow_mul_natCast hUpos.le, show (1 / 16 : ℝ) * (2 : ℕ) = (8⁻¹ : ℝ) by norm_num, rpow_neg hUpos.le, ← one_div]; norm_num
  have hzle : (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) := (Nat.floor_le hZpos.le).trans_eq hZeq
  have hwz : w ≤ z := by
    apply Nat.le_floor; apply hwle.trans
    have hLOG : log (N : ℝ) = exp U := (exp_log (log_pos hN1)).symm
    rw [one_mul, rpow_ofNat, le_div_iff₀ (sq_pos_of_pos hUpos), one_mul] at heU
    have hv2 : v ^ 2 ≤ U := by rw [hvpow]; simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith only [hU16']) (by norm_num : (1 / 16 * (2 : ℕ) : ℝ) ≤ 1)
    rw [hZeq, ← log_le_log_iff hUpos (rpow_pos_of_pos hN0 _),
      log_rpow hN0, one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hv0), hLOG]
    exact (mul_le_mul (log_le_self hUpos.le) hv2 (sq_nonneg _) hUpos.le).trans (by simpa only [pow_two] using heU)
  have hz2' : 2 ≤ z := hz2
  have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogN : log N ≤ 2 * v ^ 2 * log z := by
    have hzz : Z ≤ (z : ℝ) ^ 2 := by
      have h' := Nat.lt_floor_add_one Z; have hz' : (2 : ℝ) ≤ z := by exact_mod_cast hz2
      nlinarith only [h', hz', sq_nonneg ((z : ℝ) - 2)]
    have hl' := log_le_log hZpos hzz
    rw [log_pow, hZeq, log_rpow hN0] at hl'
    norm_num only [Nat.cast_ofNat] at hl'
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hv0)] at hl'; linarith only [hl']
  have hε_le : log (3 * N) / (log z * R) ≤ 4 / v ^ 2 := by
    have h3 : log 3 ≤ log N := log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ N by omega))
    rw [log_mul (by norm_num) hN0.ne', hR4p, div_le_div_iff₀ (mul_pos hlogz (pow_pos hv0 4)) (sq_pos_of_pos hv0)]
    nlinarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg v), mul_le_mul_of_nonneg_right hlogN (sq_nonneg v)]
  have hε1 : 4 / v ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hv0)).mpr (by nlinarith only [hv16])
  have hsum_R_U := shifted_piltz_sum_valid hl hh hU16' hTQ1 hTQhi b hq
  have hsum_R_v : (∑ ac ∈ badProfiles l h T_Q, ((badValidResidues l h b ac.1 ac.2).card : ℝ)) ≤ Cprof * v ^ (96 * q) := by
    refine hsum_R_U.trans_eq ?_; rw [hU16p, ← pow_mul, show 16 * (6 * q) = 96 * q by omega]
  have he1' : v ^ (96 * q) * exp (-ctr * v) ≤ 1 / U ^ (5 / 8 : ℝ) := by
    rw [rpow_natCast, le_div_iff₀ (pow_pos hv0 _), one_mul] at he1
    rw [h58, neg_mul, exp_neg, le_div_iff₀ (pow_pos hv0 10),
      show v ^ (96 * q) * (exp (ctr * v))⁻¹ * v ^ 10 = v ^ (96 * q + 10) / exp (ctr * v) by rw [pow_add]; ring,
      div_le_one (exp_pos _)]
    exact he1
  let band := z.primesLE \ w.primesLE
  let Mband := primeModelSum .total (fun p : band => (p : ℕ))
  let E := Bhigh * N * exp (-chigh * sqrt U)
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  -- 1. Sum high-frequency unsmoothing across profiles
  have hunsm_all : ‖(∑ ac ∈ badProfiles l h T_Q, ((piltzProfileStarts k l h N w b R U ac).card : ℂ)) -
      (∑ ac ∈ badProfiles l h T_Q, ∑ n ∈ (Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n),
        goodClassTest w l h (piltzGoodRetained k l h w (exp R) U ac)
          (fun j m => smoothingKernel η R ((m : ℝ) - piltzGoodShift k l h ac j)) n (tauRoughDiffShift w h n))‖ ≤
      Mη * Cprof * Bhigh * N / U ^ (5 / 8 : ℝ) := by
    rw [← sum_sub_distrib]; refine (norm_sum_le ..).trans ?_
    have hpt (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) (_hac : ac ∈ badProfiles l h T_Q) :=
      shifted_piltz_profile_unsmoothing (k := k) (b := b) (H := U) heven hone hoff (by omega) hl hh hR4 hE0 ac hHF_use
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum, ← sum_mul]
    have hnn : 0 ≤ (exp R) ^ 2 * U ^ 2 * E := by positivity
    calc Mη * ((∑ ac ∈ badProfiles l h T_Q, ((badValidResidues l h b ac.1 ac.2).card : ℝ)) * ((exp R) ^ 2 * U ^ 2 * E))
        ≤ Mη * ((Cprof * U ^ (6 * q)) * ((exp R) ^ 2 * U ^ 2 * E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_R_U hnn) hMη
      _ = Mη * Cprof * Bhigh * N * ((U ^ (6 * q + 2) * (exp R) ^ 2) * exp (-chigh * sqrt U)) := by
          dsimp only [E]; rw [pow_add]; ring
      _ ≤ Mη * Cprof * Bhigh * N * (1 / U ^ (5 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left he2 (mul_nonneg (mul_nonneg (mul_nonneg hMη hCprof.le) hBhigh.le) hN0.le)
      _ = Mη * Cprof * Bhigh * N / U ^ (5 / 8 : ℝ) := by ring
  -- 2. Sum per-profile low-frequency transfer across profiles
  have htr_all : ‖(∑ ac ∈ badProfiles l h T_Q, ∑ n ∈ (Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n),
        goodClassTest w l h (piltzGoodRetained k l h w (exp R) U ac)
          (fun j m => smoothingKernel η R ((m : ℝ) - piltzGoodShift k l h ac j)) n (tauRoughDiffShift w h n)) -
      (∑ ac ∈ badProfiles l h T_Q, ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) *
        ∑ j ∈ piltzGoodRetained k l h w (exp R) U ac,
          (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j))‖ ≤
      (Cprof * (Bη * Ktr + 4 * Kper * Ktr) + 16 * Kper * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) := by
    rw [← sum_sub_distrib]; refine (norm_sum_le ..).trans ?_
    have hpt (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) (hac : ac ∈ badProfiles l h T_Q) :=
      shifted_piltz_profile_transfer (k := k) (η := η) (b := b) hKtr.le hKper hBmod hN1 hU16' hv16 hR4 hU16p h58
        hvN8 hz2 hzle hl hh hhN hwlh hwz hTQ1 hTQhi (hq.symm ▸ hMN8N) hε_le hε1 hper htr hbandCap hac
    refine (sum_le_sum hpt).trans ?_; rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
    have hK_nn : 0 ≤ Bη * Ktr + 4 * Kper * Ktr := add_nonneg (mul_nonneg hBη hKtr.le) (by positivity)
    have h1 : (∑ ac ∈ badProfiles l h T_Q, ((badValidResidues l h b ac.1 ac.2).card : ℝ)) *
        (Bη * Ktr + 4 * Kper * Ktr) * N * exp (-ctr * v) ≤
        Cprof * (Bη * Ktr + 4 * Kper * Ktr) * N / U ^ (5 / 8 : ℝ) := by
      calc _ ≤ (Cprof * v ^ (96 * q)) * (Bη * Ktr + 4 * Kper * Ktr) * N * exp (-ctr * v) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_R_v hK_nn) hN0.le) (exp_pos _).le
        _ = Cprof * (Bη * Ktr + 4 * Kper * Ktr) * N * (v ^ (96 * q) * exp (-ctr * v)) := by ring
        _ ≤ Cprof * (Bη * Ktr + 4 * Kper * Ktr) * N * (1 / U ^ (5 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left he1' (mul_nonneg (mul_nonneg hCprof.le hK_nn) hN0.le)
        _ = _ := by ring
    have hw_le : ∑ ac ∈ badProfiles l h T_Q, badProfileWeight l h b ac.1 ac.2 ≤ 1 :=
      (by linarith only [(sum_badProfileWeight_bounds hl hh hTQ1 b).1] : _ ≤ (1 : ℝ) / l).trans
        (div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity))
    have h2 : (∑ ac ∈ badProfiles l h T_Q, badProfileWeight l h b ac.1 ac.2) * (16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ)) ≤
        16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ) := mul_le_of_le_one_left (by positivity) hw_le
    linarith only [h1, h2, show (Cprof * (Bη * Ktr + 4 * Kper * Ktr) + 16 * Kper * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) =
      Cprof * (Bη * Ktr + 4 * Kper * Ktr) * N / U ^ (5 / 8 : ℝ) + 16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ) by ring]
  -- 3. Main-term comparison
  have hmain := shifted_piltz_main_err (k := k) (η := η) (b := b) hk hl hh hbud.1 hTQ1 hTQ2 hKsm.le hN0 hU16'
    hTQlo hTQhi hlog4N hbud.2.1 hbud.2.2 htail hGsm
  dsimp only at hmain; rw [hq] at hmain
  -- 4. Combine deletion + unsmoothing + transfer + main term
  have hco := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hunsm_all ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add htr_all hmain)))
  have hsum_cast : (∑ ac ∈ badProfiles l h T_Q, ((piltzProfileStarts k l h N w b R U ac).card : ℂ)) =
      (((∑ ac ∈ badProfiles l h T_Q, ((piltzProfileStarts k l h N w b R U ac).card : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  have hmain_cast : ((N : ℂ) / (l : ℂ) * ((cPiltzShiftAP k h l b * latticeGaussianMass U 0 : ℝ) : ℂ)) =
      ((((N : ℝ) / (l : ℝ)) * (cPiltzShiftAP k h l b * latticeGaussianMass U 0) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsum_cast, hmain_cast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hco
  have habs := (abs_sub_le _ _ _).trans (add_le_add hdl hco)
  rw [show (((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ piltzDivisor k n = piltzDivisor k (n + h)).card : ℝ) / N -
      (cPiltzShiftAP k h l b / l) * latticeGaussianMass U 0 =
      ((((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ piltzDivisor k n = piltzDivisor k (n + h)).card : ℝ) -
        ((N : ℝ) / l) * (cPiltzShiftAP k h l b * latticeGaussianMass U 0)) / N by field_simp [hN0.ne'],
    abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  have hN58 : 0 ≤ (N : ℝ) / U ^ (5 / 8 : ℝ) := by positivity
  have hrhs : Ctot / U ^ (5 / 8 : ℝ) * N =
      Kdel * N / U ^ (5 / 8 : ℝ) + Mη * Cprof * Bhigh * N / U ^ (5 / 8 : ℝ) +
      (Cprof * (Bη * Ktr + 4 * Kper * Ktr) + 16 * Kper * (Bmod + 1)) * N / U ^ (5 / 8 : ℝ) +
      (((N : ℝ) / l) * ((Ksm + Csh + Dtail + 4) / U ^ (5 / 8 : ℝ)) + 4 * (q : ℝ) * N / U ^ (5 / 8 : ℝ)) +
      (N : ℝ) / U ^ (5 / 8 : ℝ) := by dsimp only [Ctot]; ring
  linarith only [habs, hrhs, hN58]

/-- Dyadic asymptotic for `d_k(n) = d_k(n + h)` on `n ∈ [N, 2N), n ≡ b [ZMOD l]`. -/
theorem shifted_piltz_dyadic (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) {k h l : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h) (hl : 1 ≤ l) (b : ℤ) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N)
      |(((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ piltzDivisor k n = piltzDivisor k (n + h)).card : ℝ) / N -
        (cPiltzShiftAP k h l b / l) * latticeGaussianMass U 0| ≤ C / U ^ (5 / 8 : ℝ) := by
  have hM := proved_mertens_input
  have hF := proved_fundamental_sieve_input
  have hT := proved_smooth_number_tail_input
  obtain ⟨η, heven, hone, hoff, _⟩ := exists_eps_cutoff
  obtain ⟨Kdel, hKdel, hdel⟩ := shifted_piltz_deletion hk hh hl b hM hT
  obtain ⟨Ktr, hKtr, ctr, hctr, htr⟩ := shiftedPair_dyadic_test_transfer hF hT
  obtain ⟨Kper, hKper, hper⟩ := smoothingKernel_perturb η
  obtain ⟨Ksm, hKsm, Hsm⟩ := smoothed_independent_band hM η (hone 0 (by norm_num)) hoff
  obtain ⟨Bmod, hBmod, Hmod⟩ := independent_band_local_limit hM
  obtain ⟨Dtail, hDtail, Htail⟩ := tau_retained_model_moment_at_scale hθ hM
  obtain ⟨chigh, hchigh, ch₀, hch₀, Bhigh, hBhigh, hHF⟩ := dyadic_high_frequency_symmetric hθ hV hMRT h007
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (badPrimes l h).card = q := ⟨_, rfl⟩
  let Bη := (SchwartzMap.seminorm ℝ 0 0) (𝓕 η)
  let Mη := 1 + SchwartzMap.seminorm ℝ 0 0 η
  have hBη : 0 ≤ Bη := apply_nonneg _ _
  have hMη : 0 ≤ Mη := add_nonneg zero_le_one (apply_nonneg _ _)
  let Cprof : ℝ := (l : ℝ) * ((l * h : ℕ) : ℝ) * 27 ^ q
  have hCprof : 0 < Cprof := by
    dsimp only [Cprof]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hl) (Nat.cast_pos.mpr (Nat.mul_pos hl hh))) (pow_pos (by norm_num) q)
  let Csh : ℝ := 2 * ((k - 1 : ℕ) : ℝ) * ((q : ℝ) + 1)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hCsh0 : 0 ≤ Csh := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by linarith only [hq0])
  let Ctot : ℝ := Kdel + Mη * Cprof * Bhigh + Cprof * (Bη * Ktr + 4 * Kper * Ktr) + 16 * Kper * (Bmod + 1) +
    (Ksm + Csh + Dtail + 4) / l + 4 * (q : ℝ) + 1
  have hCtot_pos : 0 < Ctot := by
    have h1 : 0 ≤ Mη * Cprof * Bhigh := mul_nonneg (mul_nonneg hMη hCprof.le) hBhigh.le
    have h2 : 0 ≤ Cprof * (Bη * Ktr + 4 * Kper * Ktr) := mul_nonneg hCprof.le (add_nonneg (mul_nonneg hBη hKtr.le) (by positivity))
    have h3 : 0 ≤ 16 * Kper * (Bmod + 1) := by positivity
    have h4 : 0 ≤ (Ksm + Csh + Dtail + 4) / l := div_nonneg (by linarith only [hKsm, hCsh0, hDtail]) (Nat.cast_nonneg l)
    dsimp only [Ctot]; linarith only [hKdel, h1, h2, h3, h4, hq0]
  refine ⟨Ctot, hCtot_pos, ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  obtain ⟨hexp1, hexp2, hh_exp, hlog4, hMN8⟩ := shifted_piltz_scales q l h hctr hchigh hch₀
  filter_upwards [hdel, hnat.eventually Hsm, hnat.eventually Hmod, hut.eventually Htail,
    hut.eventually tau_class_budget_scales, hHF, hh_exp, hexp1, hexp2, hlog4, hMN8,
    lowPrimeZ_tendsto_atTop.eventually_ge_atTop 2,
    hut.eventually_ge_atTop (max (16 ^ 16 : ℝ) ((l * h : ℕ) + 1 : ℝ)),
    eventually_ge_atTop (max 16 h),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hut).eventually_gt_atTop 4,
    hut.eventually ((tendsto_exp_mul_div_rpow_atTop 2 1 one_pos).eventually_ge_atTop 1)]
    with N hdl hsm hmod htail hbud hhf hhb he1 he2 hlog4N hMN8N hz2 hUbig hNh hR4 heU
  intro U
  change max ((16 : ℝ) ^ 16) (((l * h : ℕ) : ℝ) + 1) ≤ U at hUbig
  change 4 < U ^ (1 / 4 : ℝ) at hR4
  change 1 ≤ exp (1 * U) / U ^ (2 : ℝ) at heU
  have hU16' : (16 : ℝ) ≤ U := le_trans (by norm_num) ((le_max_left ..).trans hUbig)
  have hUpos : 0 < U := by linarith only [hU16']
  have hN16 : 16 ≤ N := (le_max_left 16 h).trans hNh
  have hhN : h ≤ N := (le_max_right 16 h).trans hNh
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hx : sqrt (N : ℝ) / 2 ≤ N := by nlinarith only [hN1, sq_sqrt hN0.le, sq_nonneg (sqrt (N : ℝ) - 1)]
  let v := U ^ (1 / 16 : ℝ); let w := ⌊U⌋₊; let Z := lowPrimeCutoff N U; let z := ⌊Z⌋₊
  have hv0 : 0 < v := rpow_pos_of_pos hUpos _
  have hv16 : 16 ≤ v := by
    have : (16 : ℝ) = ((16 : ℝ) ^ 16) ^ (1 / 16 : ℝ) := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    rw [this]; exact rpow_le_rpow (by positivity) ((le_max_left ..).trans hUbig) (by norm_num)
  have hvpow (n : ℕ) : v ^ n = U ^ ((1 / 16 : ℝ) * n) := (rpow_mul_natCast hUpos.le _ _).symm
  have hU16p : U = v ^ 16 := by simpa using (hvpow 16).symm
  have hroot : sqrt U = v ^ 8 := by rw [sqrt_eq_rpow, hvpow]; norm_num
  have hwle : (w : ℝ) ≤ U := Nat.floor_le hUpos.le
  have hbandEq : modelPrimeBand w Z = z.primesLE \ w.primesLE := by simp [modelPrimeBand, primesTo, z]
  have hbandCap (m : ℤ) : (primeModelSum .total (fun p : ↥(z.primesLE \ w.primesLE) => (p : ℕ))).real {m} ≤ (Bmod + 1) / v ^ 8 := by
    have HH := hmod N hx le_rfl w hwle .total m
    change |(primeModelSum .total (fun p : modelPrimeBand w Z => (p : ℕ))).real {m} - _| ≤ Bmod / U at HH
    rw [hbandEq] at HH
    have hE : exp (-((m : ℝ) ^ 2) / (4 * U)) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hπ : 1 ≤ 2 * sqrt π := by nlinarith [sq_sqrt pi_nonneg, sqrt_nonneg π, pi_gt_three]
    have hg : exp (-((m : ℝ) ^ 2) / (4 * U)) / (2 * sqrt (π * U)) ≤ 1 / v ^ 8 := by
      rw [sqrt_mul pi_nonneg, hroot, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hE (pow_nonneg hv0.le 8), mul_le_mul_of_nonneg_right hπ (pow_nonneg hv0.le 8)]
    have hB' : Bmod / U ≤ Bmod / v ^ 8 := by
      rw [hU16p]; exact div_le_div_of_nonneg_left hBmod.le (pow_pos hv0 8) (pow_le_pow_right₀ (by linarith only [hv16]) (by decide))
    linarith only [(abs_le.mp HH).2, hg, hB', show (Bmod + 1) / v ^ 8 = Bmod / v ^ 8 + 1 / v ^ 8 by ring]
  have hGsm (m : ℤ) : ‖smoothedPointMass (primeModelSum .total (fun p : ↥(z.primesLE \ w.primesLE) => (p : ℕ))) η (U ^ (1 / 4 : ℝ)) m -
      (latticeGaussianMass U m : ℂ)‖ ≤ Ksm * (U ^ (1 / 4 : ℝ)) / U := by
    have := (hsm N hx le_rfl w hwle .total m).1; rwa [hbandEq] at this
  have hz2_nat : 2 ≤ ⌊lowPrimeCutoff (N : ℝ) (log (log (N : ℝ)))⌋₊ := by
    have hZeq' : lowPrimeCutoff (N : ℝ) U = (N : ℝ) ^ (1 / v ^ 2 : ℝ) := by
      dsimp only [lowPrimeCutoff, v]; rw [← rpow_mul_natCast hUpos.le, show (1 / 16 : ℝ) * (2 : ℕ) = (8⁻¹ : ℝ) by norm_num, rpow_neg hUpos.le, ← one_div]; norm_num
    exact_mod_cast (show (2 : ℝ) ≤ (⌊lowPrimeCutoff (N : ℝ) U⌋₊ : ℝ) by rw [hZeq']; exact hz2)
  exact shifted_piltz_dyadic_step hk hh hl hq heven hone hoff hKdel hKtr hKper hKsm hBmod hDtail.le hBhigh
    hN16 hhN hUbig hR4 heU hz2_nat he1 he2 hlog4N hMN8N hdl hbandCap hGsm htail
    ⟨hbud.1, hbud.2.2.2.1, hbud.2.2.2.2.2⟩
    (fun a ha ha' M t hM f g hf hg hfp => (hhf h hh hhb a ha ha' M t hM f g hf hg).1 hfp) hper htr

end
end AllScalesEPSElliott
