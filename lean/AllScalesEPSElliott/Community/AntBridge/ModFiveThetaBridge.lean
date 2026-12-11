import AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import AllScalesEPSElliott.Community.HarvestGlue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Unconditional Pure-Mathlib Discharge of `ModFiveThetaInput` (`L-erdos-eps-mod-five-theta`)

Discharges `AllScalesEPSElliott.Community.CommunityModFiveThetaStmt` (and hence
`AllScalesEPSElliott.ModFiveThetaInput`) unconditionally from `AnalyticNumberTheory-Lean`'s
`AnalyticNumberTheory.PrimeDistribution.siegelWalfisz` + `siegelWalfisz_thetaAP`,
with zero unfinished proofs, zero custom axioms, and zero GRH.
-/

namespace AllScalesEPSElliott.AntBridge

open Filter Real Finset
open AnalyticNumberTheory.PrimeDistribution

noncomputable section

private lemma primesLE_filter_mod5_eq_one (N : ℕ) :
    (Nat.primesLE N).filter (fun p : ℕ => decide (p % 5 = 1) = true) =
      (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD 5]) := by
  rw [Nat.primesLE_eq_filter_Icc_one, Finset.filter_filter]
  ext p
  simp only [Finset.mem_filter, decide_eq_true_eq]
  simp only [Nat.ModEq]

private lemma primesLE_filter_mod5_ne_one_eq_union {N : ℕ} (hN : 5 ≤ N) :
    (Nat.primesLE N).filter (fun p : ℕ => decide (p % 5 = 1) = false) =
      (({5} ∪ (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ p ≡ 2 [MOD 5])) ∪
        (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ p ≡ 3 [MOD 5])) ∪
        (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ p ≡ 4 [MOD 5]) := by
  rw [Nat.primesLE_eq_filter_Icc_one, Finset.filter_filter]
  ext p
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc,
    decide_eq_false_iff_not]
  simp only [Nat.ModEq]
  constructor
  · rintro ⟨⟨hp1, hpN⟩, hpr, hne1⟩
    have hlt : p % 5 < 5 := Nat.mod_lt p (by decide)
    rcases (show p % 5 = 0 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 by omega) with h0 | h2 | h3 | h4
    · left; left; left
      have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hpr).mp hdvd).symm
    · left; left; right; exact ⟨⟨hp1, hpN⟩, hpr, by simpa using h2⟩
    · left; right; exact ⟨⟨hp1, hpN⟩, hpr, by simpa using h3⟩
    · right; exact ⟨⟨hp1, hpN⟩, hpr, by simpa using h4⟩
  · rintro (((rfl | ⟨hIcc, hpr, h2⟩) | ⟨hIcc, hpr, h3⟩) | ⟨hIcc, hpr, h4⟩)
    · refine ⟨⟨by omega, hN⟩, Nat.prime_five, by decide⟩
    · refine ⟨hIcc, hpr, by norm_num at h2; omega⟩
    · refine ⟨hIcc, hpr, by norm_num at h3; omega⟩
    · refine ⟨hIcc, hpr, by norm_num at h4; omega⟩

private lemma sum_filter_eq_thetaAP (x : ℝ) (q a : ℕ) :
    Finset.sum ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD q]))
        (fun p : ℕ => Real.log (p : ℝ)) = thetaAP x q a := by
  unfold thetaAP
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter]

private lemma sum_mod5_ne_one_eq {x : ℝ} (hx : 5 ≤ x) :
    Finset.sum ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => decide (p % 5 = 1) = false))
        (fun p : ℕ => Real.log (p : ℝ)) =
      Real.log 5 + thetaAP x 5 2 + thetaAP x 5 3 + thetaAP x 5 4 := by
  have hN : 5 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  rw [primesLE_filter_mod5_ne_one_eq_union hN]
  have hd1 : Disjoint ({5} : Finset ℕ)
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ 2 [MOD 5])) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    simp only [Nat.ModEq]
    norm_num
  have hd2 : Disjoint
      ({5} ∪ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ 2 [MOD 5]))
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ 3 [MOD 5])) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hp1 hp2
    simp only [Nat.ModEq] at hp1 hp2
    norm_num at hp1 hp2
    rcases hp1 with rfl | ⟨_, _, h2⟩ <;> omega
  have hd3 : Disjoint
      (({5} ∪ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ 2 [MOD 5])) ∪
        (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ 3 [MOD 5]))
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ 4 [MOD 5])) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hp1 hp2
    simp only [Nat.ModEq] at hp1 hp2
    norm_num at hp1 hp2
    rcases hp1 with ((rfl | ⟨_, _, h2⟩) | ⟨_, _, h3⟩) <;> omega
  rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
    sum_filter_eq_thetaAP, sum_filter_eq_thetaAP, sum_filter_eq_thetaAP]
  simp only [Nat.cast_ofNat]

private lemma log_five_le_mul_exp {x c' : ℝ} (hx : Real.exp 5 ≤ x) (hc' : c' ≤ 1 / 4) :
    Real.log 5 ≤ x * Real.exp (-c' * Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := (Real.exp_pos 5).trans_le hx
  have hlogx : 5 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hsqrt_ge : 2 ≤ Real.sqrt (Real.log x) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hsq : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt (by linarith)
  have hmul : c' * Real.sqrt (Real.log x) ≤ Real.log x / 2 := by
    have h1 : (1 / 4 : ℝ) * Real.sqrt (Real.log x) ≤ Real.log x / 2 := by
      nlinarith only [hsqrt_ge, hsq]
    nlinarith only [hc', h1, Real.sqrt_nonneg (Real.log x)]
  have hlog5 : Real.log 5 ≤ 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  calc Real.log 5 ≤ 4 := hlog5
    _ ≤ Real.exp 2 := hexp2
    _ ≤ Real.exp (Real.log x - c' * Real.sqrt (Real.log x)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = x * Real.exp (-c' * Real.sqrt (Real.log x)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx0, neg_mul]

/-- Unconditional pure-Mathlib proof of `CommunityModFiveThetaStmt` (`L-erdos-eps-mod-five-theta`). -/
theorem communityModFiveThetaStmt_proved : Community.CommunityModFiveThetaStmt := by
  obtain ⟨C, hC, c, hc, hsw⟩ := siegelWalfisz_thetaAP siegelWalfisz 1 (by norm_num)
  let c' : ℝ := min c (1 / 4)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hc'_le_c : c' ≤ c := min_le_left _ _
  have hc'_le_q : c' ≤ 1 / 4 := min_le_right _ _
  refine ⟨c', hc', 3 * C + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 5)] with x hx
  have hx0 : 0 < x := (Real.exp_pos 5).trans_le hx
  have hexp5 : (5 : ℝ) ≤ Real.exp 5 := by
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
      nlinarith [h2, Real.exp_one_gt_d9]
    linarith [h3, Real.exp_le_exp.mpr (by norm_num : (3 : ℝ) ≤ 5)]
  have hx5 : 5 ≤ x := hexp5.trans hx
  have hx2 : 2 ≤ x := by linarith
  have hlogx : 5 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hq5 : ((5 : ℕ) : ℝ) ≤ Real.log x ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact_mod_cast hlogx
  have htot5 : ((5 : ℕ).totient : ℝ) = 4 := by norm_num [show Nat.totient 5 = 4 by decide]
  have hexp_mono : Real.exp (-c * Real.sqrt (Real.log x)) ≤
      Real.exp (-c' * Real.sqrt (Real.log x)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hc'_le_c, Real.sqrt_nonneg (Real.log x)]
  have hbound : ∀ a : ℕ, a.Coprime 5 →
      |thetaAP x 5 a - x / 4| ≤ C * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by
    intro a ha
    have h := hsw x 5 a hx2 (by decide) hq5 ha
    rw [htot5] at h
    exact h.trans (mul_le_mul_of_nonneg_left hexp_mono (by positivity))
  have h1 := hbound 1 (by decide)
  have h2 := hbound 2 (by decide)
  have h3 := hbound 3 (by decide)
  have h4 := hbound 4 (by decide)
  have hE_nn : 0 ≤ x * Real.exp (-c' * Real.sqrt (Real.log x)) := by positivity
  intro ones
  cases ones
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sum_mod5_ne_one_eq hx5]
    have hsplit : Real.log 5 + thetaAP x 5 2 + thetaAP x 5 3 + thetaAP x 5 4 - 3 / 4 * x =
        Real.log 5 + (thetaAP x 5 2 - x / 4) + (thetaAP x 5 3 - x / 4) +
          (thetaAP x 5 4 - x / 4) := by ring
    rw [hsplit]
    have htri : |Real.log 5 + (thetaAP x 5 2 - x / 4) + (thetaAP x 5 3 - x / 4) +
          (thetaAP x 5 4 - x / 4)| ≤
        |Real.log 5| + |thetaAP x 5 2 - x / 4| + |thetaAP x 5 3 - x / 4| +
          |thetaAP x 5 4 - x / 4| := by
      have t1 := abs_add_le (Real.log 5 + (thetaAP x 5 2 - x / 4) + (thetaAP x 5 3 - x / 4))
        (thetaAP x 5 4 - x / 4)
      have t2 := abs_add_le (Real.log 5 + (thetaAP x 5 2 - x / 4)) (thetaAP x 5 3 - x / 4)
      have t3 := abs_add_le (Real.log 5) (thetaAP x 5 2 - x / 4)
      linarith
    have hlog5_abs : |Real.log 5| ≤ x * Real.exp (-c' * Real.sqrt (Real.log x)) := by
      rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
      exact log_five_le_mul_exp hx hc'_le_q
    linarith
  · simp only [↓reduceIte]
    have hsum : Finset.sum ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => decide (p % 5 = 1) = true))
        (fun p : ℕ => Real.log (p : ℝ)) = thetaAP x 5 1 := by
      rw [primesLE_filter_mod5_eq_one, sum_filter_eq_thetaAP]
    rw [hsum, show (1 : ℝ) / 4 * x = x / 4 by ring]
    nlinarith only [h1, hC, hE_nn]

/-- Unconditional pure-Mathlib construction of `ModFiveThetaInput`. -/
theorem modFiveThetaInput_proved : ModFiveThetaInput :=
  Community.modFiveThetaInput_of_community communityModFiveThetaStmt_proved

end

end AllScalesEPSElliott.AntBridge
