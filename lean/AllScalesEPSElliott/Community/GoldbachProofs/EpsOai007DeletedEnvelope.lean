import Mathlib
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope.Defs
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope.DegBounds
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope.RareWalks
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope.PrimeCosine
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope.DensBound

set_option Elab.async false
set_option linter.unusedVariables false

/-!
Vendored from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0 License)
Upstream path: `lean/Conjectures/Erdos/EpsOai007DeletedEnvelope.lean`
Upstream commit: `22b6047970b32bf741b4381b3250bb02f847ca40`
-/

/-!
# Uniform unphased deleted-edge envelope bound

Assembles the deleted-edge envelope bound `Conjectures.Erdos.EpsOai007DeletedEnvelope`
from the four single-endpoint deletion bounds (`degQ_bound`, `degP_bound`, `dens_bound`,
`rare_bound`) and the right-endpoint shift reduction `EnvData.right_endpoint_shift_le`.
-/

open Finset EpsOai007DeletedEnvelope

private lemma binPairs_shift_bound :
    ∀ A : ℝ, 1000 ≤ A →
      Filter.Eventually (fun L : ℝ =>
        ∀ (E : EnvData), E.A = A → E.L = L →
          ∀ j ∈ E.bins, ∀ e ∈ E.binPairs j, E.h * e.2 * e.1 ≤ ⌊E.T j⌋₊)
      Filter.atTop := by
  intro A hA
  have h1 : ∀ᶠ L : ℝ in Filter.atTop,
      (1 : ℝ) ≤ L ∧
      L ^ (1 / 100 : ℝ) * Real.exp (100 * L * Real.log L + 2 * L) + 1 ≤ Real.exp (L ^ (1000 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with L hL10
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hLpos : 0 < L := by linarith
    have hlogL : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos hLpos; linarith
    have hL100 : L ^ (1 / 100 : ℝ) ≤ Real.exp L := by
      calc L ^ (1 / 100 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = L := Real.rpow_one L
        _ ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have hpow : (104 : ℝ) * L ^ 2 ≤ L ^ (1000 : ℝ) := by
      have hsq : L ^ (2 : ℝ) = L ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h998 : (104 : ℝ) ≤ L ^ (998 : ℝ) := by
        calc (104 : ℝ) ≤ (10 : ℝ) ^ (3 : ℝ) := by norm_num
          _ ≤ L ^ (3 : ℝ) := Real.rpow_le_rpow (by norm_num) hL10 (by norm_num)
          _ ≤ L ^ (998 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      calc (104 : ℝ) * L ^ 2 = 104 * L ^ (2 : ℝ) := by rw [hsq]
        _ ≤ L ^ (998 : ℝ) * L ^ (2 : ℝ) := mul_le_mul_of_nonneg_right h998 (by positivity)
        _ = L ^ (1000 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
    refine ⟨hL1, ?_⟩
    have hexp_sum : L + (100 * L * Real.log L + 2 * L) + 1 ≤ L ^ (1000 : ℝ) := by
      have h100 : 100 * L * Real.log L ≤ 100 * L ^ 2 := by nlinarith
      have h3 : 3 * L + 1 ≤ 4 * L ^ 2 := by nlinarith
      linarith
    have hprod : L ^ (1 / 100 : ℝ) * Real.exp (100 * L * Real.log L + 2 * L) ≤
        Real.exp (L + (100 * L * Real.log L + 2 * L)) := by
      calc L ^ (1 / 100 : ℝ) * Real.exp (100 * L * Real.log L + 2 * L)
          ≤ Real.exp L * Real.exp (100 * L * Real.log L + 2 * L) :=
            mul_le_mul_of_nonneg_right hL100 (Real.exp_pos _).le
        _ = Real.exp (L + (100 * L * Real.log L + 2 * L)) := (Real.exp_add _ _).symm
    have hplus1 : Real.exp (L + (100 * L * Real.log L + 2 * L)) + 1 ≤
        Real.exp (L + (100 * L * Real.log L + 2 * L) + 1) := by
      have hge1 : (1 : ℝ) ≤ Real.exp (L + (100 * L * Real.log L + 2 * L)) :=
        Real.one_le_exp (by have := Real.log_nonneg hL1; nlinarith)
      rw [Real.exp_add (L + (100 * L * Real.log L + 2 * L)) 1]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    linarith [Real.exp_le_exp.mpr hexp_sum]
  filter_upwards [h1] with L ⟨hL1, hbig⟩ E hEA hEL j _ e he
  subst hEA; subst hEL
  have he' := Finset.mem_filter.mp he
  obtain ⟨hdD, hqIm⟩ := Finset.mem_product.mp he'.1
  obtain ⟨qset, hqsub, hqeq⟩ := Finset.mem_image.mp hqIm
  have hqQ : qset ⊆ E.Q := Finset.mem_powerset.mp hqsub
  have hd_le : (e.1 : ℝ) ≤ Real.exp (2 * E.L) := (E.D_mem_primeFactors hdD).2.2.2.1
  have hq_card : (qset.card : ℝ) ≤ 100 * Real.log E.L := by
    have hpf := E.padProd_primeFactors hqQ
    rw [hqeq] at hpf
    simpa [hpf] using he'.2.1
  have hq_le : (e.2 : ℝ) ≤ Real.exp (100 * E.L * Real.log E.L) := by
    rw [← hqeq, padProd, Nat.cast_prod]
    calc ∏ p ∈ qset, (p : ℝ)
        ≤ ∏ _p ∈ qset, Real.exp E.L :=
          EnvData.prod_le_prod_nn qset _ _ (fun _ _ => Nat.cast_nonneg _)
            fun p hp => (E.Q_prime (hqQ hp)).2.1
      _ = Real.exp ((qset.card : ℝ) * E.L) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp (100 * E.L * Real.log E.L) := by
          refine Real.exp_le_exp.mpr ?_
          have : (qset.card : ℝ) * E.L ≤ (100 * Real.log E.L) * E.L :=
            mul_le_mul_of_nonneg_right hq_card (by linarith)
          linarith
  have hprod_le : ((E.h * e.2 * e.1 : ℕ) : ℝ) + 1 ≤ E.T j := by
    have h1 : ((E.h * e.2 * e.1 : ℕ) : ℝ) ≤
        E.L ^ (1 / 100 : ℝ) * Real.exp (100 * E.L * Real.log E.L + 2 * E.L) := by
      rw [Nat.cast_mul, Nat.cast_mul, Real.exp_add]
      calc (E.h : ℝ) * (e.2 : ℝ) * (e.1 : ℝ)
          ≤ E.L ^ (1 / 100 : ℝ) * Real.exp (100 * E.L * Real.log E.L) * Real.exp (2 * E.L) := by
            have h12 : (E.h : ℝ) * (e.2 : ℝ) ≤ E.L ^ (1 / 100 : ℝ) * Real.exp (100 * E.L * Real.log E.L) :=
              mul_le_mul E.hhU hq_le (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul h12 hd_le (Nat.cast_nonneg _) (by positivity)
        _ = E.L ^ (1 / 100 : ℝ) * (Real.exp (100 * E.L * Real.log E.L) * Real.exp (2 * E.L)) := by ring
    have h2 : Real.exp (E.L ^ (1000 : ℝ)) ≤ E.T j := by
      calc Real.exp (E.L ^ (1000 : ℝ))
          ≤ Real.exp (E.L ^ E.A) := Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 hA)
        _ ≤ E.X := E.hX
        _ ≤ E.T j := E.T_ge_X j
    linarith
  have hfl : E.T j - 1 < (⌊E.T j⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (E.T j); linarith
  have hlt : ((E.h * e.2 * e.1 : ℕ) : ℝ) < (⌊E.T j⌋₊ : ℝ) := by linarith
  exact le_of_lt (by exact_mod_cast hlt)

open Classical in
private lemma single_endpoint_union (E : EnvData) (N : ℕ → ℕ) :
    (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
      ∑ e ∈ E.binPairs j,
        if e.2 ∣ n ∧ ¬E.keep j e.1 (n : ℤ) then uW e.2 * env e.1 (n : ℤ) else 0) ≤
    (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
      ∑ e ∈ E.binPairs j,
        if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
        then uW e.2 * env e.1 (n : ℤ) else 0) +
    (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
      ∑ e ∈ E.binPairs j,
        if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
        then uW e.2 * env e.1 (n : ℤ) else 0) +
    (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
      ∑ e ∈ E.binPairs j,
        if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧ E.K / E.L < E.dens j e.1 (n : ℤ)
        then uW e.2 * env e.1 (n : ℤ) else 0) +
    (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
      ∑ e ∈ E.binPairs j,
        if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
          (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
        then uW e.2 * env e.1 (n : ℤ) else 0) := by
  classical
  simp_rw [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun j _ => ?_
  have hTpos : 0 ≤ (E.T j)⁻¹ := by
    have : 0 < E.T j := lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) E.hX) (E.T_ge_X j)
    exact inv_nonneg.mpr this.le
  refine mul_le_mul_of_nonneg_left ?_ hTpos
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun e _ => ?_
  have hw0 : 0 ≤ uW e.2 * env e.1 (n : ℤ) := mul_nonneg (EnvData.uW_nonneg _) (EnvData.env_nonneg _ _)
  by_cases hq : e.2 ∣ n
  · by_cases hQ : 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
    · have hnk : ¬E.keep j e.1 (n : ℤ) := fun hk => not_lt_of_ge hk.1.1 hQ
      have h1 : (if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
          then uW e.2 * env e.1 (n : ℤ) else 0) = uW e.2 * env e.1 (n : ℤ) := ite_eq_left ⟨hq, hQ⟩
      have h0 : (if e.2 ∣ n ∧ ¬E.keep j e.1 (n : ℤ) then uW e.2 * env e.1 (n : ℤ) else 0) =
          uW e.2 * env e.1 (n : ℤ) := ite_eq_left ⟨hq, hnk⟩
      have h2 : 0 ≤ (if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
          then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧ E.K / E.L < E.dens j e.1 (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
      have h4 : 0 ≤ (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
          (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
      linarith
    · have hQle : (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L := not_lt.mp hQ
      by_cases hP : 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
      · have hnk : ¬E.keep j e.1 (n : ℤ) := fun hk => not_lt_of_ge hk.2 hP
        have h2 : (if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
            then uW e.2 * env e.1 (n : ℤ) else 0) = uW e.2 * env e.1 (n : ℤ) := ite_eq_left ⟨hq, hP⟩
        have h0 : (if e.2 ∣ n ∧ ¬E.keep j e.1 (n : ℤ) then uW e.2 * env e.1 (n : ℤ) else 0) =
            uW e.2 * env e.1 (n : ℤ) := ite_eq_left ⟨hq, hnk⟩
        have h1 : 0 ≤ (if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
            then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
        have h3 : 0 ≤ (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧ E.K / E.L < E.dens j e.1 (n : ℤ)
            then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
        have h4 : 0 ≤ (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
            (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
            then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
        linarith
      · have hPle : (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) := not_lt.mp hP
        by_cases hD : E.K / E.L < E.dens j e.1 (n : ℤ)
        · have hnk : ¬E.keep j e.1 (n : ℤ) := fun hk => not_lt_of_ge hk.1.2.1 hD
          have h3 : (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧ E.K / E.L < E.dens j e.1 (n : ℤ)
              then uW e.2 * env e.1 (n : ℤ) else 0) = uW e.2 * env e.1 (n : ℤ) := ite_eq_left ⟨hq, hQle, hD⟩
          have h0 : (if e.2 ∣ n ∧ ¬E.keep j e.1 (n : ℤ) then uW e.2 * env e.1 (n : ℤ) else 0) =
              uW e.2 * env e.1 (n : ℤ) := ite_eq_left ⟨hq, hnk⟩
          have h1 : 0 ≤ (if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
              then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
          have h2 : 0 ≤ (if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
              then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
          have h4 : 0 ≤ (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
              (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
              then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
          linarith
        · have hDle : E.dens j e.1 (n : ℤ) ≤ E.K / E.L := not_lt.mp hD
          by_cases hR : E.rare j (n : ℤ)
          · have hnk : ¬E.keep j e.1 (n : ℤ) := fun hk => hk.1.2.2 hR
            have h4 : (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
                (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
                then uW e.2 * env e.1 (n : ℤ) else 0) = uW e.2 * env e.1 (n : ℤ) :=
              ite_eq_left ⟨hq, hQle, hPle, hR⟩
            have h0 : (if e.2 ∣ n ∧ ¬E.keep j e.1 (n : ℤ) then uW e.2 * env e.1 (n : ℤ) else 0) =
                uW e.2 * env e.1 (n : ℤ) := ite_eq_left ⟨hq, hnk⟩
            have h1 : 0 ≤ (if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
                then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
            have h2 : 0 ≤ (if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
                then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
            have h3 : 0 ≤ (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧ E.K / E.L < E.dens j e.1 (n : ℤ)
                then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
            linarith
          · have hk : E.keep j e.1 (n : ℤ) := ⟨⟨hQle, hDle, hR⟩, hPle⟩
            have h0 : (if e.2 ∣ n ∧ ¬E.keep j e.1 (n : ℤ) then uW e.2 * env e.1 (n : ℤ) else 0) = 0 :=
              ite_eq_right fun h => h.2 hk
            have h1 : 0 ≤ (if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
                then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
            have h2 : 0 ≤ (if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
                then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
            have h3 : 0 ≤ (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧ E.K / E.L < E.dens j e.1 (n : ℤ)
                then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
            have h4 : 0 ≤ (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
                (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
                then uW e.2 * env e.1 (n : ℤ) else 0) := by split_ifs <;> linarith
            linarith
  · simp only [hq, false_and, ↓reduceIte, add_zero]
    exact le_rfl

open Classical in
private lemma assemble_EnvData (E : EnvData) (C_dens : ℝ) (hCdens_pos : 0 < C_dens)
    (hShift : ∀ j ∈ E.bins, ∀ e ∈ E.binPairs j, E.h * e.2 * e.1 ≤ ⌊E.T j⌋₊)
    (hDQ : ∀ (N : ℕ → ℕ), (∀ j ∈ E.bins, (N j : ℝ) ≤ 2 * E.T j) →
      (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
        ∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
        4 * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ) + Real.exp (-(E.L ^ (9 / 10 : ℝ)))))
    (hDP : ∀ (N : ℕ → ℕ), (∀ j ∈ E.bins, (N j : ℝ) ≤ 2 * E.T j) →
      (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
        ∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
        8 * E.S * E.V * ((2 : ℝ) ^ E.J * Real.exp (-2 * E.W * (E.J : ℝ)) + Real.exp (-(E.L ^ (9 / 10 : ℝ)))))
    (hDens : ∀ (N : ℕ → ℕ), (∀ j ∈ E.bins, (N j : ℝ) ≤ 2 * E.T j) →
      (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
        ∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧ E.K / E.L < E.dens j e.1 (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
        C_dens * E.S * E.V * ((2 : ℝ) ^ E.J * (E.K⁻¹ + E.L ^ (-100 : ℝ)) + Real.exp (-(E.L ^ (9 / 10 : ℝ)))))
    (hRare : ∀ (N : ℕ → ℕ), (∀ j ∈ E.bins, (N j : ℝ) ≤ 2 * E.T j) →
      (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
        ∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
            (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
        E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ)))) :
    (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊E.T j⌋₊, ∑ e ∈ E.binPairs j,
      if e.2 ∣ n ∧ ¬(E.keep j e.1 (n : ℤ) ∧ E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ))
      then uW e.2 * env e.1 (n : ℤ) else 0) ≤
    (2 * (C_dens + 13)) * E.S * E.V *
      ((2 : ℝ) ^ E.J * (E.K⁻¹ + E.L ^ (-100 : ℝ) + Real.exp (-2 * E.W * (E.J : ℝ))) +
        Real.exp (-(E.L ^ (9 / 10 : ℝ)))) := by
  have hsplit_lr : (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊E.T j⌋₊, ∑ e ∈ E.binPairs j,
      if e.2 ∣ n ∧ ¬(E.keep j e.1 (n : ℤ) ∧ E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ))
      then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊E.T j⌋₊, ∑ e ∈ E.binPairs j,
        if e.2 ∣ n ∧ ¬E.keep j e.1 (n : ℤ)
        then uW e.2 * env e.1 (n : ℤ) else 0) +
      (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ m ∈ Finset.Icc 1 (2 * ⌊E.T j⌋₊), ∑ e ∈ E.binPairs j,
        if e.2 ∣ m ∧ ¬E.keep j e.1 (m : ℤ)
        then uW e.2 * env e.1 (m : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← mul_add]
    have hTnn : 0 ≤ (E.T j)⁻¹ := by
      have : 0 < E.T j := lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) E.hX) (E.T_ge_X j)
      exact inv_nonneg.mpr this.le
    refine mul_le_mul_of_nonneg_left ?_ hTnn
    have hpt : (∑ n ∈ Finset.Icc 1 ⌊E.T j⌋₊, ∑ e ∈ E.binPairs j,
        if e.2 ∣ n ∧ ¬(E.keep j e.1 (n : ℤ) ∧ E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ))
        then uW e.2 * env e.1 (n : ℤ) else 0) ≤
        (∑ n ∈ Finset.Icc 1 ⌊E.T j⌋₊, ∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ ¬E.keep j e.1 (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) +
        (∑ n ∈ Finset.Icc 1 ⌊E.T j⌋₊, ∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ ¬E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun e _ => ?_
      have hw0 : 0 ≤ uW e.2 * env e.1 (n : ℤ) :=
        mul_nonneg (EnvData.uW_nonneg _) (EnvData.env_nonneg _ _)
      by_cases h1 : e.2 ∣ n
      · by_cases h2 : E.keep j e.1 (n : ℤ)
        · by_cases h3 : E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ)
          · simp only [h1, h2, h3, and_self, not_true_eq_false, and_false, ↓reduceIte, add_zero, le_rfl]
          · simp only [h1, h2, h3, and_false, not_true_eq_false, not_false_eq_true, and_true, ↓reduceIte,
              zero_add, le_rfl]
        · by_cases h3 : E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ)
          · simp only [h1, h2, h3, not_false_eq_true, not_true_eq_false, and_true, and_false,
              ↓reduceIte, add_zero, le_rfl]
          · simp only [h1, h2, h3, and_self, not_false_eq_true, ↓reduceIte]
            linarith
      · simp only [h1, false_and, ↓reduceIte, add_zero, le_rfl]
    have hsh := E.right_endpoint_shift_le j (fun d m => ¬E.keep j d m) (hShift j hj)
    have hsh' : (∑ n ∈ Finset.Icc 1 ⌊E.T j⌋₊, ∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ ¬E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
        (∑ m ∈ Finset.Icc 1 (2 * ⌊E.T j⌋₊), ∑ e ∈ E.binPairs j,
          if e.2 ∣ m ∧ ¬E.keep j e.1 (m : ℤ)
          then uW e.2 * env e.1 (m : ℤ) else 0) := by
      refine le_trans (le_of_eq ?_) (hsh.trans (le_of_eq ?_))
      · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun e _ => ?_
        by_cases h : e.2 ∣ n ∧ ¬E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ)
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h]
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun e _ => ?_
        by_cases h : e.2 ∣ m ∧ ¬E.keep j e.1 (m : ℤ)
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h]
    linarith
  have hN1 : ∀ j ∈ E.bins, (⌊E.T j⌋₊ : ℝ) ≤ 2 * E.T j := fun j _ => by
    have hT0 : 0 ≤ E.T j := le_trans (Real.exp_pos _).le (le_trans E.hX (E.T_ge_X j))
    linarith [Nat.floor_le hT0]
  have hN2 : ∀ j ∈ E.bins, ((2 * ⌊E.T j⌋₊ : ℕ) : ℝ) ≤ 2 * E.T j := fun j _ => by
    have hT0 : 0 ≤ E.T j := le_trans (Real.exp_pos _).le (le_trans E.hX (E.T_ge_X j))
    push_cast; linarith [Nat.floor_le hT0]
  have hbound_N : ∀ N : ℕ → ℕ, (∀ j ∈ E.bins, (N j : ℝ) ≤ 2 * E.T j) →
      (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), ∑ e ∈ E.binPairs j,
        if e.2 ∣ n ∧ ¬E.keep j e.1 (n : ℤ)
        then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      (C_dens + 13) * E.S * E.V *
        ((2 : ℝ) ^ E.J * (E.K⁻¹ + E.L ^ (-100 : ℝ) + Real.exp (-2 * E.W * (E.J : ℝ))) +
          Real.exp (-(E.L ^ (9 / 10 : ℝ)))) := by
    intro N hN
    have hu := single_endpoint_union E N
    have h1 := hDQ N hN
    have h2 := hDP N hN
    have h3 := hDens N hN
    have h4 := hRare N hN
    have hSV : 0 ≤ E.S * E.V := mul_nonneg E.S_pos.le E.V_pos.le
    have hKnn : 0 ≤ E.K⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
    have hLnn : 0 ≤ E.L ^ (-100 : ℝ) := Real.rpow_nonneg (by linarith [E.hL1]) _
    have hWnn : 0 ≤ Real.exp (-2 * E.W * (E.J : ℝ)) := (Real.exp_pos _).le
    have hEnn : 0 ≤ Real.exp (-(E.L ^ (9 / 10 : ℝ))) := (Real.exp_pos _).le
    have h2J : (0 : ℝ) ≤ (2 : ℝ) ^ E.J := by positivity
    calc _ ≤ 4 * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ) + Real.exp (-(E.L ^ (9 / 10 : ℝ)))) +
          8 * E.S * E.V * ((2 : ℝ) ^ E.J * Real.exp (-2 * E.W * (E.J : ℝ)) + Real.exp (-(E.L ^ (9 / 10 : ℝ)))) +
          C_dens * E.S * E.V * ((2 : ℝ) ^ E.J * (E.K⁻¹ + E.L ^ (-100 : ℝ)) + Real.exp (-(E.L ^ (9 / 10 : ℝ)))) +
          E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by linarith
      _ ≤ (C_dens + 13) * E.S * E.V *
            ((2 : ℝ) ^ E.J * (E.K⁻¹ + E.L ^ (-100 : ℝ) + Real.exp (-2 * E.W * (E.J : ℝ))) +
              Real.exp (-(E.L ^ (9 / 10 : ℝ)))) := by
          have hA1 : 0 ≤ E.S * E.V * ((2 : ℝ) ^ E.J * E.K⁻¹) := by positivity
          have hA2 : 0 ≤ E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ)) := by positivity
          have hA3 : 0 ≤ E.S * E.V * ((2 : ℝ) ^ E.J * Real.exp (-2 * E.W * (E.J : ℝ))) := by positivity
          have hA4 : 0 ≤ E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by positivity
          nlinarith
  have hl_bd := hbound_N (fun j => ⌊E.T j⌋₊) hN1
  have hr_bd := hbound_N (fun j => 2 * ⌊E.T j⌋₊) hN2
  linarith

theorem Conjectures.Erdos.EpsOai007DeletedEnvelope : (letI := Classical.propDecidable;
∃ C₁ : ℝ, 0 < C₁ ∧ ∃ Ccut : ℝ, 0 < Ccut ∧
  ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A → ∀ W : ℝ, 10 ≤ W →
  Filter.Eventually (fun L : ℝ =>
    ∀ (X : ℝ) (J : ℕ) (bands : Fin J → Finset ℕ) (Q : Finset ℕ) (h l : ℕ) (b : ℤ),
    let P : Finset ℕ := Finset.univ.biUnion bands
    let D : Finset ℕ := (Finset.univ : Finset ((i : Fin J) → bands i)).image
      (fun t => Finset.prod Finset.univ (fun i => (t i : ℕ)))
    let η : ℝ := Real.exp (-(J : ℝ))
    let K : ℝ := Real.exp (4 * (J : ℝ))
    let V : ℝ := Finset.prod Finset.univ (fun i : Fin J => Finset.sum (bands i) (fun p => (p : ℝ)⁻¹))
    let S : ℝ := Finset.prod Q (fun p => 1 + 4 / (p : ℝ))
    let bins : Finset ℕ := Finset.Icc 0 ⌊100 * L / η⌋₊
    let T : ℕ → ℝ := fun j => X * Real.exp ((j : ℝ) * η)
    let padProd : Finset ℕ → ℕ := fun q => Finset.prod q (fun p => p)
    let binPairs : ℕ → Finset (ℕ × ℕ) := fun j =>
      (D ×ˢ (Q.powerset.image padProd)).filter (fun x =>
        let y := Real.log ((x.1 * x.2 : ℕ) : ℝ)
        (x.2.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
          (j : ℝ) * η ≤ y ∧ y < ((j + 1 : ℕ) : ℝ) * η)
    let deg : Finset ℕ → ℤ → ℕ := fun R n => (R.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
    let uW : ℕ → ℝ := fun q => (4 : ℝ) ^ q.primeFactors.card
    let env : ℕ → ℤ → ℝ := fun d n =>
      Finset.prod d.primeFactors (fun p => (if (p : ℤ) ∣ n then (1 : ℝ) else 0) + (p : ℝ)⁻¹)
    let disp : Bool × (ℕ × ℕ) → ℤ := fun s =>
      (if s.1 then 1 else -1) * (h : ℤ) * (s.2.2 : ℤ) * (s.2.1 : ℤ)
    let revWalk : List (Bool × (ℕ × ℕ)) → List (Bool × (ℕ × ℕ)) := fun w =>
      w.reverse.map (fun s => (!s.1, s.2))
    let fwdProhib : List (Bool × (ℕ × ℕ)) → Prop := fun w =>
      3 ≤ w.length ∧ w.length ≤ ⌊L ^ (1 / 10 : ℝ)⌋₊ ∧
      (∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(Nat.lt_of_succ_lt hi)).2.1 ≠ (w[i + 1]'hi).2.1) ∧
      (∀ p ∈ P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
        p ∣ (w[i.val]'i.isLt).2.1 → p ∣ (w[k.val]'k.isLt).2.1 → p ∣ (w[j.val]'j.isLt).2.1) ∧
      ∃ (first last : Bool × (ℕ × ℕ)), w.head? = some first ∧ w.getLast? = some last ∧
        ∃ p ∈ first.2.1.primeFactors, ¬p ∣ last.2.1 ∧
          ∃ a : ℕ, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ ((w.drop a).map disp).sum
    let rare : ℕ → ℤ → Prop := fun j n =>
      ∃ w : List (Bool × (ℕ × ℕ)), fwdProhib w ∧
        (∀ v : List (Bool × (ℕ × ℕ)), List.IsInfix v w → v.length < w.length →
          ¬fwdProhib v ∧ ¬fwdProhib (revWalk v)) ∧
        ∀ i : Fin w.length, (w[i.val]'i.isLt).2 ∈ binPairs j ∧
          (((w[i.val]'i.isLt).2.1 * (w[i.val]'i.isLt).2.2 : ℕ) : ℤ) ∣ n + ((w.take i.val).map disp).sum
    let dens : ℕ → ℕ → ℤ → ℝ := fun j d n =>
      Finset.sum (Finset.univ : Finset ↥Q.powerset) (fun q =>
        let x := Real.log ((padProd q.val * d : ℕ) : ℝ)
        if (∀ p ∈ q.val, (p : ℤ) ∣ n) ∧ (j : ℝ) * η ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) * η
        then (4 : ℝ) ^ q.val.card / (5 : ℝ) ^ deg Q n else 0)
    let keep : ℕ → ℕ → ℤ → Prop := fun j d n =>
      ((deg Q n : ℝ) ≤ 400 * Real.log L ∧ dens j d n ≤ K / L ∧ ¬rare j n) ∧
        (deg P n : ℝ) ≤ 6 * W * (J : ℝ)
    (1 ≤ L ∧ Real.exp (L ^ A) ≤ X ∧ 1 ≤ h ∧ (h : ℝ) ≤ L ^ (1 / 100 : ℝ) ∧
      1 ≤ l ∧ (l : ℝ) ≤ Real.exp L ∧
      Q = (Nat.primesLE ⌊Real.exp L⌋₊).filter (fun p : ℕ => L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1) ∧
      (∀ p ∈ Q ∪ P, Nat.Coprime p (l * h)) ∧
      (∀ i i' : Fin J, i ≠ i' → Disjoint (bands i) (bands i')) ∧
      1 ≤ J ∧ (J : ℝ) ≤ Real.log L / (1200 * W) ∧
      (∀ i : Fin J, let mass := Finset.sum (bands i) (fun p => (p : ℝ)⁻¹); W ≤ mass ∧ mass ≤ 2 * W) ∧
      ∃ Y : Fin J → ℝ, (Finset.sum Finset.univ Y) < 2 * L ∧ ∀ i : Fin J, ∀ p ∈ bands i,
        Nat.Prime p ∧ p % 5 = 1 ∧ L ^ (199 / 200 : ℝ) ≤ Real.log (p : ℝ) ∧
        Real.log (p : ℝ) ≤ Y i ∧ Real.log (p : ℝ) ≤ L) →
    (Finset.sum bins (fun j =>
      (T j)⁻¹ * Finset.sum (Finset.Icc 1 ⌊T j⌋₊) (fun n =>
        Finset.sum (binPairs j) (fun e =>
          if e.2 ∣ n ∧ ¬(keep j e.1 (n : ℤ) ∧ keep j e.1 ((n + h * e.2 * e.1 : ℕ) : ℤ))
          then uW e.2 * env e.1 (n : ℤ) else 0)))) ≤
      Ccut * S * V * (2 ^ J * (K⁻¹ + L ^ (-100 : ℝ) + Real.exp (-2 * W * (J : ℝ))) +
        Real.exp (-(L ^ (9 / 10 : ℝ)))))
    Filter.atTop) := by
  classical
  obtain ⟨C_dens, hCdens_pos, hdens⟩ := dens_bound
  refine ⟨1, one_pos, 2 * (C_dens + 13), by positivity, ?_⟩
  intro A hA _hA1 W hW
  filter_upwards [degQ_bound A hA W hW, degP_bound A hA W hW, rare_bound A hA W hW,
    hdens A hA W hW, binPairs_shift_bound A hA] with L hDQ hDP hRare hDens hShift
  intro X J bands Q h l _b P D η K V S bins T padProd' binPairs' deg' uW' env' disp'
    revWalk' fwdProhib' rare' dens' keep' hyps
  obtain ⟨hL1, hX, hh1, hhU, hl1, hlU, hQ_raw, hcop, hdisj, hJ1, hJU, hmass, Y, hYsum, hband⟩ := hyps
  have hQ_rpow : Q = (Nat.primesLE ⌊Real.exp L⌋₊).filter
      (fun p : ℕ => L ^ (100 : ℝ) < (p : ℝ) ∧ p % 5 ≠ 1) := by
    have h100 : L ^ (100 : ℕ) = L ^ (100 : ℝ) := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ext p
    rw [hQ_raw]
    simp only [Finset.mem_filter, h100]
  have hcop' : ∀ p ∈ Q ∪ Finset.univ.biUnion bands, Nat.Coprime p (l * h) := fun p hp =>
    hcop p (by simpa [P, Finset.mem_union] using hp)
  let E : EnvData :=
    ⟨A, W, L, X, J, bands, Q, h, l, Y, hA, hW, hL1, hX, hh1, hhU, hl1, hlU,
      hQ_rpow, hcop', hdisj, hJ1, hJU, hmass, hYsum, hband⟩
  have hP_eq : P = E.P := by
    ext p; simp only [P, EnvData.P, Finset.mem_biUnion, Finset.mem_univ, true_and]; rfl
  have hD_eq : D = E.D := by
    ext d; simp only [D, EnvData.D, Finset.mem_image, Finset.mem_univ, true_and]; rfl
  have hbinPairs_eq : ∀ j, binPairs' j = E.binPairs j := fun j => by
    ext x
    constructor <;> intro hx
    · have hx1 := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hx
      have hx2 := Finset.mem_product.mp hx1.1
      have hx3 := (@Finset.mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hx2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hD_eq ▸ hx2.1,
        Finset.mem_image.mpr hx3⟩, hx1.2⟩
    · have hx1 := Finset.mem_filter.mp hx
      have hx2 := Finset.mem_product.mp hx1.1
      have hx3 := Finset.mem_image.mp hx2.2
      exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
        ⟨Finset.mem_product.mpr ⟨hD_eq.symm ▸ hx2.1,
          (@Finset.mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mpr hx3⟩, hx1.2⟩
  have hdeg_eq : ∀ R n, deg' R n = EpsOai007DeletedEnvelope.deg R n := fun R n => by
    dsimp only [deg']
    unfold EpsOai007DeletedEnvelope.deg
    congr 1; ext p; simp only [Finset.mem_filter]
  have henv_eq : ∀ d n, env' d n = EpsOai007DeletedEnvelope.env d n := fun d n => by
    dsimp only [env']
    unfold EpsOai007DeletedEnvelope.env
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : (p : ℤ) ∣ n <;> simp [hp]
  have hdens_eq : ∀ j d n, dens' j d n = E.dens j d n := fun j d n => by
    dsimp only [dens']
    unfold EnvData.dens
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [padProd', η]
    rw [hdeg_eq Q n]
    by_cases hc : (∀ p ∈ q.val, (p : ℤ) ∣ n) ∧
        (j : ℝ) * E.η ≤ Real.log ((EpsOai007DeletedEnvelope.padProd q.val * d : ℕ) : ℝ) ∧
        Real.log ((EpsOai007DeletedEnvelope.padProd q.val * d : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * E.η
    · have hc' : (∀ p ∈ q.val, (p : ℤ) ∣ n) ∧
          (j : ℝ) * Real.exp (-(J : ℝ)) ≤ Real.log ((Finset.prod q.val (fun p => p) * d : ℕ) : ℝ) ∧
          Real.log ((Finset.prod q.val (fun p => p) * d : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * Real.exp (-(J : ℝ)) := hc
      rw [ite_eq_left hc', ite_eq_left hc]
    · have hc' : ¬((∀ p ∈ q.val, (p : ℤ) ∣ n) ∧
          (j : ℝ) * Real.exp (-(J : ℝ)) ≤ Real.log ((Finset.prod q.val (fun p => p) * d : ℕ) : ℝ) ∧
          Real.log ((Finset.prod q.val (fun p => p) * d : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * Real.exp (-(J : ℝ))) := hc
      rw [ite_eq_right hc', ite_eq_right hc]
  have hdisp_eq : disp' = E.disp := funext fun s => by
    dsimp only [disp', EnvData.disp]
    cases s.1 <;> simp [Bool.false_eq_true] <;> exact Or.inl (Or.inl rfl)
  have hrev_eq : revWalk' = revWalk := rfl
  have hfwd_iff : ∀ w, fwdProhib' w ↔ E.fwdProhib w := fun w => by
    dsimp only [fwdProhib']
    unfold EnvData.fwdProhib
    simp only [hP_eq, hdisp_eq]; rfl
  have hrare_iff : ∀ j n, rare' j n ↔ E.rare j n := fun j n => by
    dsimp only [rare']
    unfold EnvData.rare
    simp only [hfwd_iff, hrev_eq, hbinPairs_eq, hdisp_eq]; rfl
  have hkeep_iff : ∀ j d n, keep' j d n ↔ E.keep j d n := fun j d n => by
    dsimp only [keep']
    unfold EnvData.keep
    rw [hdeg_eq Q n, hdeg_eq P n, hP_eq, hdens_eq j d n, hrare_iff j n]; rfl
  have hmain := assemble_EnvData E C_dens hCdens_pos (hShift E rfl rfl) (hDQ E rfl rfl rfl)
    (hDP E rfl rfl rfl) (hDens E rfl rfl rfl) (hRare E rfl rfl rfl)
  refine le_trans (le_of_eq (show _ =
      ∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊E.T j⌋₊, ∑ e ∈ E.binPairs j,
        if e.2 ∣ n ∧ ¬(E.keep j e.1 (n : ℤ) ∧ E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ))
        then EpsOai007DeletedEnvelope.uW e.2 * EpsOai007DeletedEnvelope.env e.1 (n : ℤ) else 0 by
    refine Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [hbinPairs_eq j]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [henv_eq e.1 (n : ℤ)]
    have hiff : (e.2 ∣ n ∧ ¬(keep' j e.1 (n : ℤ) ∧ keep' j e.1 ((n + h * e.2 * e.1 : ℕ) : ℤ))) ↔
        (e.2 ∣ n ∧ ¬(E.keep j e.1 (n : ℤ) ∧ E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ))) := by
      simp only [hkeep_iff]
      rfl
    by_cases hc : e.2 ∣ n ∧ ¬(E.keep j e.1 (n : ℤ) ∧ E.keep j e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ))
    · have hc' : e.2 ∣ n ∧ ¬(keep' j e.1 (n : ℤ) ∧ keep' j e.1 ((n + h * e.2 * e.1 : ℕ) : ℤ)) := hiff.mpr hc
      rw [ite_eq_left hc', ite_eq_left hc]; rfl
    · have hc' : ¬(e.2 ∣ n ∧ ¬(keep' j e.1 (n : ℤ) ∧ keep' j e.1 ((n + h * e.2 * e.1 : ℕ) : ℤ))) :=
        fun h1 => hc (hiff.mp h1)
      rw [ite_eq_right hc', ite_eq_right hc])) hmain
