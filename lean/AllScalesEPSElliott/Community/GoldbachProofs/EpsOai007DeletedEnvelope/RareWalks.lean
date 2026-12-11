import Mathlib
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope.Defs


/-!
Vendored from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0 License)
Upstream path: `lean/Conjectures/Erdos/EpsOai007DeletedEnvelope/RareWalks.lean`
Upstream commit: `22b6047970b32bf741b4381b3250bb02f847ca40`
-/

/-!
# Rare walk bound for the deleted-edge envelope

Proves `rare_bound` by decoupling the inner `(d, q)` weight sum under the degree bounds,
lifting each forbidden walk to a prime-tuple walk, counting matching `n` via CRT,
and bounding the inverse modulus sum inductively with a congruence saving at the final step.
-/

namespace EpsOai007DeletedEnvelope

open Finset Classical

section ElementaryHelpers

private lemma choose_le_pow_nat (m k : ℕ) : Nat.choose m k ≤ m ^ k := by
  have h2 : m.descFactorial k ≤ m ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le m k) ih
  have h1 : k.factorial * Nat.choose m k = m.descFactorial k :=
    (Nat.descFactorial_eq_factorial_mul_choose m k).symm
  have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
  calc Nat.choose m k = 1 * Nat.choose m k := (one_mul _).symm
    _ ≤ k.factorial * Nat.choose m k := Nat.mul_le_mul_right _ hfac
    _ = m.descFactorial k := h1
    _ ≤ m ^ k := h2

private lemma prod_primes_dvd_iff {U : Finset ℕ} (hpr : ∀ p ∈ U, Nat.Prime p) (n : ℤ) :
    ((∏ p ∈ U, p : ℕ) : ℤ) ∣ n ↔ ∀ p ∈ U, (p : ℤ) ∣ n := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hap : Nat.Prime a := hpr a (Finset.mem_insert_self a s)
    have hspr : ∀ p ∈ s, Nat.Prime p := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hap (hspr p hp)).mpr fun hEq => ha (hEq ▸ hp)
    rw [Finset.prod_insert ha, Nat.cast_mul]
    constructor
    · intro hmul p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact (dvd_mul_right (p : ℤ) _).trans hmul
      · exact (ih hspr).mp ((dvd_mul_left _ (a : ℤ)).trans hmul) p hps
    · intro hall
      have ha_dvd : (a : ℤ) ∣ n := hall a (Finset.mem_insert_self a s)
      have hs_dvd : ((∏ p ∈ s, p : ℕ) : ℤ) ∣ n :=
        (ih hspr).mpr fun p hp => hall p (Finset.mem_insert_of_mem hp)
      exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop) ha_dvd hs_dvd

private lemma sum_biUnion_le_nn {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

private lemma sum_inv_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
      rw [Real.log_div hkpos.ne' hk1pos.ne'] at hlog
      have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [hk1pos.ne']
        ring
      rw [hdiff] at hlog
      linarith

private lemma dyadic_primes_card_le (m : ℕ) :
    m * ((Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card ≤ 2 * 2 ^ m := by
  set n := 2 ^ m
  set S := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have h2n : 2 ^ (m + 1) = 2 * n := by dsimp only [n]; rw [pow_succ']
  rw [h2n]
  have hdvd_each : ∀ p ∈ S, p ∣ Nat.choose (2 * n) n := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hgt, hle⟩, hpr⟩ := hp
    have hfac_eq : n.factorial * n.factorial * Nat.choose (2 * n) n = (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at h
      linarith
    have hp_dvd_2n : p ∣ (2 * n).factorial := hpr.dvd_factorial.mpr hle
    have hp_ndvd_n : ¬p ∣ n.factorial := by
      rw [hpr.dvd_factorial]; omega
    rw [← hfac_eq] at hp_dvd_2n
    rcases hpr.dvd_mul.mp hp_dvd_2n with h1 | h2
    · rcases hpr.dvd_mul.mp h1 with h3 | h3 <;> exact absurd h3 hp_ndvd_n
    · exact h2
  have hprod_dvd : ∏ p ∈ S, p ∣ Nat.choose (2 * n) n := by
    have hZ : ((∏ p ∈ S, p : ℕ) : ℤ) ∣ (Nat.choose (2 * n) n : ℤ) := by
      refine (prod_primes_dvd_iff (fun p hp => (Finset.mem_filter.mp hp).2) _).mpr fun p hp => ?_
      exact Int.ofNat_dvd.mpr (hdvd_each p hp)
    exact Int.ofNat_dvd.mp hZ
  have hchoose_pos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  have hprod_le_choose : ∏ p ∈ S, p ≤ Nat.choose (2 * n) n :=
    Nat.le_of_dvd hchoose_pos hprod_dvd
  have hchoose_le : Nat.choose (2 * n) n ≤ 2 ^ (2 * n) := by
    have hsum := Nat.sum_range_choose (2 * n)
    have hmem : n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
    calc Nat.choose (2 * n) n
        ≤ ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ (2 * n) := hsum
  have hpow_le_prod : (2 ^ m) ^ S.card ≤ ∏ p ∈ S, p := by
    calc (2 ^ m) ^ S.card = ∏ _p ∈ S, 2 ^ m := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp => by
          have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          exact le_of_lt hgt
  have h2pow : 2 ^ (m * S.card) ≤ 2 ^ (2 * n) := by
    rw [pow_mul]
    exact hpow_le_prod.trans (hprod_le_choose.trans hchoose_le)
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow

private lemma sum_inv_Q_le (E : EnvData) (hL : Real.exp 20 ≤ E.L) :
    ∑ p ∈ E.Q, (p : ℝ)⁻¹ ≤ 4 * Real.log E.L := by
  have hlogL20 : 20 ≤ Real.log E.L := by
    have h := Real.log_le_log (Real.exp_pos 20) hL
    rwa [Real.log_exp] at h
  have hLpos : 0 < E.L := lt_of_lt_of_le (Real.exp_pos 20) hL
  have hL2 : 2 ≤ E.L := by
    have : (2 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    exact this.trans hL
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set M := ⌊E.L / Real.log 2⌋₊
  have hM1 : 1 ≤ M := by
    refine Nat.one_le_iff_ne_zero.mpr ?_
    rw [ne_eq, Nat.floor_eq_zero]
    push Not
    rw [one_le_div hlog2_pos]
    linarith
  set D : ℕ → Finset ℕ := fun m => (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have hQ_sub : E.Q ⊆ (Finset.Icc 1 M).biUnion D := by
    intro p hp
    obtain ⟨hpr, hple, hpL, _⟩ := E.Q_prime hp
    have hp_gt2 : 2 < p := by
      have h2_lt : (2 : ℝ) < E.L ^ (100 : ℝ) := by
        have h1 : (2 : ℝ) ^ (100 : ℝ) ≤ E.L ^ (100 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hL2 (by norm_num)
        have h2 : (2 : ℝ) < (2 : ℝ) ^ (100 : ℝ) := by
          rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        exact lt_of_lt_of_le h2 h1
      have : (2 : ℝ) < (p : ℝ) := lt_trans h2_lt hpL
      exact_mod_cast this
    set m := Nat.log 2 p
    have hm1 : 1 ≤ m :=
      Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 1 ≤ p)
    have hpow_le : 2 ^ m ≤ p := Nat.pow_log_le_self 2 hpr.ne_zero
    have hpow_lt : 2 ^ m < p := by
      refine lt_of_le_of_ne hpow_le ?_
      intro hEq
      have hdvd : 2 ∣ p := by
        rw [← hEq]
        exact dvd_pow_self 2 (by omega)
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp hdvd).symm
      omega
    have hlt_pow : p < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hm_le : m ≤ M := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hlog2_pos]
      have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ Real.exp E.L :=
        (by exact_mod_cast hpow_le : ((2 ^ m : ℕ) : ℝ) ≤ (p : ℝ)).trans hple
      have hlog := Real.log_le_log (by positivity) h2m_le
      rw [Real.log_exp, Nat.cast_pow, Real.log_pow] at hlog
      simpa using hlog
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpow_lt, le_of_lt hlt_pow⟩, hpr⟩⟩
  have hsum_le : ∑ p ∈ E.Q, (p : ℝ)⁻¹ ≤ ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ D m, (p : ℝ)⁻¹ := by
    calc ∑ p ∈ E.Q, (p : ℝ)⁻¹
        ≤ ∑ p ∈ (Finset.Icc 1 M).biUnion D, (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p)
      _ ≤ ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ D m, (p : ℝ)⁻¹ :=
          sum_biUnion_le_nn (Finset.Icc 1 M) D (fun p => (p : ℝ)⁻¹)
            (fun p => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hdyadic : ∀ m ∈ Finset.Icc 1 M, ∑ p ∈ D m, (p : ℝ)⁻¹ ≤ 2 * (m : ℝ)⁻¹ := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hcardR : (m : ℝ) * ((D m).card : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast dyadic_primes_card_le m
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have h2pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    calc ∑ p ∈ D m, (p : ℝ)⁻¹
        ≤ ∑ _p ∈ D m, ((2 ^ m : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : 2 ^ m < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          exact inv_anti₀ h2pos (by exact_mod_cast le_of_lt hgt)
      _ = ((D m).card : ℝ) * ((2 ^ m : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (m : ℝ)⁻¹ := by
          rw [mul_inv_le_iff₀ h2pos]
          rw [show 2 * (m : ℝ)⁻¹ * ((2 ^ m : ℕ) : ℝ) = (2 * ((2 ^ m : ℕ) : ℝ)) / (m : ℝ) by ring,
            le_div_iff₀ hmpos, mul_comm]
          exact hcardR
  have hM_le : (M : ℝ) ≤ 2 * E.L := by
    have h1 : (M : ℝ) ≤ E.L / Real.log 2 := Nat.floor_le (div_nonneg hLpos.le hlog2_pos.le)
    have h2 : E.L / Real.log 2 ≤ 2 * E.L := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    exact h1.trans h2
  have hlogM : Real.log (M : ℝ) ≤ Real.log 2 + Real.log E.L := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    calc Real.log (M : ℝ) ≤ Real.log (2 * E.L) := Real.log_le_log hMpos hM_le
      _ = Real.log 2 + Real.log E.L := Real.log_mul (by norm_num) hLpos.ne'
  calc ∑ p ∈ E.Q, (p : ℝ)⁻¹
      ≤ ∑ m ∈ Finset.Icc 1 M, 2 * (m : ℝ)⁻¹ := hsum_le.trans (Finset.sum_le_sum hdyadic)
    _ = 2 * ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (1 + Real.log (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le M hM1) (by norm_num)
    _ ≤ 2 * (1 + Real.log 2 + Real.log E.L) := by linarith
    _ ≤ 4 * Real.log E.L := by linarith

private lemma S_le_exp (E : EnvData) (hL : Real.exp 20 ≤ E.L) :
    E.S ≤ Real.exp (16 * Real.log E.L) := by
  calc E.S = ∏ p ∈ E.Q, (1 + 4 / (p : ℝ)) := rfl
    _ ≤ ∏ p ∈ E.Q, Real.exp (4 / (p : ℝ)) :=
        EnvData.prod_le_prod_nn E.Q _ _ (fun _ _ => by positivity) fun p _ => by
          linarith [Real.add_one_le_exp (4 / (p : ℝ))]
    _ = Real.exp (∑ p ∈ E.Q, 4 / (p : ℝ)) := (Real.exp_sum _ _).symm
    _ = Real.exp (4 * ∑ p ∈ E.Q, (p : ℝ)⁻¹) := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ Real.exp (16 * Real.log E.L) := Real.exp_le_exp.mpr (by linarith [sum_inv_Q_le E hL])

private lemma Q_card_le_exp (E : EnvData) : (E.Q.card : ℝ) ≤ Real.exp E.L := by
  have hsub : E.Q ⊆ Finset.Icc 1 ⌊Real.exp E.L⌋₊ := by
    intro p hp
    obtain ⟨hle, hpr, _, _⟩ := E.mem_Q_iff.mp hp
    exact Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩
  have hle : E.Q.card ≤ ⌊Real.exp E.L⌋₊ := by
    calc E.Q.card ≤ (Finset.Icc 1 ⌊Real.exp E.L⌋₊).card := Finset.card_le_card hsub
      _ = ⌊Real.exp E.L⌋₊ := by simp
  exact (by exact_mod_cast hle : (E.Q.card : ℝ) ≤ (⌊Real.exp E.L⌋₊ : ℝ)).trans
    (Nat.floor_le (Real.exp_pos _).le)

private lemma D_card_le_exp (E : EnvData) : (E.D.card : ℝ) ≤ Real.exp (2 * E.L) := by
  have hsub : E.D ⊆ Finset.Icc 1 ⌊Real.exp (2 * E.L)⌋₊ := by
    intro d hd
    obtain ⟨_, _, hpos, hle, _⟩ := E.D_mem_primeFactors hd
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hle⟩
  have hle : E.D.card ≤ ⌊Real.exp (2 * E.L)⌋₊ := by
    calc E.D.card ≤ (Finset.Icc 1 ⌊Real.exp (2 * E.L)⌋₊).card := Finset.card_le_card hsub
      _ = ⌊Real.exp (2 * E.L)⌋₊ := by simp
  exact (by exact_mod_cast hle : (E.D.card : ℝ) ≤ (⌊Real.exp (2 * E.L)⌋₊ : ℝ)).trans
    (Nat.floor_le (Real.exp_pos _).le)

private lemma J_le_logL (E : EnvData) : (E.J : ℝ) ≤ Real.log E.L := by
  have hW : (1 : ℝ) ≤ 1200 * E.W := by linarith [E.hW]
  exact E.hJU.trans (div_le_self (Real.log_nonneg E.hL1) hW)

private lemma twoW_le_logL (E : EnvData) : 2 * E.W ≤ Real.log E.L := by
  have hWpos : 0 < E.W := by linarith [E.hW]
  have h1 : (1 : ℝ) ≤ (E.J : ℝ) := by exact_mod_cast E.hJ1
  have h2 := E.hJU
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1200 * E.W)] at h2
  nlinarith

private lemma bins_card_le (E : EnvData) : (E.bins.card : ℝ) ≤ 101 * E.L ^ 2 := by
  have hLpos : 0 < E.L := lt_of_lt_of_le zero_lt_one E.hL1
  have hη : 100 * E.L / E.η = 100 * E.L * Real.exp (E.J : ℝ) := by
    unfold EnvData.η
    rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  have hexpJ : Real.exp (E.J : ℝ) ≤ E.L := by
    calc Real.exp (E.J : ℝ) ≤ Real.exp (Real.log E.L) := Real.exp_le_exp.mpr (J_le_logL E)
      _ = E.L := Real.exp_log hLpos
  have hcard : E.bins.card = ⌊100 * E.L / E.η⌋₊ + 1 := by
    unfold EnvData.bins
    simp
  have hfl : (⌊100 * E.L / E.η⌋₊ : ℝ) ≤ 100 * E.L / E.η :=
    Nat.floor_le (div_nonneg (by positivity) (Real.exp_pos _).le)
  have h1 : 100 * E.L / E.η ≤ 100 * E.L ^ 2 := by
    rw [hη]
    nlinarith [hexpJ, hLpos]
  rw [hcard, Nat.cast_add, Nat.cast_one]
  nlinarith [E.hL1]

private lemma T_inv_le_exp (E : EnvData) (j : ℕ) :
    (E.T j)⁻¹ ≤ Real.exp (-(E.L ^ (1000 : ℝ))) := by
  have hLA : E.L ^ (1000 : ℝ) ≤ E.L ^ E.A := Real.rpow_le_rpow_of_exponent_le E.hL1 E.hA
  have hTge : Real.exp (E.L ^ (1000 : ℝ)) ≤ E.T j :=
    (Real.exp_le_exp.mpr hLA).trans (E.hX.trans (E.T_ge_X j))
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hTge

private lemma T_pos (E : EnvData) (j : ℕ) : 0 < E.T j :=
  lt_of_lt_of_le (Real.exp_pos _) (E.hX.trans (E.T_ge_X j))

private lemma SV_ge_one (E : EnvData) : 1 ≤ E.S * E.V := by
  have hV : 1 ≤ E.V := (one_le_pow₀ (by linarith [E.hW] : 1 ≤ E.W)).trans E.V_ge_W_pow
  nlinarith [E.S_ge_one]

private lemma log_le_rpow_div (x α : ℝ) (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma sum_res_class_inv_le (R : Finset ℕ) (p₀ : ℕ) (M_lb M_ub : ℝ)
    (hMlb : 0 < M_lb) (hMub : 1 ≤ M_ub) (hp₀_pos : 1 ≤ p₀) (hp₀ : M_lb ≤ (p₀ : ℝ))
    (hR : ∀ p ∈ R, M_lb ≤ (p : ℝ) ∧ (p : ℝ) ≤ M_ub)
    (hcong : ∀ p₁ ∈ R, ∀ p₂ ∈ R, (p₀ : ℤ) ∣ (p₁ : ℤ) - (p₂ : ℤ)) :
    ∑ p ∈ R, (p : ℝ)⁻¹ ≤ M_lb⁻¹ * (2 + Real.log M_ub) := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]
    have hlog_nn : 0 ≤ Real.log M_ub := Real.log_nonneg hMub
    positivity
  set r₀ := R.min' hne
  have hr₀ : r₀ ∈ R := Finset.min'_mem R hne
  set K := ⌊M_ub⌋₊
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    rw [ne_eq, Nat.floor_eq_zero]; push Not; exact hMub)
  have hsub : R ⊆ (Finset.range (K + 1)).image (fun k => r₀ + k * p₀) := by
    intro p hp
    have hle : r₀ ≤ p := Finset.min'_le R p hp
    have hdiff : (p₀ : ℤ) ∣ (p : ℤ) - (r₀ : ℤ) := hcong p hp r₀ hr₀
    have hdiffN : p₀ ∣ p - r₀ := by
      have hcast : ((p - r₀ : ℕ) : ℤ) = (p : ℤ) - (r₀ : ℤ) := Int.ofNat_sub hle
      rw [← hcast] at hdiff
      exact Int.ofNat_dvd.mp hdiff
    obtain ⟨k, hk⟩ := hdiffN
    have hpK : p ≤ K := Nat.le_floor (hR p hp).2
    have hk_le : k ≤ K := by
      have h1 : k ≤ p₀ * k := Nat.le_mul_of_pos_left k (by omega)
      omega
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by rw [mul_comm k p₀]; omega⟩
  have hinj : Set.InjOn (fun k : ℕ => r₀ + k * p₀) (Finset.range (K + 1) : Set ℕ) := by
    intro a _ b _ hEq
    have h1 : a * p₀ = b * p₀ := Nat.add_left_cancel hEq
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₀) h1
  have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 K := by simp
  have hsum_img : ∑ p ∈ R, (p : ℝ)⁻¹ ≤
      (r₀ : ℝ)⁻¹ + ∑ k ∈ Finset.Icc 1 K, ((r₀ + k * p₀ : ℕ) : ℝ)⁻¹ := by
    calc ∑ p ∈ R, (p : ℝ)⁻¹
        ≤ ∑ p ∈ (Finset.range (K + 1)).image (fun k => r₀ + k * p₀), (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.range (K + 1), ((r₀ + k * p₀ : ℕ) : ℝ)⁻¹ := Finset.sum_image hinj
      _ = (r₀ : ℝ)⁻¹ + ∑ k ∈ Finset.Icc 1 K, ((r₀ + k * p₀ : ℕ) : ℝ)⁻¹ := by
          rw [hrange, Finset.sum_insert h0not]; simp
  have hr₀_inv : (r₀ : ℝ)⁻¹ ≤ M_lb⁻¹ := inv_anti₀ hMlb (hR r₀ hr₀).1
  have hk_term : ∀ k ∈ Finset.Icc 1 K, ((r₀ + k * p₀ : ℕ) : ℝ)⁻¹ ≤ M_lb⁻¹ * (k : ℝ)⁻¹ := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hden : M_lb * (k : ℝ) ≤ ((r₀ + k * p₀ : ℕ) : ℝ) := by
      push_cast
      have h1 : M_lb * (k : ℝ) ≤ (p₀ : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hp₀ hkpos.le
      nlinarith [Nat.cast_nonneg (α := ℝ) r₀]
    calc ((r₀ + k * p₀ : ℕ) : ℝ)⁻¹ ≤ (M_lb * (k : ℝ))⁻¹ :=
          inv_anti₀ (mul_pos hMlb hkpos) hden
      _ = M_lb⁻¹ * (k : ℝ)⁻¹ := mul_inv M_lb (k : ℝ)
  have hlogK : Real.log (K : ℝ) ≤ Real.log M_ub :=
    Real.log_le_log (by exact_mod_cast hK1) (Nat.floor_le (by linarith))
  calc ∑ p ∈ R, (p : ℝ)⁻¹
      ≤ M_lb⁻¹ + ∑ k ∈ Finset.Icc 1 K, M_lb⁻¹ * (k : ℝ)⁻¹ := by
        have h1 := Finset.sum_le_sum hk_term
        linarith
    _ = M_lb⁻¹ * (1 + ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹) := by rw [← Finset.mul_sum]; ring
    _ ≤ M_lb⁻¹ * (1 + (1 + Real.log (K : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith [sum_inv_Icc_le K hK1]) (inv_nonneg.mpr hMlb.le)
    _ ≤ M_lb⁻¹ * (2 + Real.log M_ub) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hMlb.le)

end ElementaryHelpers

section Decoupling

private lemma decouple_inner_sum (E : EnvData) (j n : ℕ)
    (hQdeg : (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L)
    (hPdeg : (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ)) :
    ∑ e ∈ E.binPairs j, (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) := by
  have hsub : E.binPairs j ⊆ E.D ×ˢ (E.Q.powerset.image padProd) := fun e he =>
    (Finset.mem_filter.mp he).1
  have h1 : ∑ e ∈ E.binPairs j, (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      (∑ d ∈ E.D, env d (n : ℤ)) *
      (∑ q ∈ E.Q.powerset.image padProd, if q ∣ n then uW q else 0) := by
    calc ∑ e ∈ E.binPairs j, (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) else 0)
        ≤ ∑ e ∈ E.D ×ˢ (E.Q.powerset.image padProd),
            (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => by
            split_ifs
            · exact mul_nonneg (EnvData.uW_nonneg _) (EnvData.env_nonneg _ _)
            · exact le_rfl
      _ = (∑ d ∈ E.D, env d (n : ℤ)) *
          (∑ q ∈ E.Q.powerset.image padProd, if q ∣ n then uW q else 0) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
  have hQfac : ∑ q ∈ E.Q.powerset.image padProd, (if q ∣ n then uW q else 0) ≤
      Real.exp (800 * Real.log E.L) := by
    rw [Finset.sum_image (fun s hs t ht hEq => E.padProd_injOn hs ht hEq)]
    set Qn := E.Q.filter (fun p : ℕ => (p : ℤ) ∣ (n : ℤ))
    have hQn_sub : Qn.powerset ⊆ E.Q.powerset :=
      Finset.powerset_mono.mpr (Finset.filter_subset _ _)
    have hsum_eq : ∑ qS ∈ E.Q.powerset, (if padProd qS ∣ n then uW (padProd qS) else 0) =
        ∑ qS ∈ Qn.powerset, (4 : ℝ) ^ qS.card := by
      rw [← Finset.sum_subset hQn_sub]
      · refine Finset.sum_congr rfl fun qS hqS => ?_
        have hqsub : qS ⊆ E.Q := Finset.mem_powerset.mp (hQn_sub hqS)
        have hqQn : qS ⊆ Qn := Finset.mem_powerset.mp hqS
        have hdvd : padProd qS ∣ n := by
          rw [← Int.ofNat_dvd, E.padProd_dvd_iff hqsub]
          intro p hp; exact (Finset.mem_filter.mp (hqQn hp)).2
        rw [ite_eq_left hdvd, uW, E.padProd_primeFactors hqsub]
      · intro qS hqS hnot
        have hqsub : qS ⊆ E.Q := Finset.mem_powerset.mp hqS
        have hndvd : ¬padProd qS ∣ n := by
          intro hdvd
          rw [← Int.ofNat_dvd, E.padProd_dvd_iff hqsub] at hdvd
          apply hnot
          rw [Finset.mem_powerset]
          intro p hp
          exact Finset.mem_filter.mpr ⟨hqsub hp, hdvd p hp⟩
        rw [ite_eq_right hndvd]
    have hpow5 : ∑ qS ∈ Qn.powerset, (4 : ℝ) ^ qS.card = (5 : ℝ) ^ deg E.Q (n : ℤ) := by
      have hprod := Finset.prod_add (s := Qn) (f := fun _ => (4 : ℝ)) (g := fun _ => (1 : ℝ))
      simp only [Finset.prod_const_one, mul_one, Finset.prod_const] at hprod
      rw [← hprod, show (4 : ℝ) + 1 = 5 by norm_num, deg]
    have h5le : (5 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [hsum_eq, hpow5]
    calc (5 : ℝ) ^ deg E.Q (n : ℤ)
        ≤ (Real.exp 2) ^ deg E.Q (n : ℤ) := pow_le_pow_left₀ (by norm_num) h5le _
      _ = Real.exp (2 * (deg E.Q (n : ℤ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (800 * Real.log E.L) := Real.exp_le_exp.mpr (by linarith)
  have hDfac : ∑ d ∈ E.D, env d (n : ℤ) ≤ Real.exp ((Real.log E.L) ^ 2) := by
    unfold EnvData.D
    rw [Finset.sum_image (fun t₁ _ t₂ _ h => E.D_tuple_inj h)]
    have hpf_env : ∀ t : (i : Fin E.J) → E.bands i,
        env (∏ i : Fin E.J, (t i : ℕ)) (n : ℤ) =
        ∏ i : Fin E.J, ((if ((t i : ℕ) : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0) + ((t i : ℕ) : ℝ)⁻¹) := by
      intro t
      have hpr : ∀ i : Fin E.J, Nat.Prime (t i : ℕ) := fun i => (E.hband i _ (t i).2).1
      have hne : ∀ i j : Fin E.J, i ≠ j → (t i : ℕ) ≠ (t j : ℕ) := by
        intro i j hij hEq
        exact Finset.disjoint_left.mp (E.hdisj i j hij) (t i).2 (hEq ▸ (t j).2)
      have hpf : ∀ s : Finset (Fin E.J),
          (∏ i ∈ s, (t i : ℕ)).primeFactors = s.image (fun i => (t i : ℕ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hs0 : ∏ i ∈ s, (t i : ℕ) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]; exact fun i _ => (hpr i).ne_zero
          rw [Finset.prod_insert ha, Nat.primeFactors_mul (hpr a).ne_zero hs0,
            (hpr a).primeFactors, ih, Finset.image_insert, Finset.singleton_union]
      unfold env
      rw [hpf Finset.univ, Finset.prod_image]
      intro i _ j _ hEq
      by_contra hij; exact hne i j hij hEq
    simp_rw [hpf_env]
    rw [(Fintype.prod_sum (fun (i : Fin E.J) (p : E.bands i) =>
      (if ((p : ℕ) : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0) + ((p : ℕ) : ℝ)⁻¹)).symm]
    have hband_le : ∀ i : Fin E.J,
        ∑ p : E.bands i, ((if ((p : ℕ) : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0) + ((p : ℕ) : ℝ)⁻¹) ≤
        Real.exp (Real.log E.L) := by
      intro i
      rw [Finset.sum_coe_sort (E.bands i)
        (fun p => (if (p : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0) + (p : ℝ)⁻¹),
        Finset.sum_add_distrib, Finset.sum_boole]
      have hsubP : E.bands i ⊆ E.P := fun p hp => E.P_mem_iff.mpr ⟨i, hp⟩
      have hdeg_le : ((((E.bands i).filter (fun p : ℕ => (p : ℤ) ∣ (n : ℤ))).card : ℕ) : ℝ) ≤
          (deg E.P (n : ℤ) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hsubP))
      have hmass := (E.hmass i).2
      have hWJ : 8 * E.W * (E.J : ℝ) ≤ Real.log E.L := by
        have hWpos : 0 < E.W := by linarith [E.hW]
        have h := mul_le_mul_of_nonneg_left E.hJU hWpos.le
        have hEq : E.W * (Real.log E.L / (1200 * E.W)) = Real.log E.L / 1200 := by
          field_simp [hWpos.ne']
        have hlog_nn : 0 ≤ Real.log E.L := Real.log_nonneg E.hL1
        linarith
      have hJ1 : (1 : ℝ) ≤ (E.J : ℝ) := by exact_mod_cast E.hJ1
      have hW0 : 0 ≤ E.W := by linarith [E.hW]
      have h8 : 6 * E.W * (E.J : ℝ) + 2 * E.W ≤ 8 * E.W * (E.J : ℝ) := by nlinarith
      have hexp := Real.add_one_le_exp (Real.log E.L)
      linarith
    calc ∏ i : Fin E.J,
          ∑ p : E.bands i, ((if ((p : ℕ) : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0) + ((p : ℕ) : ℝ)⁻¹)
        ≤ ∏ _i : Fin E.J, Real.exp (Real.log E.L) :=
          EnvData.prod_le_prod_nn Finset.univ _ _
            (fun i _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            (fun i _ => hband_le i)
      _ = Real.exp ((E.J : ℝ) * Real.log E.L) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      _ ≤ Real.exp ((Real.log E.L) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hlog_nn : 0 ≤ Real.log E.L := Real.log_nonneg E.hL1
          nlinarith [J_le_logL E]
  have hDnn : 0 ≤ ∑ d ∈ E.D, env d (n : ℤ) := Finset.sum_nonneg fun _ _ => EnvData.env_nonneg _ _
  have hQnn : 0 ≤ ∑ q ∈ E.Q.powerset.image padProd, (if q ∣ n then uW q else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs; exact EnvData.uW_nonneg _; exact le_rfl
  calc ∑ e ∈ E.binPairs j, (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) else 0)
      ≤ (∑ d ∈ E.D, env d (n : ℤ)) *
        (∑ q ∈ E.Q.powerset.image padProd, if q ∣ n then uW q else 0) := h1
    _ ≤ Real.exp ((Real.log E.L) ^ 2) * Real.exp (800 * Real.log E.L) :=
        mul_le_mul hDfac hQfac hQnn (Real.exp_pos _).le
    _ = Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) := by
        rw [← Real.exp_add]; ring_nf

end Decoupling

section WalkSetup

private noncomputable def QtruncSet (E : EnvData) : Finset (Finset ℕ) :=
  E.Q.powerset.filter (fun s => (s.card : ℝ) ≤ 100 * Real.log E.L)

private abbrev TupleD (E : EnvData) := (b : Fin E.J) → ↥(E.bands b)

private abbrev Step (E : EnvData) := Bool × TupleD E × ↥(QtruncSet E)

private def tupleProd (E : EnvData) (t : TupleD E) : ℕ :=
  ∏ b : Fin E.J, (t b : ℕ)

private def tupleSet (E : EnvData) (t : TupleD E) : Finset ℕ :=
  Finset.univ.image (fun b : Fin E.J => (t b : ℕ))

private def stepRaw (E : EnvData) (s : Step E) : Bool × (ℕ × ℕ) :=
  (s.1, (tupleProd E s.2.1, padProd s.2.2.1))

private def walkRaw (E : EnvData) {m : ℕ} (f : Fin m → Step E) : List (Bool × (ℕ × ℕ)) :=
  List.ofFn (fun i => stepRaw E (f i))

private def walkUP (E : EnvData) {m : ℕ} (f : Fin m → Step E) : Finset ℕ :=
  Finset.univ.biUnion (fun i : Fin m => tupleSet E (f i).2.1)

private def walkUQ (E : EnvData) {m : ℕ} (f : Fin m → Step E) : Finset ℕ :=
  Finset.univ.biUnion (fun i : Fin m => (f i).2.2.1)

private def walkMod (E : EnvData) {m : ℕ} (f : Fin m → Step E) : ℕ :=
  (∏ p ∈ walkUP E f, p) * (∏ q ∈ walkUQ E f, q)

private def walkMatch (E : EnvData) {m : ℕ} (f : Fin m → Step E) (n : ℤ) : Prop :=
  ∀ i : Fin m,
    (((tupleProd E (f i).2.1 * padProd (f i).2.2.1 : ℕ) : ℤ) ∣
      n + (((walkRaw E f).take i.val).map E.disp).sum)

private lemma tuple_inj (E : EnvData) (t : TupleD E) :
    Function.Injective (fun b : Fin E.J => (t b : ℕ)) := by
  intro b₁ b₂ hEq
  dsimp only at hEq
  by_contra hne
  exact Finset.disjoint_left.mp (E.hdisj b₁ b₂ hne) (t b₁).2 (hEq ▸ (t b₂).2)

private lemma tupleProd_primeFactors (E : EnvData) (t : TupleD E) :
    (tupleProd E t).primeFactors = tupleSet E t := by
  have hpr : ∀ b : Fin E.J, Nat.Prime (t b : ℕ) := fun b => (E.hband b _ (t b).2).1
  have haux : ∀ s : Finset (Fin E.J),
      (∏ b ∈ s, (t b : ℕ)).primeFactors = s.image (fun b => (t b : ℕ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hs0 : ∏ b ∈ s, (t b : ℕ) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; exact fun b _ => (hpr b).ne_zero
      rw [Finset.prod_insert ha, Nat.primeFactors_mul (hpr a).ne_zero hs0,
        (hpr a).primeFactors, ih, Finset.image_insert, Finset.singleton_union]
  exact haux Finset.univ

private lemma tupleSet_sub_P (E : EnvData) (t : TupleD E) : tupleSet E t ⊆ E.P := by
  intro p hp
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hp
  exact E.P_mem_iff.mpr ⟨b, (t b).2⟩

private lemma tupleSet_card (E : EnvData) (t : TupleD E) : (tupleSet E t).card = E.J := by
  unfold tupleSet
  rw [Finset.card_image_of_injective _ (tuple_inj E t), Finset.card_univ, Fintype.card_fin]

private lemma walkUP_sub_P (E : EnvData) {m : ℕ} (f : Fin m → Step E) : walkUP E f ⊆ E.P := by
  intro p hp
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
  exact tupleSet_sub_P E (f i).2.1 hi

private lemma walkUQ_sub_Q (E : EnvData) {m : ℕ} (f : Fin m → Step E) : walkUQ E f ⊆ E.Q := by
  intro q hq
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp (f i).2.2.2).1 hi

private lemma walkMod_eq_union (E : EnvData) {m : ℕ} (f : Fin m → Step E) :
    walkMod E f = ∏ p ∈ walkUP E f ∪ walkUQ E f, p := by
  have hdisj : Disjoint (walkUP E f) (walkUQ E f) :=
    E.disjoint_Q_P.symm.mono (walkUP_sub_P E f) (walkUQ_sub_Q E f)
  unfold walkMod
  rw [Finset.prod_union hdisj]

private lemma walkMod_pos (E : EnvData) {m : ℕ} (f : Fin m → Step E) : 0 < walkMod E f := by
  rw [walkMod_eq_union]
  refine Finset.prod_pos fun p hp => ?_
  rcases Finset.mem_union.mp hp with hP | hQ
  · exact (E.P_prime (walkUP_sub_P E f hP)).1.pos
  · exact (E.Q_prime (walkUQ_sub_Q E f hQ)).1.pos

private lemma walkUP_card_le (E : EnvData) {m : ℕ} (f : Fin m → Step E) :
    (walkUP E f).card ≤ m * E.J := by
  calc (walkUP E f).card
      ≤ ∑ i : Fin m, (tupleSet E (f i).2.1).card := Finset.card_biUnion_le
    _ = ∑ _i : Fin m, E.J := Finset.sum_congr rfl fun i _ => tupleSet_card E (f i).2.1
    _ = m * E.J := by simp

private lemma walkUQ_card_le (E : EnvData) {m : ℕ} (f : Fin m → Step E) :
    (walkUQ E f).card ≤ m * ⌊100 * Real.log E.L⌋₊ := by
  calc (walkUQ E f).card
      ≤ ∑ i : Fin m, (f i).2.2.1.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, ⌊100 * Real.log E.L⌋₊ :=
        Finset.sum_le_sum fun i _ => Nat.le_floor (Finset.mem_filter.mp (f i).2.2.2).2
    _ = m * ⌊100 * Real.log E.L⌋₊ := by simp

private lemma card_Icc_walkMatch_le (E : EnvData) {m : ℕ} (f : Fin m → Step E) (N : ℕ) :
    (((Finset.Icc 1 N).filter (fun n : ℕ => walkMatch E f (n : ℤ))).card : ℝ) ≤
      (N : ℝ) / (walkMod E f : ℝ) + 1 := by
  set Sset := (Finset.Icc 1 N).filter (fun n : ℕ => walkMatch E f (n : ℤ))
  rcases Sset.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  set n₀ := Sset.min' hne
  have hn₀ : n₀ ∈ Sset := Finset.min'_mem Sset hne
  have hMpos : 0 < walkMod E f := walkMod_pos E f
  have hUpr : ∀ p ∈ walkUP E f ∪ walkUQ E f, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hP | hQ
    · exact (E.P_prime (walkUP_sub_P E f hP)).1
    · exact (E.Q_prime (walkUQ_sub_Q E f hQ)).1
  have hsub : Sset ⊆ (Finset.range (N / walkMod E f + 1)).image (fun k => n₀ + k * walkMod E f) := by
    intro n hn
    have hge : n₀ ≤ n := Finset.min'_le Sset n hn
    have hmn : walkMatch E f (n : ℤ) := (Finset.mem_filter.mp hn).2
    have hmn₀ : walkMatch E f (n₀ : ℤ) := (Finset.mem_filter.mp hn₀).2
    have hdiff : ((walkMod E f : ℕ) : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) := by
      rw [walkMod_eq_union, prod_primes_dvd_iff hUpr]
      intro p hp
      rcases Finset.mem_union.mp hp with hP | hQ
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hP
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hi
        have hpd : ((f i).2.1 b : ℕ) ∣ tupleProd E (f i).2.1 :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
        have hpmul : (((f i).2.1 b : ℕ) : ℤ) ∣
            ((tupleProd E (f i).2.1 * padProd (f i).2.2.1 : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left hpd _)
        have h1 := hpmul.trans (hmn i)
        have h2 := hpmul.trans (hmn₀ i)
        simpa using dvd_sub h1 h2
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hQ
        have hpq : p ∣ padProd (f i).2.2.1 := Finset.dvd_prod_of_mem _ hi
        have hpmul : (p : ℤ) ∣ ((tupleProd E (f i).2.1 * padProd (f i).2.2.1 : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hpq _)
        have h1 := hpmul.trans (hmn i)
        have h2 := hpmul.trans (hmn₀ i)
        simpa using dvd_sub h1 h2
    have hdiffN : walkMod E f ∣ n - n₀ := by
      have : ((n - n₀ : ℕ) : ℤ) = (n : ℤ) - (n₀ : ℤ) := Int.ofNat_sub hge
      rw [← this] at hdiff
      exact Int.ofNat_dvd.mp hdiff
    obtain ⟨k, hk⟩ := hdiffN
    have hn_le : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hn0_pos : 1 ≤ n₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₀).1).1
    have hk_lt : k < N / walkMod E f + 1 := by
      have hkm : walkMod E f * k ≤ N := by omega
      have : k ≤ N / walkMod E f := (Nat.le_div_iff_mul_le hMpos).mpr (by linarith)
      omega
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, by rw [mul_comm k (walkMod E f)]; omega⟩
  have hcard : Sset.card ≤ N / walkMod E f + 1 :=
    (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  have hcast : (Sset.card : ℝ) ≤ ((N / walkMod E f : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hdiv : ((N / walkMod E f : ℕ) : ℝ) ≤ (N : ℝ) / (walkMod E f : ℝ) := Nat.cast_div_le
  linarith

private lemma lift_rare_walk (E : EnvData) (j : ℕ) (n : ℤ) (hr : E.rare j n) :
    ∃ k : ℕ, 2 ≤ k ∧ k + 1 ≤ ⌊E.L ^ (1 / 10 : ℝ)⌋₊ ∧
      ∃ f : Fin (k + 1) → Step E, E.fwdProhib (walkRaw E f) ∧ walkMatch E f n := by
  obtain ⟨w, hfwd, -, hsteps⟩ := hr
  have hlen3 : 3 ≤ w.length := hfwd.1
  have hlenU : w.length ≤ ⌊E.L ^ (1 / 10 : ℝ)⌋₊ := hfwd.2.1
  set k := w.length - 1
  have hk2 : 2 ≤ k := by omega
  have hk1 : k + 1 = w.length := by omega
  have hstep_lift : ∀ i : Fin (k + 1), ∃ s : Step E, stepRaw E s = w[i.val]'(by omega) := by
    intro i
    set x := w[i.val]'(by omega)
    have hxmem : x.2 ∈ E.binPairs j := (hsteps ⟨i.val, by omega⟩).1
    rw [EnvData.binPairs, Finset.mem_filter, Finset.mem_product] at hxmem
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hxmem.1.1
    obtain ⟨qS, hqS_mem, hqEq⟩ := Finset.mem_image.mp hxmem.1.2
    have hq_pf : x.2.2.primeFactors = qS := by
      rw [← hqEq]; exact E.padProd_primeFactors (Finset.mem_powerset.mp hqS_mem)
    have hqS_trunc : qS ∈ QtruncSet E :=
      Finset.mem_filter.mpr ⟨hqS_mem, hq_pf ▸ hxmem.2.1⟩
    refine ⟨(x.1, t, ⟨qS, hqS_trunc⟩), ?_⟩
    unfold stepRaw tupleProd
    ext
    · rfl
    · exact ht
    · exact hqEq
  let f : Fin (k + 1) → Step E := fun i => Classical.choose (hstep_lift i)
  have hf_eq : ∀ i : Fin (k + 1), stepRaw E (f i) = w[i.val]'(by omega) :=
    fun i => Classical.choose_spec (hstep_lift i)
  have hraw : walkRaw E f = w := by
    refine List.ext_getElem (by simp [walkRaw, hk1]) fun i hi1 hi2 => ?_
    simp only [walkRaw, List.getElem_ofFn]
    exact hf_eq ⟨i, by omega⟩
  refine ⟨k, hk2, by omega, f, hraw.symm ▸ hfwd, fun i => ?_⟩
  have hstepi := (hsteps ⟨i.val, by omega⟩).2
  have hrawi := hf_eq i
  have h1 : tupleProd E (f i).2.1 = (w[i.val]'(by omega)).2.1 := congrArg (fun p => p.2.1) hrawi
  have h2 : padProd (f i).2.2.1 = (w[i.val]'(by omega)).2.2 := congrArg (fun p => p.2.2) hrawi
  rw [hraw, h1, h2]
  exact hstepi

end WalkSetup

section WalkInduction

private def snocEquiv (α : Type*) (k : ℕ) : (Fin k → α) × α ≃ (Fin (k + 1) → α) where
  toFun p i := if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2
  invFun f := (fun i => f ⟨i.val, by omega⟩, f ⟨k, by omega⟩)
  left_inv p := by
    ext i
    · simp [i.isLt]
    · simp
  right_inv f := by
    ext i
    by_cases h : i.val < k
    · simp [h]
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.val = k by have := i.isLt; omega)
      rw [hi]; simp

private lemma walkRaw_getElem (E : EnvData) {m : ℕ} (f : Fin m → Step E) (i : ℕ)
    (hi : i < (walkRaw E f).length) :
    (walkRaw E f)[i]'hi = stepRaw E (f ⟨i, by simpa [walkRaw] using hi⟩) := by
  change (List.ofFn (fun j => stepRaw E (f j)))[i]'(by simpa [walkRaw] using hi) = _
  rw [List.getElem_ofFn]

private lemma walkRaw_snoc (E : EnvData) {k : ℕ} (g : Fin k → Step E) (s : Step E) :
    walkRaw E (snocEquiv (Step E) k (g, s)) = walkRaw E g ++ [stepRaw E s] := by
  refine List.ext_getElem (by simp [walkRaw]) fun i hi1 hi2 => ?_
  have hlen_g : (walkRaw E g).length = k := by simp [walkRaw]
  have hik1 : i < k + 1 := by simp only [walkRaw, List.length_ofFn] at hi1; exact hi1
  rw [walkRaw_getElem]
  by_cases h : i < k
  · rw [List.getElem_append_left (by omega), walkRaw_getElem]
    simp [snocEquiv, h]
  · rw [List.getElem_append_right (by omega)]
    have hidx : i - (walkRaw E g).length = 0 := by omega
    simp [snocEquiv, h, hidx]

private lemma walkUP_snoc (E : EnvData) {k : ℕ} (g : Fin k → Step E) (s : Step E) :
    walkUP E (snocEquiv (Step E) k (g, s)) = walkUP E g ∪ tupleSet E s.2.1 := by
  ext p
  simp only [walkUP, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i.val < k
    · left; refine ⟨⟨i.val, h⟩, ?_⟩; simpa [snocEquiv, h] using hi
    · right; simpa [snocEquiv, h] using hi
  · rintro (⟨i, hi⟩ | hp)
    · refine ⟨⟨i.val, by omega⟩, ?_⟩; simpa [snocEquiv, i.isLt] using hi
    · refine ⟨⟨k, by omega⟩, ?_⟩; simpa [snocEquiv] using hp

private lemma walkUQ_snoc (E : EnvData) {k : ℕ} (g : Fin k → Step E) (s : Step E) :
    walkUQ E (snocEquiv (Step E) k (g, s)) = walkUQ E g ∪ s.2.2.1 := by
  ext q
  simp only [walkUQ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i.val < k
    · left; refine ⟨⟨i.val, h⟩, ?_⟩; simpa [snocEquiv, h] using hi
    · right; simpa [snocEquiv, h] using hi
  · rintro (⟨i, hi⟩ | hq)
    · refine ⟨⟨i.val, by omega⟩, ?_⟩; simpa [snocEquiv, i.isLt] using hi
    · refine ⟨⟨k, by omega⟩, ?_⟩; simpa [snocEquiv] using hq

private lemma walkMod_snoc_inv (E : EnvData) {k : ℕ} (g : Fin k → Step E) (s : Step E) :
    (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ =
      (walkMod E g : ℝ)⁻¹ *
      (∏ p ∈ tupleSet E s.2.1 \ walkUP E g, (p : ℝ)⁻¹) *
      (∏ q ∈ s.2.2.1 \ walkUQ E g, (q : ℝ)⁻¹) := by
  have hP : ∏ p ∈ walkUP E (snocEquiv (Step E) k (g, s)), p =
      (∏ p ∈ walkUP E g, p) * ∏ p ∈ tupleSet E s.2.1 \ walkUP E g, p := by
    rw [walkUP_snoc, ← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]
  have hQ : ∏ q ∈ walkUQ E (snocEquiv (Step E) k (g, s)), q =
      (∏ q ∈ walkUQ E g, q) * ∏ q ∈ s.2.2.1 \ walkUQ E g, q := by
    rw [walkUQ_snoc, ← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]
  unfold walkMod
  rw [hP, hQ]
  push_cast
  simp only [mul_inv, Finset.prod_inv_distrib]
  ring

private lemma prod_tupleSet_sdiff_inv (E : EnvData) (t : TupleD E) (S : Finset ℕ) :
    ∏ p ∈ tupleSet E t \ S, (p : ℝ)⁻¹ =
      ∏ b : Fin E.J, if (t b : ℕ) ∈ S then (1 : ℝ) else ((t b : ℕ) : ℝ)⁻¹ := by
  have hset : tupleSet E t \ S =
      (Finset.univ.filter (fun b : Fin E.J => (t b : ℕ) ∉ S)).image (fun b => (t b : ℕ)) := by
    ext p
    simp only [tupleSet, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨b, rfl⟩, hnot⟩; exact ⟨b, hnot, rfl⟩
    · rintro ⟨b, hnot, rfl⟩; exact ⟨⟨b, rfl⟩, hnot⟩
  rw [hset, Finset.prod_image (fun b₁ _ b₂ _ h => tuple_inj E t h)]
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : (t b : ℕ) ∈ S
  · simp [hb]
  · simp [hb]

private lemma sum_band_ite_le (E : EnvData) (b : Fin E.J) (S : Finset ℕ) :
    ∑ p : E.bands b, (if (p : ℕ) ∈ S then (1 : ℝ) else ((p : ℕ) : ℝ)⁻¹) ≤
      (S.card : ℝ) + 2 * E.W := by
  rw [Finset.sum_coe_sort (E.bands b) (fun p => if p ∈ S then (1 : ℝ) else (p : ℝ)⁻¹)]
  calc ∑ p ∈ E.bands b, (if p ∈ S then (1 : ℝ) else (p : ℝ)⁻¹)
      ≤ ∑ p ∈ E.bands b, ((if p ∈ S then (1 : ℝ) else 0) + (p : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hp : p ∈ S
        · rw [ite_eq_left hp, ite_eq_left hp]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]
        · rw [ite_eq_right hp, ite_eq_right hp, zero_add]
    _ = (((E.bands b).filter (· ∈ S)).card : ℝ) + ∑ p ∈ E.bands b, (p : ℝ)⁻¹ := by
        rw [Finset.sum_add_distrib, Finset.sum_boole]
    _ ≤ (S.card : ℝ) + 2 * E.W := by
        have hsub : (E.bands b).filter (· ∈ S) ⊆ S := fun p hp => (Finset.mem_filter.mp hp).2
        have hc : (((E.bands b).filter (· ∈ S)).card : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        linarith [(E.hmass b).2]

private lemma sum_tupleD_sdiff_le (E : EnvData) (S : Finset ℕ) :
    ∑ t : TupleD E, ∏ p ∈ tupleSet E t \ S, (p : ℝ)⁻¹ ≤ ((S.card : ℝ) + 2 * E.W) ^ E.J := by
  simp_rw [prod_tupleSet_sdiff_inv E _ S]
  rw [(Fintype.prod_sum (fun (b : Fin E.J) (p : E.bands b) =>
    if (p : ℕ) ∈ S then (1 : ℝ) else ((p : ℕ) : ℝ)⁻¹)).symm]
  calc ∏ b : Fin E.J, ∑ p : E.bands b, (if (p : ℕ) ∈ S then (1 : ℝ) else ((p : ℕ) : ℝ)⁻¹)
      ≤ ∏ _b : Fin E.J, ((S.card : ℝ) + 2 * E.W) :=
        EnvData.prod_le_prod_nn Finset.univ _ _
          (fun b _ => Finset.sum_nonneg fun p _ => by split_ifs <;> positivity)
          (fun b _ => sum_band_ite_le E b S)
    _ = ((S.card : ℝ) + 2 * E.W) ^ E.J := by simp

private lemma sum_Qtrunc_sdiff_le (E : EnvData) (S : Finset ℕ) :
    ∑ qS : ↥(QtruncSet E), ∏ q ∈ qS.1 \ S, (q : ℝ)⁻¹ ≤ (2 : ℝ) ^ S.card * E.S := by
  rw [Finset.sum_coe_sort (QtruncSet E) (fun qS => ∏ q ∈ qS \ S, (q : ℝ)⁻¹)]
  have hsub1 : QtruncSet E ⊆ E.Q.powerset := Finset.filter_subset _ _
  have hsub2 : E.Q.powerset ⊆
      (S.powerset ×ˢ (E.Q \ S).powerset).image (fun p => p.1 ∪ p.2) := by
    intro qS hqS
    have hq : qS ⊆ E.Q := Finset.mem_powerset.mp hqS
    refine Finset.mem_image.mpr ⟨(qS ∩ S, qS \ S), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hq Subset.rfl)⟩
    · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hinj : Set.InjOn (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2)
      ((S.powerset ×ˢ (E.Q \ S).powerset : Finset (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp₁ hp₂
    have h1 : p₁.1 = (p₁.1 ∪ p₁.2) ∩ S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hx; exact ⟨Or.inl hx, hp₁.1 hx⟩
      · rintro ⟨hx | hx, hxS⟩
        · exact hx
        · exact absurd hxS (Finset.mem_sdiff.mp (hp₁.2 hx)).2
    have h2 : p₂.1 = (p₂.1 ∪ p₂.2) ∩ S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hx; exact ⟨Or.inl hx, hp₂.1 hx⟩
      · rintro ⟨hx | hx, hxS⟩
        · exact hx
        · exact absurd hxS (Finset.mem_sdiff.mp (hp₂.2 hx)).2
    have h3 : p₁.2 = (p₁.1 ∪ p₁.2) \ S := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hx; exact ⟨Or.inr hx, (Finset.mem_sdiff.mp (hp₁.2 hx)).2⟩
      · rintro ⟨hx | hx, hxS⟩
        · exact absurd (hp₁.1 hx) hxS
        · exact hx
    have h4 : p₂.2 = (p₂.1 ∪ p₂.2) \ S := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hx; exact ⟨Or.inr hx, (Finset.mem_sdiff.mp (hp₂.2 hx)).2⟩
      · rintro ⟨hx | hx, hxS⟩
        · exact absurd (hp₂.1 hx) hxS
        · exact hx
    exact Prod.ext (by rw [h1, h2, hEq]) (by rw [h3, h4, hEq])
  have hprod_le : ∑ B ∈ (E.Q \ S).powerset, ∏ q ∈ B, (q : ℝ)⁻¹ ≤ E.S := by
    have hadd := Finset.prod_add (s := E.Q \ S) (f := fun q : ℕ => (q : ℝ)⁻¹) (g := fun _ => (1 : ℝ))
    simp only [Finset.prod_const_one, mul_one] at hadd
    rw [← hadd]
    have h1 : ∏ q ∈ E.Q \ S, ((q : ℝ)⁻¹ + 1) ≤ ∏ q ∈ E.Q \ S, (1 + 4 / (q : ℝ)) :=
      EnvData.prod_le_prod_nn _ _ _ (fun _ _ => by positivity) fun q _ => by
        have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
        rw [div_eq_mul_inv]; linarith
    have h2 : ∏ q ∈ E.Q \ S, (1 + 4 / (q : ℝ)) ≤ ∏ q ∈ E.Q, (1 + 4 / (q : ℝ)) := by
      have hge1 : ∀ q ∈ E.Q, (1 : ℝ) ≤ 1 + 4 / (q : ℝ) := fun q _ => by
        have : (0 : ℝ) ≤ 4 / (q : ℝ) := by positivity
        linarith
      have hdisj_si : Disjoint (E.Q \ S) (E.Q ∩ S) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        exact (Finset.mem_sdiff.mp hq1).2 (Finset.mem_inter.mp hq2).2
      have hsplit : ∏ q ∈ E.Q, (1 + 4 / (q : ℝ)) =
          (∏ q ∈ E.Q \ S, (1 + 4 / (q : ℝ))) * ∏ q ∈ E.Q ∩ S, (1 + 4 / (q : ℝ)) := by
        rw [← Finset.prod_union hdisj_si, Finset.sdiff_union_inter]
      rw [hsplit]
      have hnn : 0 ≤ ∏ q ∈ E.Q \ S, (1 + 4 / (q : ℝ)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hinter : 1 ≤ ∏ q ∈ E.Q ∩ S, (1 + 4 / (q : ℝ)) :=
        EnvData.one_le_prod_nn _ _ fun q hq => hge1 q (Finset.mem_inter.mp hq).1
      nlinarith
    exact h1.trans h2
  calc ∑ qS ∈ QtruncSet E, ∏ q ∈ qS \ S, (q : ℝ)⁻¹
      ≤ ∑ qS ∈ E.Q.powerset, ∏ q ∈ qS \ S, (q : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    _ ≤ ∑ qS ∈ (S.powerset ×ˢ (E.Q \ S).powerset).image (fun p => p.1 ∪ p.2), ∏ q ∈ qS \ S, (q : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    _ = ∑ p ∈ S.powerset ×ˢ (E.Q \ S).powerset, ∏ q ∈ (p.1 ∪ p.2) \ S, (q : ℝ)⁻¹ :=
        Finset.sum_image hinj
    _ = ∑ p ∈ S.powerset ×ˢ (E.Q \ S).powerset, ∏ q ∈ p.2, (q : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
        have hsdiff : (p.1 ∪ p.2) \ S = p.2 := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx | hx, hxS⟩
            · exact absurd (hp.1 hx) hxS
            · exact hx
          · intro hx; exact ⟨Or.inr hx, (Finset.mem_sdiff.mp (hp.2 hx)).2⟩
        rw [hsdiff]
    _ = (2 : ℝ) ^ S.card * ∑ B ∈ (E.Q \ S).powerset, ∏ q ∈ B, (q : ℝ)⁻¹ := by
        rw [Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ S.card * E.S := mul_le_mul_of_nonneg_left hprod_le (by positivity)

private noncomputable def stepBound (E : EnvData) (m : ℕ) : ℝ :=
  2 * (((m * E.J : ℕ) : ℝ) + 2 * E.W) ^ E.J * (2 : ℝ) ^ (m * ⌊100 * Real.log E.L⌋₊) * E.S

private lemma stepBound_nonneg (E : EnvData) (m : ℕ) : 0 ≤ stepBound E m := by
  unfold stepBound
  have hW : 0 ≤ E.W := by linarith [E.hW]
  have hS := E.S_pos
  positivity

private lemma sum_allWalks_inv_le (E : EnvData) (m : ℕ) :
    ∀ k ≤ m, ∑ f : Fin k → Step E, (walkMod E f : ℝ)⁻¹ ≤ (stepBound E m) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    have huniq : (Finset.univ : Finset (Fin 0 → Step E)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton, pow_zero]
    unfold walkMod walkUP walkUQ
    simp
  | succ k ih =>
    intro hkm
    have hkm' : k ≤ m := by omega
    rw [← (snocEquiv (Step E) k).sum_comp]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ g : Fin k → Step E,
        ∑ s : Step E, (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ ≤
          (walkMod E g : ℝ)⁻¹ * stepBound E m := by
      intro g
      simp_rw [walkMod_snoc_inv E g]
      have hfactor : ∑ s : Step E,
          (walkMod E g : ℝ)⁻¹ * (∏ p ∈ tupleSet E s.2.1 \ walkUP E g, (p : ℝ)⁻¹) *
            (∏ q ∈ s.2.2.1 \ walkUQ E g, (q : ℝ)⁻¹) =
          (walkMod E g : ℝ)⁻¹ *
            (2 * (∑ t : TupleD E, ∏ p ∈ tupleSet E t \ walkUP E g, (p : ℝ)⁻¹) *
              (∑ qS : ↥(QtruncSet E), ∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹)) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Fintype.sum_bool]
        have hpair : ∑ t : TupleD E, ∑ qS : ↥(QtruncSet E),
            (walkMod E g : ℝ)⁻¹ * (∏ p ∈ tupleSet E t \ walkUP E g, (p : ℝ)⁻¹) *
              (∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹) =
            (walkMod E g : ℝ)⁻¹ *
              ((∑ t : TupleD E, ∏ p ∈ tupleSet E t \ walkUP E g, (p : ℝ)⁻¹) *
                (∑ qS : ↥(QtruncSet E), ∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun qS _ => by ring
        rw [hpair]; ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hPcard : ((walkUP E g).card : ℝ) ≤ ((m * E.J : ℕ) : ℝ) := by
        exact_mod_cast (walkUP_card_le E g).trans (Nat.mul_le_mul_right E.J hkm')
      have hQcard : (walkUQ E g).card ≤ m * ⌊100 * Real.log E.L⌋₊ :=
        (walkUQ_card_le E g).trans (Nat.mul_le_mul_right _ hkm')
      have hW0 : 0 ≤ E.W := by linarith [E.hW]
      have hD : ∑ t : TupleD E, ∏ p ∈ tupleSet E t \ walkUP E g, (p : ℝ)⁻¹ ≤
          (((m * E.J : ℕ) : ℝ) + 2 * E.W) ^ E.J :=
        (sum_tupleD_sdiff_le E (walkUP E g)).trans
          (pow_le_pow_left₀ (by positivity) (by linarith) E.J)
      have hQ : ∑ qS : ↥(QtruncSet E), ∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹ ≤
          (2 : ℝ) ^ (m * ⌊100 * Real.log E.L⌋₊) * E.S :=
        (sum_Qtrunc_sdiff_le E (walkUQ E g)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hQcard) E.S_pos.le)
      have hQnn : 0 ≤ ∑ qS : ↥(QtruncSet E), ∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹ :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
      unfold stepBound
      calc 2 * (∑ t : TupleD E, ∏ p ∈ tupleSet E t \ walkUP E g, (p : ℝ)⁻¹) *
            (∑ qS : ↥(QtruncSet E), ∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹)
          ≤ 2 * (((m * E.J : ℕ) : ℝ) + 2 * E.W) ^ E.J *
              ((2 : ℝ) ^ (m * ⌊100 * Real.log E.L⌋₊) * E.S) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) hQ hQnn (by positivity)
        _ = 2 * (((m * E.J : ℕ) : ℝ) + 2 * E.W) ^ E.J *
              (2 : ℝ) ^ (m * ⌊100 * Real.log E.L⌋₊) * E.S := by ring
    calc ∑ g : Fin k → Step E, ∑ s : Step E, (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹
        ≤ ∑ g : Fin k → Step E, (walkMod E g : ℝ)⁻¹ * stepBound E m :=
          Finset.sum_le_sum fun g _ => hinner g
      _ = (∑ g : Fin k → Step E, (walkMod E g : ℝ)⁻¹) * stepBound E m := (Finset.sum_mul _ _ _).symm
      _ ≤ (stepBound E m) ^ k * stepBound E m :=
          mul_le_mul_of_nonneg_right (ih hkm') (stepBound_nonneg E m)
      _ = (stepBound E m) ^ (k + 1) := (pow_succ _ _).symm

end WalkInduction

section LastStepCongruence

private abbrev RemTuple (E : EnvData) (bstar : Fin E.J) :=
  (b : ↥(Finset.univ.erase bstar)) → ↥(E.bands b.1)

private def splitTupleEquiv (E : EnvData) (bstar : Fin E.J) :
    ↥(E.bands bstar) × RemTuple E bstar ≃ TupleD E where
  toFun p b :=
    if hb : b = bstar then hb ▸ p.1
    else p.2 ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩
  invFun t := (t bstar, fun b => t b.1)
  left_inv p := by
    ext
    · simp
    · rename_i b
      have hb : b.1 ≠ bstar := (Finset.mem_erase.mp b.2).1
      simp [hb]
  right_inv t := by
    funext b
    by_cases hb : b = bstar
    · subst hb; simp
    · simp [hb]

private lemma tupleProd_split (E : EnvData) (bstar : Fin E.J)
    (pstar : ↥(E.bands bstar)) (trem : RemTuple E bstar) :
    tupleProd E (splitTupleEquiv E bstar (pstar, trem)) =
      (pstar : ℕ) * ∏ b : ↥(Finset.univ.erase bstar), (trem b : ℕ) := by
  unfold tupleProd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ bstar)]
  congr 1
  · simp [splitTupleEquiv]
  · rw [← Finset.prod_coe_sort (Finset.univ.erase bstar)]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hb : b.1 ≠ bstar := (Finset.mem_erase.mp b.2).1
    simp [splitTupleEquiv, hb]

private lemma prod_tupleSet_split_sdiff_inv (E : EnvData) (bstar : Fin E.J)
    (pstar : ↥(E.bands bstar)) (trem : RemTuple E bstar) (S : Finset ℕ)
    (hfresh : (pstar : ℕ) ∉ S) :
    ∏ p ∈ tupleSet E (splitTupleEquiv E bstar (pstar, trem)) \ S, (p : ℝ)⁻¹ =
      ((pstar : ℕ) : ℝ)⁻¹ *
      ∏ b : ↥(Finset.univ.erase bstar),
        if (trem b : ℕ) ∈ S then (1 : ℝ) else ((trem b : ℕ) : ℝ)⁻¹ := by
  rw [prod_tupleSet_sdiff_inv, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ bstar)]
  congr 1
  · simp [splitTupleEquiv, hfresh]
  · rw [← Finset.prod_coe_sort (Finset.univ.erase bstar)]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hb : b.1 ≠ bstar := (Finset.mem_erase.mp b.2).1
    simp [splitTupleEquiv, hb]

private lemma sum_remTuple_sdiff_le (E : EnvData) (bstar : Fin E.J) (S : Finset ℕ) :
    ∑ trem : RemTuple E bstar,
      ∏ b : ↥(Finset.univ.erase bstar),
        (if (trem b : ℕ) ∈ S then (1 : ℝ) else ((trem b : ℕ) : ℝ)⁻¹) ≤
      ((S.card : ℝ) + 2 * E.W) ^ (E.J - 1) := by
  rw [(Fintype.prod_sum (fun (b : ↥(Finset.univ.erase bstar)) (p : E.bands b.1) =>
    if (p : ℕ) ∈ S then (1 : ℝ) else ((p : ℕ) : ℝ)⁻¹)).symm]
  have hcard : Fintype.card ↥(Finset.univ.erase bstar) = E.J - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ bstar), Finset.card_univ,
      Fintype.card_fin]
  calc ∏ b : ↥(Finset.univ.erase bstar),
        ∑ p : E.bands b.1, (if (p : ℕ) ∈ S then (1 : ℝ) else ((p : ℕ) : ℝ)⁻¹)
      ≤ ∏ _b : ↥(Finset.univ.erase bstar), ((S.card : ℝ) + 2 * E.W) :=
        EnvData.prod_le_prod_nn Finset.univ _ _
          (fun b _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          (fun b _ => sum_band_ite_le E b.1 S)
    _ = ((S.card : ℝ) + 2 * E.W) ^ (E.J - 1) := by
        rw [Finset.prod_const, Finset.card_univ, hcard]

private lemma fwdProhib_extract (E : EnvData) {k : ℕ} (hk : 2 ≤ k)
    (g : Fin k → Step E) (s : Step E)
    (hfwd : E.fwdProhib (walkRaw E (snocEquiv (Step E) k (g, s)))) :
    (∃ bstar : Fin E.J, (s.2.1 bstar : ℕ) ∉ walkUP E g) ∧
    (∃ b₀ : Fin E.J, ∃ a ∈ Finset.Ioo 0 k,
      let p₀ := ((g ⟨0, by omega⟩).2.1 b₀ : ℕ)
      ¬p₀ ∣ tupleProd E s.2.1 ∧
      (p₀ : ℤ) ∣ (((walkRaw E g).drop a).map E.disp).sum + E.disp (stepRaw E s)) := by
  set f := snocEquiv (Step E) k (g, s)
  set w := walkRaw E f
  have hwlen : w.length = k + 1 := by simp [w, walkRaw]
  have hw_eq : w = walkRaw E g ++ [stepRaw E s] := walkRaw_snoc E g s
  have hget : ∀ (j : ℕ) (hj : j < w.length),
      w[j]'hj = stepRaw E (f ⟨j, by omega⟩) := fun j hj => walkRaw_getElem E f j hj
  constructor
  · have hne : (w[k - 1]'(by omega)).2.1 ≠ (w[k - 1 + 1]'(by omega)).2.1 :=
      hfwd.2.2.1 (k - 1) (by omega)
    have hprev : (w[k - 1]'(by omega)).2.1 = tupleProd E (g ⟨k - 1, by omega⟩).2.1 := by
      rw [hget]; simp [f, snocEquiv, show k - 1 < k by omega, stepRaw]
    have hlast1 : (w[k - 1 + 1]'(by omega)).2.1 = tupleProd E s.2.1 := by
      rw [hget]; simp [f, snocEquiv, show ¬(k - 1 + 1 < k) by omega, stepRaw]
    have hlast : (w[k]'(by omega)).2.1 = tupleProd E s.2.1 := by
      rw [hget]; simp [f, snocEquiv, stepRaw]
    rw [hprev, hlast1] at hne
    have hne_t : (g ⟨k - 1, by omega⟩).2.1 ≠ s.2.1 := fun h => hne (by rw [h])
    have hex : ∃ bstar : Fin E.J, ((g ⟨k - 1, by omega⟩).2.1 bstar : ℕ) ≠ (s.2.1 bstar : ℕ) := by
      by_contra hall
      push Not at hall
      apply hne_t
      funext b
      exact Subtype.ext (hall b)
    obtain ⟨bstar, hbstar⟩ := hex
    refine ⟨bstar, fun hmem => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨bi, -, hbi_eq⟩ := Finset.mem_image.mp hi
    have hp_P : (s.2.1 bstar : ℕ) ∈ E.P := E.P_mem_iff.mpr ⟨bstar, (s.2.1 bstar).2⟩
    have hp_dvd_i : (s.2.1 bstar : ℕ) ∣ (w[i.val]'(by omega)).2.1 := by
      have hwi : (w[i.val]'(by omega)).2.1 = tupleProd E (g i).2.1 := by
        rw [hget]; simp [f, snocEquiv, i.isLt, stepRaw]
      rw [hwi, ← hbi_eq]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ bi)
    have hp_dvd_last : (s.2.1 bstar : ℕ) ∣ (w[k]'(by omega)).2.1 := by
      rw [hlast]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ bstar)
    have hcont := hfwd.2.2.2.1 (s.2.1 bstar : ℕ) hp_P
      ⟨i.val, by omega⟩ ⟨k - 1, by omega⟩ ⟨k, by omega⟩
      (by show i.val ≤ k - 1; omega) (by show k - 1 ≤ k; omega)
      hp_dvd_i hp_dvd_last
    have hcont' : (s.2.1 bstar : ℕ) ∣ tupleProd E (g ⟨k - 1, by omega⟩).2.1 := by
      have heq : (w[(⟨k - 1, by omega⟩ : Fin w.length)]).2.1 = tupleProd E (g ⟨k - 1, by omega⟩).2.1 :=
        hprev
      exact heq ▸ hcont
    have hp_pr : Nat.Prime (s.2.1 bstar : ℕ) := (E.hband bstar _ (s.2.1 bstar).2).1
    obtain ⟨bj, -, hbj_dvd⟩ := EnvData.prime_dvd_finset_prod_exists hp_pr Finset.univ
      (fun b => ((g ⟨k - 1, by omega⟩).2.1 b : ℕ)) hcont'
    have hbj_pr : Nat.Prime ((g ⟨k - 1, by omega⟩).2.1 bj : ℕ) :=
      (E.hband bj _ ((g ⟨k - 1, by omega⟩).2.1 bj).2).1
    have hval : (s.2.1 bstar : ℕ) = ((g ⟨k - 1, by omega⟩).2.1 bj : ℕ) :=
      (Nat.prime_dvd_prime_iff_eq hp_pr hbj_pr).mp hbj_dvd
    have hbeq : bstar = bj := by
      by_contra hne_b
      exact Finset.disjoint_left.mp (E.hdisj bstar bj hne_b) (s.2.1 bstar).2
        (hval ▸ ((g ⟨k - 1, by omega⟩).2.1 bj).2)
    subst hbeq
    exact hbstar hval.symm
  · obtain ⟨first, last, hhead, hgetLast, p₀, hp₀_pf, hp₀_ndvd, a, ha0, ha1, hdvd⟩ := hfwd.2.2.2.2
    have hfirst_eq : first = stepRaw E (g ⟨0, by omega⟩) := by
      have h0 : w.head? = some (w[0]'(by omega)) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      have h0' : w[0]'(by omega) = stepRaw E (g ⟨0, by omega⟩) := by
        rw [hget]; simp [f, snocEquiv, show 0 < k by omega]
      rw [h0, h0'] at hhead
      exact (Option.some.inj hhead).symm
    have hlast_eq : last = stepRaw E s := by
      have hl : w.getLast? = some (w[w.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hwlen)]
        congr 1
        exact List.getLast_eq_getElem _
      have hl' : w[w.length - 1]'(by omega) = stepRaw E s := by
        rw [hget]; simp [f, snocEquiv, show ¬(w.length - 1 < k) by omega]
      rw [hl, hl'] at hgetLast
      exact (Option.some.inj hgetLast).symm
    rw [hfirst_eq] at hp₀_pf
    rw [hlast_eq] at hp₀_ndvd
    have hp₀_set : p₀ ∈ tupleSet E (g ⟨0, by omega⟩).2.1 := by
      simpa [stepRaw, tupleProd_primeFactors] using hp₀_pf
    obtain ⟨b₀, -, hb₀_eq⟩ := Finset.mem_image.mp hp₀_set
    have hdrop : ((w.drop a).map E.disp).sum =
        (((walkRaw E g).drop a).map E.disp).sum + E.disp (stepRaw E s) := by
      have hglen : (walkRaw E g).length = k := by simp [walkRaw]
      have hal : a ≤ (walkRaw E g).length := by omega
      rw [hw_eq, List.drop_append_of_le_length hal, List.map_append, List.sum_append]
      simp
    refine ⟨b₀, a, Finset.mem_Ioo.mpr ⟨ha0, by omega⟩, ?_, ?_⟩
    · simpa [hb₀_eq, stepRaw] using hp₀_ndvd
    · rw [hb₀_eq, ← hdrop]; exact hdvd

private lemma lastStep_pstar_sum_le (E : EnvData) (bstar b₀ : Fin E.J)
    (p₀_sub : ↥(E.bands b₀)) (S_prev : ℤ) (σ : Bool) (qS : ↥(QtruncSet E))
    (trem : RemTuple E bstar) (U_P_prev : Finset ℕ)
    (hndvd_rem : ¬(p₀_sub : ℕ) ∣ ∏ b : ↥(Finset.univ.erase bstar), (trem b : ℕ)) :
    ∑ pstar : ↥(E.bands bstar),
      (if (pstar : ℕ) ∉ U_P_prev ∧
          ((p₀_sub : ℕ) : ℤ) ∣
            S_prev + E.disp (stepRaw E (σ, splitTupleEquiv E bstar (pstar, trem), qS))
      then ((pstar : ℕ) : ℝ)⁻¹ else 0) ≤
    Real.exp (-(E.L ^ (199 / 200 : ℝ))) * (2 + E.L) := by
  set drem := ∏ b : ↥(Finset.univ.erase bstar), (trem b : ℕ)
  set p₀ := (p₀_sub : ℕ)
  set B : ℤ := (if σ then 1 else -1) * (E.h : ℤ) * (padProd qS.1 : ℤ) * (drem : ℤ)
  have hdisp_eq : ∀ pstar : ↥(E.bands bstar),
      E.disp (stepRaw E (σ, splitTupleEquiv E bstar (pstar, trem), qS)) =
        B * ((pstar : ℕ) : ℤ) := by
    intro pstar
    unfold EnvData.disp stepRaw
    rw [tupleProd_split]
    dsimp only [B, drem]
    push_cast
    ring
  have hp₀_P : p₀ ∈ E.P := E.P_mem_iff.mpr ⟨b₀, p₀_sub.2⟩
  have hp₀_pr : Nat.Prime p₀ := (E.P_prime hp₀_P).1
  have hB_ndvd : ¬(p₀ : ℤ) ∣ B := by
    have hcop_lh : Nat.Coprime p₀ (E.l * E.h) :=
      E.hcop p₀ (Finset.mem_union_right _ hp₀_P)
    have hcop_h : Nat.Coprime p₀ E.h := Nat.Coprime.coprime_mul_left_right hcop_lh
    have hndvd_h : ¬p₀ ∣ E.h := fun hd => by
      have h1 : p₀ ∣ Nat.gcd p₀ E.h := Nat.dvd_gcd dvd_rfl hd
      rw [hcop_h.gcd_eq_one] at h1
      exact hp₀_pr.ne_one (Nat.dvd_one.mp h1)
    have hqsub : qS.1 ⊆ E.Q := Finset.mem_powerset.mp (Finset.mem_filter.mp qS.2).1
    have hndvd_q : ¬p₀ ∣ padProd qS.1 := fun hd => by
      obtain ⟨q, hq, hpq⟩ := EnvData.prime_dvd_finset_prod_exists hp₀_pr qS.1 id hd
      have hqpr : Nat.Prime q := (E.Q_prime (hqsub hq)).1
      have hEq : p₀ = q := (Nat.prime_dvd_prime_iff_eq hp₀_pr hqpr).mp hpq
      exact Finset.disjoint_left.mp E.disjoint_Q_P (hEq ▸ hqsub hq) hp₀_P
    have hndvd_prod : ¬p₀ ∣ E.h * padProd qS.1 * drem := by
      intro hd
      rcases hp₀_pr.dvd_mul.mp hd with h1 | h2
      · rcases hp₀_pr.dvd_mul.mp h1 with h3 | h4
        · exact hndvd_h h3
        · exact hndvd_q h4
      · exact hndvd_rem h2
    have hnatAbs : B.natAbs = E.h * padProd qS.1 * drem := by
      dsimp only [B]
      have hsgn : ((if σ then (1 : ℤ) else -1)).natAbs = 1 := by cases σ <;> rfl
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, hsgn, one_mul,
        Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]
    intro hBdvd
    rw [Int.ofNat_dvd_left, hnatAbs] at hBdvd
    exact hndvd_prod hBdvd
  set R := (E.bands bstar).filter (fun p : ℕ => (p₀ : ℤ) ∣ S_prev + B * (p : ℤ))
  have hsum_le : ∑ pstar : ↥(E.bands bstar),
      (if (pstar : ℕ) ∉ U_P_prev ∧
          (p₀ : ℤ) ∣ S_prev + E.disp (stepRaw E (σ, splitTupleEquiv E bstar (pstar, trem), qS))
      then ((pstar : ℕ) : ℝ)⁻¹ else 0) ≤
      ∑ p ∈ R, (p : ℝ)⁻¹ := by
    simp_rw [hdisp_eq]
    rw [Finset.sum_coe_sort (E.bands bstar)
      (fun p => if p ∉ U_P_prev ∧ (p₀ : ℤ) ∣ S_prev + B * (p : ℤ) then (p : ℝ)⁻¹ else 0)]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩
  have hcong : ∀ p₁ ∈ R, ∀ p₂ ∈ R, (p₀ : ℤ) ∣ (p₁ : ℤ) - (p₂ : ℤ) := by
    intro p₁ hp₁ p₂ hp₂
    have h1 : (p₀ : ℤ) ∣ S_prev + B * (p₁ : ℤ) := (Finset.mem_filter.mp hp₁).2
    have h2 : (p₀ : ℤ) ∣ S_prev + B * (p₂ : ℤ) := (Finset.mem_filter.mp hp₂).2
    have hsub : (p₀ : ℤ) ∣ B * ((p₁ : ℤ) - (p₂ : ℤ)) := by
      have h3 := dvd_sub h1 h2
      have hEq : S_prev + B * (p₁ : ℤ) - (S_prev + B * (p₂ : ℤ)) = B * ((p₁ : ℤ) - (p₂ : ℤ)) := by ring
      rwa [hEq] at h3
    have hp₀_Zpr : Prime (p₀ : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp₀_pr)
    rcases hp₀_Zpr.dvd_or_dvd hsub with hB | hd
    · exact absurd hB hB_ndvd
    · exact hd
  set M_lb := Real.exp (E.L ^ (199 / 200 : ℝ))
  set M_ub := Real.exp E.L
  have hMlb : 0 < M_lb := Real.exp_pos _
  have hMub : 1 ≤ M_ub := Real.one_le_exp (lt_of_lt_of_le zero_lt_one E.hL1).le
  have hp_bounds : ∀ p ∈ E.P, M_lb ≤ (p : ℝ) ∧ (p : ℝ) ≤ M_ub := by
    intro p hp
    obtain ⟨hpr, _, hlo, hhi⟩ := E.P_prime hp
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    constructor
    · calc M_lb ≤ Real.exp (Real.log (p : ℝ)) := Real.exp_le_exp.mpr hlo
        _ = (p : ℝ) := Real.exp_log hppos
    · calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hppos).symm
        _ ≤ M_ub := Real.exp_le_exp.mpr hhi
  have hR_bounds : ∀ p ∈ R, M_lb ≤ (p : ℝ) ∧ (p : ℝ) ≤ M_ub := fun p hp =>
    hp_bounds p (E.P_mem_iff.mpr ⟨bstar, (Finset.mem_filter.mp hp).1⟩)
  have hres := sum_res_class_inv_le R p₀ M_lb M_ub hMlb hMub hp₀_pr.one_le (hp_bounds p₀ hp₀_P).1
    hR_bounds hcong
  have hMlb_inv : M_lb⁻¹ = Real.exp (-(E.L ^ (199 / 200 : ℝ))) := (Real.exp_neg _).symm
  have hMub_log : Real.log M_ub = E.L := Real.log_exp E.L
  rw [hMlb_inv, hMub_log] at hres
  exact hsum_le.trans hres

private def lastCond (E : EnvData) {k : ℕ} (hk : 2 ≤ k) (g : Fin k → Step E) (s : Step E)
    (bstar b₀ : Fin E.J) (a : ℕ) : Prop :=
  (s.2.1 bstar : ℕ) ∉ walkUP E g ∧
    ¬((g ⟨0, by omega⟩).2.1 b₀ : ℕ) ∣ tupleProd E s.2.1 ∧
    (((g ⟨0, by omega⟩).2.1 b₀ : ℕ) : ℤ) ∣
      (((walkRaw E g).drop a).map E.disp).sum + E.disp (stepRaw E s)

private lemma sum_validWalks_fixed_le (E : EnvData) {k : ℕ} (hk : 2 ≤ k)
    (g : Fin k → Step E) (bstar b₀ : Fin E.J) (a : ℕ) :
    ∑ s : Step E,
      (if lastCond E hk g s bstar b₀ a
      then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0) ≤
    (walkMod E g : ℝ)⁻¹ * (Real.exp (-(E.L ^ (199 / 200 : ℝ))) * (2 + E.L)) *
      stepBound E (k + 1) := by
  set p₀_sub := (g ⟨0, by omega⟩).2.1 b₀
  set S_prev := (((walkRaw E g).drop a).map E.disp).sum
  set save := Real.exp (-(E.L ^ (199 / 200 : ℝ))) * (2 + E.L)
  have hsave_nn : 0 ≤ save := mul_nonneg (Real.exp_pos _).le (by linarith [E.hL1])
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hper_σ : ∀ σ : Bool,
      ∑ t : TupleD E, ∑ qS : ↥(QtruncSet E),
        (if lastCond E hk g (σ, t, qS) bstar b₀ a
        then (walkMod E (snocEquiv (Step E) k (g, (σ, t, qS))) : ℝ)⁻¹ else 0) ≤
      (walkMod E g : ℝ)⁻¹ * save *
        ((((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) * ((2 : ℝ) ^ (walkUQ E g).card * E.S)) := by
    intro σ
    rw [Finset.sum_comm]
    have hper_qS : ∀ qS : ↥(QtruncSet E),
        ∑ t : TupleD E,
          (if lastCond E hk g (σ, t, qS) bstar b₀ a
          then (walkMod E (snocEquiv (Step E) k (g, (σ, t, qS))) : ℝ)⁻¹ else 0) ≤
        (walkMod E g : ℝ)⁻¹ * (∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹) * save *
          (((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) := by
      intro qS
      rw [← (splitTupleEquiv E bstar).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      have hper_rem : ∀ trem : RemTuple E bstar,
          ∑ pstar : ↥(E.bands bstar),
            (if lastCond E hk g (σ, splitTupleEquiv E bstar (pstar, trem), qS) bstar b₀ a
            then (walkMod E (snocEquiv (Step E) k (g, (σ, splitTupleEquiv E bstar (pstar, trem), qS))) : ℝ)⁻¹
            else 0) ≤
          (walkMod E g : ℝ)⁻¹ * (∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹) *
            (∏ b : ↥(Finset.univ.erase bstar),
              if (trem b : ℕ) ∈ walkUP E g then (1 : ℝ) else ((trem b : ℕ) : ℝ)⁻¹) * save := by
        intro trem
        set drem := ∏ b : ↥(Finset.univ.erase bstar), (trem b : ℕ)
        set coeff := (walkMod E g : ℝ)⁻¹ * (∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹) *
          (∏ b : ↥(Finset.univ.erase bstar),
            if (trem b : ℕ) ∈ walkUP E g then (1 : ℝ) else ((trem b : ℕ) : ℝ)⁻¹)
        have hcoeff_nn : 0 ≤ coeff :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.prod_nonneg fun _ _ => by positivity))
            (Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity)
        by_cases hdvd_rem : (p₀_sub : ℕ) ∣ drem
        · have hzero : ∀ pstar : ↥(E.bands bstar),
              (if lastCond E hk g (σ, splitTupleEquiv E bstar (pstar, trem), qS) bstar b₀ a
              then (walkMod E (snocEquiv (Step E) k (g, (σ, splitTupleEquiv E bstar (pstar, trem), qS))) : ℝ)⁻¹
              else 0) = 0 := by
            intro pstar
            refine ite_eq_right ?_
            rintro ⟨_, hnd, _⟩
            rw [tupleProd_split] at hnd
            exact hnd (dvd_mul_of_dvd_right hdvd_rem _)
          simp_rw [hzero, Finset.sum_const_zero]
          exact mul_nonneg hcoeff_nn hsave_nn
        · have hterm_le : ∀ pstar : ↥(E.bands bstar),
              (if lastCond E hk g (σ, splitTupleEquiv E bstar (pstar, trem), qS) bstar b₀ a
              then (walkMod E (snocEquiv (Step E) k (g, (σ, splitTupleEquiv E bstar (pstar, trem), qS))) : ℝ)⁻¹
              else 0) ≤
              coeff * (if (pstar : ℕ) ∉ walkUP E g ∧
                  ((p₀_sub : ℕ) : ℤ) ∣
                    S_prev + E.disp (stepRaw E (σ, splitTupleEquiv E bstar (pstar, trem), qS))
              then ((pstar : ℕ) : ℝ)⁻¹ else 0) := by
            intro pstar
            have hb_val : (splitTupleEquiv E bstar (pstar, trem) bstar : ℕ) = (pstar : ℕ) := by
              simp [splitTupleEquiv]
            by_cases hcond : lastCond E hk g (σ, splitTupleEquiv E bstar (pstar, trem), qS) bstar b₀ a
            · have hfresh : (pstar : ℕ) ∉ walkUP E g := hb_val ▸ hcond.1
              rw [ite_eq_left hcond, ite_eq_left ⟨hfresh, hcond.2.2⟩,
                walkMod_snoc_inv E g, prod_tupleSet_split_sdiff_inv E bstar pstar trem (walkUP E g) hfresh]
              dsimp only [coeff]; exact le_of_eq (by ring)
            · rw [ite_eq_right hcond]
              exact mul_nonneg hcoeff_nn (by split_ifs <;> positivity)
          calc ∑ pstar : ↥(E.bands bstar), _
              ≤ ∑ pstar : ↥(E.bands bstar), coeff * _ := Finset.sum_le_sum fun p _ => hterm_le p
            _ = coeff * ∑ pstar : ↥(E.bands bstar), _ := (Finset.mul_sum _ _ _).symm
            _ ≤ coeff * save :=
                mul_le_mul_of_nonneg_left
                  (lastStep_pstar_sum_le E bstar b₀ p₀_sub S_prev σ qS trem (walkUP E g) hdvd_rem)
                  hcoeff_nn
      calc ∑ trem : RemTuple E bstar, ∑ pstar : ↥(E.bands bstar), _
          ≤ ∑ trem : RemTuple E bstar,
              (walkMod E g : ℝ)⁻¹ * (∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹) *
                (∏ b : ↥(Finset.univ.erase bstar),
                  if (trem b : ℕ) ∈ walkUP E g then (1 : ℝ) else ((trem b : ℕ) : ℝ)⁻¹) * save :=
            Finset.sum_le_sum fun trem _ => hper_rem trem
        _ = (walkMod E g : ℝ)⁻¹ * (∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹) * save *
              ∑ trem : RemTuple E bstar,
                ∏ b : ↥(Finset.univ.erase bstar),
                  if (trem b : ℕ) ∈ walkUP E g then (1 : ℝ) else ((trem b : ℕ) : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (walkMod E g : ℝ)⁻¹ * (∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹) * save *
              (((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) :=
            mul_le_mul_of_nonneg_left (sum_remTuple_sdiff_le E bstar (walkUP E g))
              (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                (Finset.prod_nonneg fun _ _ => by positivity)) hsave_nn)
    calc ∑ qS : ↥(QtruncSet E), ∑ t : TupleD E, _
        ≤ ∑ qS : ↥(QtruncSet E),
            (walkMod E g : ℝ)⁻¹ * (∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹) * save *
              (((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) :=
          Finset.sum_le_sum fun qS _ => hper_qS qS
      _ = (walkMod E g : ℝ)⁻¹ * save * (((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) *
            ∑ qS : ↥(QtruncSet E), ∏ q ∈ qS.1 \ walkUQ E g, (q : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (walkMod E g : ℝ)⁻¹ * save * (((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) *
            ((2 : ℝ) ^ (walkUQ E g).card * E.S) := by
          have hWnn : 0 ≤ E.W := by linarith [E.hW]
          exact mul_le_mul_of_nonneg_left (sum_Qtrunc_sdiff_le E (walkUQ E g))
            (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsave_nn) (by positivity))
      _ = (walkMod E g : ℝ)⁻¹ * save *
            ((((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) *
              ((2 : ℝ) ^ (walkUQ E g).card * E.S)) := by ring
  have hstep_ge : 2 * ((((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) *
        ((2 : ℝ) ^ (walkUQ E g).card * E.S)) ≤ stepBound E (k + 1) := by
    have hPcard : ((walkUP E g).card : ℝ) ≤ (((k + 1) * E.J : ℕ) : ℝ) := by
      exact_mod_cast (walkUP_card_le E g).trans (Nat.mul_le_mul_right E.J (Nat.le_succ k))
    have hQcard : (walkUQ E g).card ≤ (k + 1) * ⌊100 * Real.log E.L⌋₊ :=
      (walkUQ_card_le E g).trans (Nat.mul_le_mul_right _ (Nat.le_succ k))
    have hbase1 : (1 : ℝ) ≤ ((walkUP E g).card : ℝ) + 2 * E.W := by
      linarith [E.hW, Nat.cast_nonneg (α := ℝ) (walkUP E g).card]
    have hpow_D : (((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) ≤
        ((((k + 1) * E.J : ℕ) : ℝ) + 2 * E.W) ^ E.J :=
      (pow_le_pow_right₀ hbase1 (Nat.sub_le E.J 1)).trans
        (pow_le_pow_left₀ (by linarith) (by linarith) E.J)
    have hpow_Q : (2 : ℝ) ^ (walkUQ E g).card * E.S ≤
        (2 : ℝ) ^ ((k + 1) * ⌊100 * Real.log E.L⌋₊) * E.S :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hQcard) E.S_pos.le
    unfold stepBound
    have hWnn : 0 ≤ E.W := by linarith [E.hW]
    have hSpos := E.S_pos
    calc 2 * ((((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) *
          ((2 : ℝ) ^ (walkUQ E g).card * E.S))
        ≤ 2 * (((((k + 1) * E.J : ℕ) : ℝ) + 2 * E.W) ^ E.J *
          ((2 : ℝ) ^ ((k + 1) * ⌊100 * Real.log E.L⌋₊) * E.S)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_D hpow_Q (by positivity) (by positivity)) (by norm_num)
      _ = 2 * ((((k + 1) * E.J : ℕ) : ℝ) + 2 * E.W) ^ E.J *
          (2 : ℝ) ^ ((k + 1) * ⌊100 * Real.log E.L⌋₊) * E.S := by ring
  rw [Fintype.sum_bool]
  have hboth := add_le_add (hper_σ true) (hper_σ false)
  have hpre_nn : 0 ≤ (walkMod E g : ℝ)⁻¹ * save :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsave_nn
  calc _ ≤ (walkMod E g : ℝ)⁻¹ * save *
          (2 * ((((walkUP E g).card : ℝ) + 2 * E.W) ^ (E.J - 1) *
            ((2 : ℝ) ^ (walkUQ E g).card * E.S))) := by linarith
    _ ≤ (walkMod E g : ℝ)⁻¹ * save * stepBound E (k + 1) :=
        mul_le_mul_of_nonneg_left hstep_ge hpre_nn

private lemma sum_validWalks_inv_le (E : EnvData) {k : ℕ} (hk : 2 ≤ k) :
    ∑ f : Fin (k + 1) → Step E,
      (if E.fwdProhib (walkRaw E f) then (walkMod E f : ℝ)⁻¹ else 0) ≤
    (E.J : ℝ) * (E.J : ℝ) * (k : ℝ) *
      (Real.exp (-(E.L ^ (199 / 200 : ℝ))) * (2 + E.L)) *
      (stepBound E (k + 1)) ^ (k + 1) := by
  set save := Real.exp (-(E.L ^ (199 / 200 : ℝ))) * (2 + E.L)
  have hsave_nn : 0 ≤ save := mul_nonneg (Real.exp_pos _).le (by linarith [E.hL1])
  have hsb := stepBound_nonneg E (k + 1)
  rw [← (snocEquiv (Step E) k).sum_comp, Fintype.sum_prod_type]
  have hper_g : ∀ g : Fin k → Step E,
      ∑ s : Step E,
        (if E.fwdProhib (walkRaw E (snocEquiv (Step E) k (g, s)))
        then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0) ≤
      (walkMod E g : ℝ)⁻¹ * ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * save * stepBound E (k + 1)) := by
    intro g
    have hpoint : ∀ s : Step E,
        (if E.fwdProhib (walkRaw E (snocEquiv (Step E) k (g, s)))
        then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0) ≤
        ∑ bstar : Fin E.J, ∑ b₀ : Fin E.J, ∑ a ∈ Finset.Ioo 0 k,
          (if lastCond E hk g s bstar b₀ a
          then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0) := by
      intro s
      have hnn : ∀ b1 b2 a1,
          0 ≤ (if lastCond E hk g s b1 b2 a1
              then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0) :=
        fun _ _ _ => by split_ifs <;> positivity
      by_cases hfwd : E.fwdProhib (walkRaw E (snocEquiv (Step E) k (g, s)))
      · rw [ite_eq_left hfwd]
        obtain ⟨⟨bstar, hbstar⟩, ⟨b₀, a, ha, hndvd, hdvd⟩⟩ := fwdProhib_extract E hk g s hfwd
        have hlc : lastCond E hk g s bstar b₀ a := ⟨hbstar, hndvd, hdvd⟩
        have h1 : (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ ≤
            ∑ a1 ∈ Finset.Ioo 0 k,
              (if lastCond E hk g s bstar b₀ a1
              then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0) := by
          have ht := Finset.single_le_sum (f := fun a1 =>
              if lastCond E hk g s bstar b₀ a1
              then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0)
            (fun a1 _ => hnn bstar b₀ a1) ha
          rwa [ite_eq_left hlc] at ht
        have h2 := Finset.single_le_sum
          (f := fun b2 : Fin E.J => ∑ a1 ∈ Finset.Ioo 0 k,
            if lastCond E hk g s bstar b2 a1
            then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0)
          (fun b2 _ => Finset.sum_nonneg fun a1 _ => hnn bstar b2 a1) (Finset.mem_univ b₀)
        have h3 := Finset.single_le_sum
          (f := fun b1 : Fin E.J => ∑ b2 : Fin E.J, ∑ a1 ∈ Finset.Ioo 0 k,
            if lastCond E hk g s b1 b2 a1
            then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0)
          (fun b1 _ => Finset.sum_nonneg fun b2 _ => Finset.sum_nonneg fun a1 _ => hnn b1 b2 a1)
          (Finset.mem_univ bstar)
        exact h1.trans (h2.trans h3)
      · rw [ite_eq_right hfwd]
        exact Finset.sum_nonneg fun b1 _ => Finset.sum_nonneg fun b2 _ =>
          Finset.sum_nonneg fun a1 _ => hnn b1 b2 a1
    have hIoo_le : ((Finset.Ioo 0 k).card : ℝ) ≤ (k : ℝ) := by
      have hc : (Finset.Ioo 0 k).card = k - 1 := by simp
      rw [hc]; exact_mod_cast Nat.sub_le k 1
    calc ∑ s : Step E,
          (if E.fwdProhib (walkRaw E (snocEquiv (Step E) k (g, s)))
          then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0)
        ≤ ∑ s : Step E, ∑ bstar : Fin E.J, ∑ b₀ : Fin E.J, ∑ a ∈ Finset.Ioo 0 k,
            (if lastCond E hk g s bstar b₀ a
            then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0) :=
          Finset.sum_le_sum fun s _ => hpoint s
      _ = ∑ bstar : Fin E.J, ∑ b₀ : Fin E.J, ∑ a ∈ Finset.Ioo 0 k, ∑ s : Step E,
            (if lastCond E hk g s bstar b₀ a
            then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ _bstar : Fin E.J, ∑ _b₀ : Fin E.J, ∑ _a ∈ Finset.Ioo 0 k,
            ((walkMod E g : ℝ)⁻¹ * save * stepBound E (k + 1)) :=
          Finset.sum_le_sum fun bstar _ => Finset.sum_le_sum fun b₀ _ =>
            Finset.sum_le_sum fun a _ => sum_validWalks_fixed_le E hk g bstar b₀ a
      _ = (E.J : ℝ) * (E.J : ℝ) * ((Finset.Ioo 0 k).card : ℝ) *
            ((walkMod E g : ℝ)⁻¹ * save * stepBound E (k + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (walkMod E g : ℝ)⁻¹ * ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * save * stepBound E (k + 1)) := by
          have hfac_nn : 0 ≤ (E.J : ℝ) * (E.J : ℝ) *
              ((walkMod E g : ℝ)⁻¹ * save * stepBound E (k + 1)) :=
            mul_nonneg (by positivity)
              (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsave_nn) hsb)
          have h1 := mul_le_mul_of_nonneg_left hIoo_le hfac_nn
          linarith
  have hconst_nn : 0 ≤ (E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * save * stepBound E (k + 1) :=
    mul_nonneg (mul_nonneg (by positivity) hsave_nn) hsb
  calc ∑ g : Fin k → Step E, ∑ s : Step E,
        (if E.fwdProhib (walkRaw E (snocEquiv (Step E) k (g, s)))
        then (walkMod E (snocEquiv (Step E) k (g, s)) : ℝ)⁻¹ else 0)
      ≤ ∑ g : Fin k → Step E,
          (walkMod E g : ℝ)⁻¹ * ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * save * stepBound E (k + 1)) :=
        Finset.sum_le_sum fun g _ => hper_g g
    _ = (∑ g : Fin k → Step E, (walkMod E g : ℝ)⁻¹) *
          ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * save * stepBound E (k + 1)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (stepBound E (k + 1)) ^ k *
          ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * save * stepBound E (k + 1)) :=
        mul_le_mul_of_nonneg_right (sum_allWalks_inv_le E (k + 1) k (Nat.le_succ k)) hconst_nn
    _ = (E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * save * (stepBound E (k + 1)) ^ (k + 1) := by
        rw [pow_succ]; ring

end LastStepCongruence

section Asymptotics

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2e n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma QtruncSet_card_le (E : EnvData) (hL : Real.exp 20 ≤ E.L) :
    ((QtruncSet E).card : ℝ) ≤ Real.exp (200 * E.L ^ 2) := by
  have hLpos : 0 < E.L := lt_of_lt_of_le (Real.exp_pos 20) hL
  have hlogL_le : Real.log E.L ≤ E.L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  have hlogL_nn : 0 ≤ Real.log E.L := Real.log_nonneg E.hL1
  set mQ := ⌊100 * Real.log E.L⌋₊
  have hmQ_nn : (0 : ℝ) ≤ (mQ : ℝ) := Nat.cast_nonneg _
  have hmQ_le : (mQ : ℝ) ≤ 100 * E.L := (Nat.floor_le (by positivity)).trans (by linarith)
  have hsub : QtruncSet E ⊆ (Finset.range (mQ + 1)).biUnion (fun c => E.Q.powersetCard c) := by
    intro s hs
    rw [QtruncSet, Finset.mem_filter, Finset.mem_powerset] at hs
    have hc : s.card ≤ mQ := Nat.le_floor hs.2
    exact Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨hs.1, rfl⟩⟩
  have hcardN : (QtruncSet E).card ≤ ∑ c ∈ Finset.range (mQ + 1), Nat.choose E.Q.card c := by
    calc (QtruncSet E).card
        ≤ ((Finset.range (mQ + 1)).biUnion (fun c => E.Q.powersetCard c)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ c ∈ Finset.range (mQ + 1), (E.Q.powersetCard c).card := Finset.card_biUnion_le
      _ = ∑ c ∈ Finset.range (mQ + 1), Nat.choose E.Q.card c := by simp [Finset.card_powersetCard]
  have hcardR : ((QtruncSet E).card : ℝ) ≤
      ∑ c ∈ Finset.range (mQ + 1), ((Nat.choose E.Q.card c : ℕ) : ℝ) := by exact_mod_cast hcardN
  calc ((QtruncSet E).card : ℝ)
      ≤ ∑ c ∈ Finset.range (mQ + 1), ((Nat.choose E.Q.card c : ℕ) : ℝ) := hcardR
    _ ≤ ∑ _c ∈ Finset.range (mQ + 1), Real.exp (E.L * (mQ : ℝ)) := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hcm : c ≤ mQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
        have hch : ((Nat.choose E.Q.card c : ℕ) : ℝ) ≤ (E.Q.card : ℝ) ^ c := by
          exact_mod_cast choose_le_pow_nat E.Q.card c
        have h1 : (E.Q.card : ℝ) ^ c ≤ (Real.exp E.L) ^ c :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Q_card_le_exp E) c
        have h2 : (Real.exp E.L) ^ c ≤ (Real.exp E.L) ^ mQ :=
          pow_le_pow_right₀ (Real.one_le_exp hLpos.le) hcm
        have h3 : (Real.exp E.L) ^ mQ = Real.exp (E.L * (mQ : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_comm]
        exact hch.trans (h1.trans (h2.trans_eq h3))
    _ = ((mQ : ℝ) + 1) * Real.exp (E.L * (mQ : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ Real.exp (mQ : ℝ) * Real.exp (E.L * (mQ : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = Real.exp ((mQ : ℝ) + E.L * (mQ : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (200 * E.L ^ 2) := Real.exp_le_exp.mpr (by nlinarith [hmQ_le, hmQ_nn, E.hL1])

private lemma step_card_le (E : EnvData) (hL : Real.exp 20 ≤ E.L) :
    (Fintype.card (Step E) : ℝ) ≤ Real.exp (205 * E.L ^ 2) := by
  have hD_eq : Fintype.card (TupleD E) = E.D.card := by
    unfold EnvData.D
    rw [Finset.card_image_of_injective _ E.D_tuple_inj, Finset.card_univ]
  have hcard : Fintype.card (Step E) = 2 * E.D.card * (QtruncSet E).card := by
    unfold Step
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, hD_eq, Fintype.card_coe]
    ring
  rw [hcard]
  push_cast
  have h2le : (2 : ℝ) ≤ Real.exp E.L := by
    have h1 := (two_pow_le_exp 1).trans (Real.exp_le_exp.mpr (by simpa using E.hL1))
    simpa using h1
  have h1 : (2 : ℝ) * (E.D.card : ℝ) ≤ Real.exp E.L * Real.exp (2 * E.L) :=
    mul_le_mul h2le (D_card_le_exp E) (Nat.cast_nonneg _) (Real.exp_pos _).le
  calc (2 : ℝ) * (E.D.card : ℝ) * ((QtruncSet E).card : ℝ)
      ≤ Real.exp E.L * Real.exp (2 * E.L) * Real.exp (200 * E.L ^ 2) :=
        mul_le_mul h1 (QtruncSet_card_le E hL) (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp (E.L + 2 * E.L + 200 * E.L ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (205 * E.L ^ 2) := Real.exp_le_exp.mpr (by nlinarith [E.hL1])

private lemma stepBound_pow_le (E : EnvData) (hL : Real.exp 100 ≤ E.L)
    {m : ℕ} (hm : (m : ℝ) ≤ E.L ^ (1 / 10 : ℝ)) :
    (stepBound E m) ^ m ≤
      Real.exp ((m : ℝ) * (1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L)) := by
  have hLpos : 0 < E.L := lt_of_lt_of_le (Real.exp_pos 100) hL
  have hL20 : Real.exp 20 ≤ E.L :=
    (Real.exp_le_exp.mpr (by norm_num : (20 : ℝ) ≤ 100)).trans hL
  have hL1 : 1 ≤ E.L := E.hL1
  have hlogL100 : 100 ≤ Real.log E.L := by
    have h := Real.log_le_log (Real.exp_pos 100) hL; rwa [Real.log_exp] at h
  have hlogL_rpow : Real.log E.L ≤ 20 * E.L ^ (1 / 20 : ℝ) := by
    have h := log_le_rpow_div E.L (1 / 20 : ℝ) hLpos (by norm_num); linarith
  have hL120_ge : (128 : ℝ) ≤ E.L ^ (1 / 20 : ℝ) := by
    have h1 : Real.exp 5 ≤ E.L ^ (1 / 20 : ℝ) := by
      rw [Real.rpow_def_of_pos hLpos]; exact Real.exp_le_exp.mpr (by linarith)
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h27 : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
    norm_num at h27; linarith
  have hbase_le : (((m * E.J : ℕ) : ℝ) + 2 * E.W) ≤ E.L := by
    rw [Nat.cast_mul]
    have h1 : (m : ℝ) * (E.J : ℝ) + 2 * E.W ≤ E.L ^ (1 / 10 : ℝ) * Real.log E.L + Real.log E.L := by
      have hm1 : (m : ℝ) * (E.J : ℝ) ≤ E.L ^ (1 / 10 : ℝ) * Real.log E.L :=
        mul_le_mul hm (J_le_logL E) (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hLpos _).le
      linarith [twoW_le_logL E]
    have h2 : E.L ^ (1 / 10 : ℝ) * Real.log E.L ≤ 20 * E.L ^ (3 / 20 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlogL_rpow (Real.rpow_pos_of_pos hLpos (1 / 10 : ℝ)).le
      have hr : E.L ^ (1 / 10 : ℝ) * E.L ^ (1 / 20 : ℝ) = E.L ^ (3 / 20 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      linarith
    have h3 : E.L ^ (3 / 20 : ℝ) ≤ E.L ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h4 : E.L ^ (1 / 20 : ℝ) ≤ E.L ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h5 : E.L ^ (1 / 20 : ℝ) * E.L ^ (19 / 20 : ℝ) = E.L := by
      rw [← Real.rpow_add hLpos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hLpos (19 / 20 : ℝ), hL120_ge]
  have hW0 : 0 ≤ E.W := by linarith [E.hW]
  have hpowD : (((m * E.J : ℕ) : ℝ) + 2 * E.W) ^ E.J ≤ Real.exp ((Real.log E.L) ^ 2) := by
    calc (((m * E.J : ℕ) : ℝ) + 2 * E.W) ^ E.J
        ≤ E.L ^ E.J := pow_le_pow_left₀ (by positivity) hbase_le E.J
      _ = (Real.exp (Real.log E.L)) ^ E.J := by rw [Real.exp_log hLpos]
      _ = Real.exp ((E.J : ℝ) * Real.log E.L) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((Real.log E.L) ^ 2) := Real.exp_le_exp.mpr (by nlinarith [J_le_logL E])
  have hpowQ : (2 : ℝ) ^ (m * ⌊100 * Real.log E.L⌋₊) ≤ Real.exp (100 * (m : ℝ) * Real.log E.L) := by
    have hfl : (⌊100 * Real.log E.L⌋₊ : ℝ) ≤ 100 * Real.log E.L := Nat.floor_le (by linarith)
    calc (2 : ℝ) ^ (m * ⌊100 * Real.log E.L⌋₊)
        ≤ Real.exp ((m * ⌊100 * Real.log E.L⌋₊ : ℕ) : ℝ) := two_pow_le_exp _
      _ ≤ Real.exp (100 * (m : ℝ) * Real.log E.L) := by
          refine Real.exp_le_exp.mpr ?_; rw [Nat.cast_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hsb_le : stepBound E m ≤
      Real.exp (1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    unfold stepBound
    have hm1 := mul_le_mul h2e hpowD (by positivity) (Real.exp_pos _).le
    have hm2 := mul_le_mul hm1 hpowQ (by positivity) (by positivity)
    calc _ ≤ Real.exp 1 * Real.exp ((Real.log E.L) ^ 2) *
            Real.exp (100 * (m : ℝ) * Real.log E.L) * Real.exp (16 * Real.log E.L) :=
          mul_le_mul hm2 (S_le_exp E hL20) E.S_pos.le (by positivity)
      _ = Real.exp (1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  calc (stepBound E m) ^ m
      ≤ (Real.exp (1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L)) ^ m :=
        pow_le_pow_left₀ (stepBound_nonneg E m) hsb_le m
    _ = Real.exp ((m : ℝ) * (1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L)) :=
        (Real.exp_nat_mul _ _).symm

private lemma main_exp_le (E : EnvData) (hL : Real.exp 100 ≤ E.L)
    {m : ℕ} (hm : (m : ℝ) ≤ E.L ^ (1 / 10 : ℝ)) :
    10 * Real.log E.L + (800 * Real.log E.L + (Real.log E.L) ^ 2) +
      (m : ℝ) * (1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L) ≤
      E.L ^ (1 / 2 : ℝ) := by
  have hLpos : 0 < E.L := lt_of_lt_of_le (Real.exp_pos 100) hL
  have hL1 : 1 ≤ E.L := E.hL1
  have hlogL100 : 100 ≤ Real.log E.L := by
    have h := Real.log_le_log (Real.exp_pos 100) hL; rwa [Real.log_exp] at h
  have hlogL_rpow : Real.log E.L ≤ 20 * E.L ^ (1 / 20 : ℝ) := by
    have h := log_le_rpow_div E.L (1 / 20 : ℝ) hLpos (by norm_num); linarith
  have hL14_ge : (30000 : ℝ) ≤ E.L ^ (1 / 4 : ℝ) := by
    have h1 : Real.exp 25 ≤ E.L ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hLpos]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ^ 25 ≤ Real.exp 25 := by simpa using two_pow_le_exp 25
    norm_num at h2; linarith
  have hlog2 : (Real.log E.L) ^ 2 ≤ 400 * E.L ^ (1 / 10 : ℝ) := by
    have hsq : (E.L ^ (1 / 20 : ℝ)) ^ 2 = E.L ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    have h1 := pow_le_pow_left₀ (Real.log_nonneg hL1) hlogL_rpow 2
    rw [mul_pow, hsq] at h1; linarith
  have h1_le : (1 : ℝ) ≤ E.L ^ (3 / 20 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have h20_10 : E.L ^ (1 / 20 : ℝ) ≤ E.L ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h10_320 : E.L ^ (1 / 10 : ℝ) ≤ E.L ^ (3 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h10_14 : E.L ^ (1 / 10 : ℝ) ≤ E.L ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hm_log : (m : ℝ) * Real.log E.L ≤ 20 * E.L ^ (3 / 20 : ℝ) := by
    have h1 := mul_le_mul hm hlogL_rpow (Real.log_nonneg hL1) (Real.rpow_pos_of_pos hLpos _).le
    have hr : E.L ^ (1 / 10 : ℝ) * E.L ^ (1 / 20 : ℝ) = E.L ^ (3 / 20 : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    linarith
  have hinner_m : 1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L ≤
      3000 * E.L ^ (3 / 20 : ℝ) := by
    linarith [hlog2, hm_log, hlogL_rpow, h1_le, h20_10, h10_320]
  have hm_term : (m : ℝ) * (1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L) ≤
      3000 * E.L ^ (1 / 4 : ℝ) := by
    have h1 := mul_le_mul hm hinner_m (by positivity) (Real.rpow_pos_of_pos hLpos _).le
    have hr : E.L ^ (1 / 10 : ℝ) * E.L ^ (3 / 20 : ℝ) = E.L ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    linarith
  have htot : 10 * Real.log E.L + (800 * Real.log E.L + (Real.log E.L) ^ 2) +
      (m : ℝ) * (1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L) ≤
      30000 * E.L ^ (1 / 4 : ℝ) := by
    linarith [hlogL_rpow, hlog2, h20_10, h10_14, hm_term]
  have hsq14 : E.L ^ (1 / 4 : ℝ) * E.L ^ (1 / 4 : ℝ) = E.L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hfinal := mul_le_mul_of_nonneg_right hL14_ge (Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ)).le
  linarith

private lemma main_walk_term_le (E : EnvData) (hL : Real.exp 100 ≤ E.L)
    {k : ℕ} (hkm : k + 1 ≤ ⌊E.L ^ (1 / 10 : ℝ)⌋₊) :
    2 * (E.bins.card : ℝ) * Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) *
      (E.L ^ (1 / 10 : ℝ)) *
      ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) *
        (Real.exp (-(E.L ^ (199 / 200 : ℝ))) * (2 + E.L)) *
        (stepBound E (k + 1)) ^ (k + 1)) ≤
    (1 / 2 : ℝ) * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
  have hLpos : 0 < E.L := lt_of_lt_of_le (Real.exp_pos 100) hL
  have hL1 : 1 ≤ E.L := E.hL1
  have hlogL100 : 100 ≤ Real.log E.L := by
    have h := Real.log_le_log (Real.exp_pos 100) hL; rwa [Real.log_exp] at h
  set m := k + 1
  have hm_le : (m : ℝ) ≤ E.L ^ (1 / 10 : ℝ) :=
    (by exact_mod_cast hkm : (m : ℝ) ≤ (⌊E.L ^ (1 / 10 : ℝ)⌋₊ : ℝ)).trans
      (Nat.floor_le (Real.rpow_pos_of_pos hLpos _).le)
  have hsb_pow := stepBound_pow_le E hL hm_le
  have hexp_bound := main_exp_le E hL hm_le
  have hpoly : 2 * (E.bins.card : ℝ) * E.L ^ (1 / 10 : ℝ) *
      ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * (2 + E.L)) ≤ Real.exp (10 * Real.log E.L) := by
    have hL1000 : (1000 : ℝ) ≤ E.L := by
      have h1 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by simpa using two_pow_le_exp 10
      have h2 : Real.exp 10 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
      norm_num at h1; linarith
    have hJle : (E.J : ℝ) ≤ E.L :=
      (J_le_logL E).trans (by linarith [Real.log_le_sub_one_of_pos hLpos])
    have hL10_le : E.L ^ (1 / 10 : ℝ) ≤ E.L :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one E.L)
    have hkle : (k : ℝ) ≤ E.L :=
      (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ (m : ℝ)).trans (hm_le.trans hL10_le)
    have h1 : 2 * (E.bins.card : ℝ) ≤ 202 * E.L ^ 2 := by linarith [bins_card_le E]
    have h2 : (E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * (2 + E.L) ≤ 3 * E.L ^ 4 := by
      have hJJ : (E.J : ℝ) * (E.J : ℝ) ≤ E.L ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) E.J]
      have hJJk : (E.J : ℝ) * (E.J : ℝ) * (k : ℝ) ≤ E.L ^ 3 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k, pow_nonneg hLpos.le 2]
      calc _ ≤ E.L ^ 3 * (3 * E.L) := mul_le_mul hJJk (by linarith) (by linarith) (by positivity)
        _ = 3 * E.L ^ 4 := by ring
    have h3 : 2 * (E.bins.card : ℝ) * E.L ^ (1 / 10 : ℝ) ≤ 202 * E.L ^ 3 := by
      calc _ ≤ (202 * E.L ^ 2) * E.L :=
            mul_le_mul h1 hL10_le (Real.rpow_pos_of_pos hLpos _).le (by positivity)
        _ = 202 * E.L ^ 3 := by ring
    have h4 : 2 * (E.bins.card : ℝ) * E.L ^ (1 / 10 : ℝ) *
        ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * (2 + E.L)) ≤ 606 * E.L ^ 7 := by
      calc _ ≤ (202 * E.L ^ 3) * (3 * E.L ^ 4) := mul_le_mul h3 h2 (by positivity) (by positivity)
        _ = 606 * E.L ^ 7 := by ring
    have h5 : 606 * E.L ^ 7 ≤ E.L ^ 10 := by
      have hE3 : (606 : ℝ) ≤ E.L ^ 3 := by nlinarith
      calc 606 * E.L ^ 7 ≤ E.L ^ 3 * E.L ^ 7 := by nlinarith [pow_pos hLpos 7]
        _ = E.L ^ 10 := by ring
    have h6 : E.L ^ 10 = Real.exp (10 * Real.log E.L) := by
      calc E.L ^ 10 = (Real.exp (Real.log E.L)) ^ 10 := by rw [Real.exp_log hLpos]
        _ = Real.exp ((10 : ℕ) * Real.log E.L) := (Real.exp_nat_mul _ 10).symm
        _ = Real.exp (10 * Real.log E.L) := by norm_num
    linarith
  have hfinal_exp : E.L ^ (1 / 2 : ℝ) - E.L ^ (199 / 200 : ℝ) ≤ -1 - E.L ^ (9 / 10 : ℝ) := by
    have hL19200_ge : (512 : ℝ) ≤ E.L ^ (19 / 200 : ℝ) := by
      have h1 : Real.exp 9 ≤ E.L ^ (19 / 200 : ℝ) := by
        rw [Real.rpow_def_of_pos hLpos]; exact Real.exp_le_exp.mpr (by linarith)
      have h2 : (2 : ℝ) ^ 9 ≤ Real.exp 9 := by simpa using two_pow_le_exp 9
      norm_num at h2; linarith
    have h12 : E.L ^ (1 / 2 : ℝ) ≤ E.L ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h1 : (1 : ℝ) ≤ E.L ^ (9 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hmul : E.L ^ (19 / 200 : ℝ) * E.L ^ (9 / 10 : ℝ) = E.L ^ (199 / 200 : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    nlinarith [hL19200_ge, Real.rpow_pos_of_pos hLpos (9 / 10 : ℝ)]
  have hexp_neg1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hrearr : 2 * (E.bins.card : ℝ) * Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) *
      E.L ^ (1 / 10 : ℝ) *
      ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) *
        (Real.exp (-(E.L ^ (199 / 200 : ℝ))) * (2 + E.L)) * (stepBound E m) ^ m) =
      (2 * (E.bins.card : ℝ) * E.L ^ (1 / 10 : ℝ) *
        ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) * (2 + E.L))) *
      Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) * (stepBound E m) ^ m *
      Real.exp (-(E.L ^ (199 / 200 : ℝ))) := by ring
  rw [hrearr]
  have hm1 := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (800 * Real.log E.L + (Real.log E.L) ^ 2)).le
  have hm2 := mul_le_mul hm1 hsb_pow (pow_nonneg (stepBound_nonneg E m) m) (by positivity)
  calc _ ≤ Real.exp (10 * Real.log E.L) * Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) *
          Real.exp ((m : ℝ) * (1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L)) *
          Real.exp (-(E.L ^ (199 / 200 : ℝ))) :=
        mul_le_mul_of_nonneg_right hm2 (Real.exp_pos _).le
    _ = Real.exp (10 * Real.log E.L + (800 * Real.log E.L + (Real.log E.L) ^ 2) +
          (m : ℝ) * (1 + (Real.log E.L) ^ 2 + 100 * (m : ℝ) * Real.log E.L + 16 * Real.log E.L) -
          E.L ^ (199 / 200 : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (E.L ^ (1 / 2 : ℝ) - E.L ^ (199 / 200 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (-1 - E.L ^ (9 / 10 : ℝ)) := Real.exp_le_exp.mpr hfinal_exp
    _ = Real.exp (-1) * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by rw [← Real.exp_add]; ring_nf
    _ ≤ (1 / 2 : ℝ) * Real.exp (-(E.L ^ (9 / 10 : ℝ))) :=
        mul_le_mul_of_nonneg_right hexp_neg1 (Real.exp_pos _).le

private lemma crt_walk_err_le (E : EnvData) (hL : Real.exp 100 ≤ E.L)
    {k : ℕ} (hkm : k + 1 ≤ ⌊E.L ^ (1 / 10 : ℝ)⌋₊) :
    (E.bins.card : ℝ) * Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) *
      (E.L ^ (1 / 10 : ℝ)) * Real.exp (-(E.L ^ (1000 : ℝ))) *
      (Fintype.card (Fin (k + 1) → Step E) : ℝ) ≤
    (1 / 2 : ℝ) * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
  have hLpos : 0 < E.L := lt_of_lt_of_le (Real.exp_pos 100) hL
  have hL20 : Real.exp 20 ≤ E.L :=
    (Real.exp_le_exp.mpr (by norm_num : (20 : ℝ) ≤ 100)).trans hL
  have hL1 : 1 ≤ E.L := E.hL1
  have hlogL_le : Real.log E.L ≤ E.L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  have hlogL_nn : 0 ≤ Real.log E.L := Real.log_nonneg hL1
  have hL10 : 10 ≤ E.L := by linarith [Real.add_one_le_exp (100 : ℝ)]
  set m := k + 1
  have hm_le : (m : ℝ) ≤ E.L := by
    have h1 : (m : ℝ) ≤ E.L ^ (1 / 10 : ℝ) :=
      (by exact_mod_cast hkm : (m : ℝ) ≤ (⌊E.L ^ (1 / 10 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (Real.rpow_pos_of_pos hLpos _).le)
    have h2 : E.L ^ (1 / 10 : ℝ) ≤ E.L :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one E.L)
    exact h1.trans h2
  have hcard_walk : (Fintype.card (Fin m → Step E) : ℝ) ≤ Real.exp (205 * E.L ^ 3) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc (Fintype.card (Step E) : ℝ) ^ m
        ≤ (Real.exp (205 * E.L ^ 2)) ^ m :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (step_card_le E hL20) m
      _ = Real.exp ((m : ℝ) * (205 * E.L ^ 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (205 * E.L ^ 3) := Real.exp_le_exp.mpr (by nlinarith [hm_le, hLpos])
  have hbins_exp : (E.bins.card : ℝ) ≤ Real.exp (101 * E.L ^ 2) :=
    (bins_card_le E).trans (by linarith [Real.add_one_le_exp (101 * E.L ^ 2)])
  have hL10_exp : E.L ^ (1 / 10 : ℝ) ≤ Real.exp E.L := by
    have h1 : E.L ^ (1 / 10 : ℝ) ≤ E.L :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one E.L)
    linarith [Real.add_one_le_exp E.L]
  have hBw_exp : Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) ≤ Real.exp (801 * E.L ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [hlogL_le, hlogL_nn, hL1])
  have h910 : E.L ^ (9 / 10 : ℝ) ≤ E.L ^ 3 := by
    calc E.L ^ (9 / 10 : ℝ) ≤ E.L ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = E.L ^ 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow1000 : 1200 * E.L ^ 3 + 1 ≤ E.L ^ (1000 : ℝ) := by
    have hLsq : (100 : ℝ) ≤ E.L ^ 2 := by nlinarith
    have h1201 : (1201 : ℝ) ≤ E.L ^ 4 := by
      have hsq : E.L ^ 4 = (E.L ^ 2) ^ 2 := by ring
      nlinarith
    calc 1200 * E.L ^ 3 + 1 ≤ 1201 * E.L ^ 3 := by nlinarith
      _ ≤ E.L ^ 4 * E.L ^ 3 := by nlinarith [pow_pos hLpos 3]
      _ = E.L ^ (7 : ℕ) := by ring
      _ = E.L ^ (7 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ E.L ^ (1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hexp_neg1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hm1 : (E.bins.card : ℝ) * Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) ≤
      Real.exp (101 * E.L ^ 2) * Real.exp (801 * E.L ^ 2) :=
    mul_le_mul hbins_exp hBw_exp (Real.exp_pos _).le (Real.exp_pos _).le
  have hm2 : (E.bins.card : ℝ) * Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) *
      E.L ^ (1 / 10 : ℝ) ≤
      Real.exp (101 * E.L ^ 2) * Real.exp (801 * E.L ^ 2) * Real.exp E.L :=
    mul_le_mul hm1 hL10_exp (Real.rpow_pos_of_pos hLpos _).le (by positivity)
  have hm3 : (E.bins.card : ℝ) * Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2) *
      E.L ^ (1 / 10 : ℝ) * Real.exp (-(E.L ^ (1000 : ℝ))) ≤
      Real.exp (101 * E.L ^ 2) * Real.exp (801 * E.L ^ 2) * Real.exp E.L *
        Real.exp (-(E.L ^ (1000 : ℝ))) :=
    mul_le_mul_of_nonneg_right hm2 (Real.exp_pos _).le
  calc _ ≤ Real.exp (101 * E.L ^ 2) * Real.exp (801 * E.L ^ 2) * Real.exp E.L *
          Real.exp (-(E.L ^ (1000 : ℝ))) * Real.exp (205 * E.L ^ 3) :=
        mul_le_mul hm3 hcard_walk (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp (101 * E.L ^ 2 + 801 * E.L ^ 2 + E.L + 205 * E.L ^ 3 - E.L ^ (1000 : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-1 - E.L ^ (9 / 10 : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [h910, hpow1000, hL1])
    _ = Real.exp (-1) * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ (1 / 2 : ℝ) * Real.exp (-(E.L ^ (9 / 10 : ℝ))) :=
        mul_le_mul_of_nonneg_right hexp_neg1 (Real.exp_pos _).le

end Asymptotics

private noncomputable def walkBoundK (E : EnvData) (k : ℕ) : ℝ :=
  2 * ((E.J : ℝ) * (E.J : ℝ) * (k : ℝ) *
      (Real.exp (-(E.L ^ (199 / 200 : ℝ))) * (2 + E.L)) *
      (stepBound E (k + 1)) ^ (k + 1)) +
  Real.exp (-(E.L ^ (1000 : ℝ))) * (Fintype.card (Fin (k + 1) → Step E) : ℝ)

theorem rare_bound :
    ∀ A : ℝ, 1000 ≤ A → ∀ W : ℝ, 10 ≤ W →
      Filter.Eventually (fun L : ℝ =>
        ∀ (E : EnvData), E.A = A → E.W = W → E.L = L →
        ∀ N : ℕ → ℕ, (∀ j ∈ E.bins, (N j : ℝ) ≤ 2 * E.T j) →
          (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
            ∑ e ∈ E.binPairs j,
              if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
                (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
              then uW e.2 * env e.1 (n : ℤ) else 0) ≤
            E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))))
      Filter.atTop := by
  intro A _hA W _hW
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 100)] with L hL E hEA hEW hEL N hN
  rw [← hEL] at hL
  have hLpos : 0 < E.L := lt_of_lt_of_le (Real.exp_pos 100) hL
  set M_len := ⌊E.L ^ (1 / 10 : ℝ)⌋₊
  have hMlen3 : 3 ≤ M_len := by
    refine Nat.le_floor ?_
    have h1 : Real.exp 10 ≤ E.L ^ (1 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hLpos]
      have hlog : 100 ≤ Real.log E.L := by
        have h := Real.log_le_log (Real.exp_pos 100) hL; rwa [Real.log_exp] at h
      exact Real.exp_le_exp.mpr (by linarith)
    linarith [Real.add_one_le_exp (10 : ℝ)]
  set B_w := Real.exp (800 * Real.log E.L + (Real.log E.L) ^ 2)
  have hBw_nn : 0 ≤ B_w := (Real.exp_pos _).le
  set Kset := Finset.Icc 2 (M_len - 1)
  have hKcard : (Kset.card : ℝ) ≤ E.L ^ (1 / 10 : ℝ) := by
    have hc : Kset.card ≤ M_len := by dsimp only [Kset]; simp; omega
    exact (by exact_mod_cast hc : (Kset.card : ℝ) ≤ (M_len : ℝ)).trans
      (Nat.floor_le (Real.rpow_pos_of_pos hLpos _).le)
  have hper_j : ∀ j ∈ E.bins,
      (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
        ∑ e ∈ E.binPairs j,
          (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
            (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      B_w * ∑ k ∈ Kset, walkBoundK E k := by
    intro j hj
    have hinner_n : ∀ n ∈ Finset.Icc 1 (N j),
        (∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
            (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
        if E.rare j (n : ℤ) then B_w else 0 := by
      intro n _
      by_cases hcond : (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
          (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
      · rw [ite_eq_left hcond.2.2]
        have hEq : ∑ e ∈ E.binPairs j,
            (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
              (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
            then uW e.2 * env e.1 (n : ℤ) else 0) =
            ∑ e ∈ E.binPairs j, (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hqn : e.2 ∣ n
          · rw [ite_eq_left ⟨hqn, hcond⟩, ite_eq_left hqn]
          · rw [ite_eq_right (by tauto), ite_eq_right hqn]
        rw [hEq]
        exact decouple_inner_sum E j n hcond.1 hcond.2.1
      · have hzero : ∑ e ∈ E.binPairs j,
            (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
              (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
            then uW e.2 * env e.1 (n : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => ite_eq_right (by tauto)
        rw [hzero]; split_ifs; exact hBw_nn; exact le_rfl
    have hrare_sub : (Finset.Icc 1 (N j)).filter (fun n : ℕ => E.rare j (n : ℤ)) ⊆
        Kset.biUnion (fun k =>
          ((Finset.univ : Finset (Fin (k + 1) → Step E)).filter
            (fun f => E.fwdProhib (walkRaw E f))).biUnion
            (fun f => (Finset.Icc 1 (N j)).filter (fun n : ℕ => walkMatch E f (n : ℤ)))) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨k, hk2, hkU, f, hfwd, hmatch⟩ := lift_rare_walk E j (n : ℤ) hn.2
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, by omega⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfwd⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hn.1, hmatch⟩
    have hcard_rare : (((Finset.Icc 1 (N j)).filter (fun n : ℕ => E.rare j (n : ℤ))).card : ℝ) ≤
        ∑ k ∈ Kset, ∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → Step E)).filter
          (fun f => E.fwdProhib (walkRaw E f)),
          (((Finset.Icc 1 (N j)).filter (fun n : ℕ => walkMatch E f (n : ℤ))).card : ℝ) := by
      have hN1 : ((Finset.Icc 1 (N j)).filter (fun n : ℕ => E.rare j (n : ℤ))).card ≤
          ∑ k ∈ Kset, ∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → Step E)).filter
            (fun f => E.fwdProhib (walkRaw E f)),
            ((Finset.Icc 1 (N j)).filter (fun n : ℕ => walkMatch E f (n : ℤ))).card := by
        calc _ ≤ (Kset.biUnion _).card := Finset.card_le_card hrare_sub
          _ ≤ ∑ k ∈ Kset, (((Finset.univ : Finset (Fin (k + 1) → Step E)).filter
                (fun f => E.fwdProhib (walkRaw E f))).biUnion _).card := Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun k _ => Finset.card_biUnion_le
      exact_mod_cast hN1
    have hTpos := T_pos E j
    have hTinv_le := T_inv_le_exp E j
    have hper_k : ∀ k ∈ Kset,
        (E.T j)⁻¹ * ∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → Step E)).filter
          (fun f => E.fwdProhib (walkRaw E f)),
          (((Finset.Icc 1 (N j)).filter (fun n : ℕ => walkMatch E f (n : ℤ))).card : ℝ) ≤
        walkBoundK E k := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [Finset.mul_sum]
      have hterm_f : ∀ f : Fin (k + 1) → Step E,
          (E.T j)⁻¹ * (((Finset.Icc 1 (N j)).filter (fun n : ℕ => walkMatch E f (n : ℤ))).card : ℝ) ≤
          2 * (walkMod E f : ℝ)⁻¹ + Real.exp (-(E.L ^ (1000 : ℝ))) := by
        intro f
        have hc := card_Icc_walkMatch_le E f (N j)
        have hc2 : (((Finset.Icc 1 (N j)).filter (fun n : ℕ => walkMatch E f (n : ℤ))).card : ℝ) ≤
            2 * E.T j / (walkMod E f : ℝ) + 1 := by
          have := div_le_div_of_nonneg_right (hN j hj) (Nat.cast_nonneg (α := ℝ) (walkMod E f))
          linarith
        have hmul := mul_le_mul_of_nonneg_left hc2 (inv_nonneg.mpr hTpos.le)
        have heq : (E.T j)⁻¹ * (2 * E.T j / (walkMod E f : ℝ) + 1) =
            2 * (walkMod E f : ℝ)⁻¹ + (E.T j)⁻¹ := by
          have hTne : E.T j ≠ 0 := hTpos.ne'
          field_simp [hTne]
        rw [heq] at hmul; linarith
      calc ∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → Step E)).filter
              (fun f => E.fwdProhib (walkRaw E f)), _
          ≤ ∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → Step E)).filter
              (fun f => E.fwdProhib (walkRaw E f)),
              (2 * (walkMod E f : ℝ)⁻¹ + Real.exp (-(E.L ^ (1000 : ℝ)))) :=
            Finset.sum_le_sum fun f _ => hterm_f f
        _ = 2 * (∑ f : Fin (k + 1) → Step E,
              if E.fwdProhib (walkRaw E f) then (walkMod E f : ℝ)⁻¹ else 0) +
            (((Finset.univ : Finset (Fin (k + 1) → Step E)).filter
              (fun f => E.fwdProhib (walkRaw E f))).card : ℝ) * Real.exp (-(E.L ^ (1000 : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter, Finset.sum_const,
              nsmul_eq_mul]
        _ ≤ walkBoundK E k := by
            unfold walkBoundK
            have h1 := mul_le_mul_of_nonneg_left (sum_validWalks_inv_le E hk2) (by norm_num : (0 : ℝ) ≤ 2)
            have h2 : (((Finset.univ : Finset (Fin (k + 1) → Step E)).filter
                (fun f => E.fwdProhib (walkRaw E f))).card : ℝ) ≤
                (Fintype.card (Fin (k + 1) → Step E) : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ
            have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(E.L ^ (1000 : ℝ)))).le
            linarith
    calc (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
          ∑ e ∈ E.binPairs j,
            (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
              (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
            then uW e.2 * env e.1 (n : ℤ) else 0)
        ≤ (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), (if E.rare j (n : ℤ) then B_w else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_n) (inv_nonneg.mpr hTpos.le)
      _ = B_w * ((E.T j)⁻¹ * (((Finset.Icc 1 (N j)).filter (fun n : ℕ => E.rare j (n : ℤ))).card : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ B_w * ((E.T j)⁻¹ * ∑ k ∈ Kset, ∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → Step E)).filter
            (fun f => E.fwdProhib (walkRaw E f)),
            (((Finset.Icc 1 (N j)).filter (fun n : ℕ => walkMatch E f (n : ℤ))).card : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcard_rare (inv_nonneg.mpr hTpos.le)) hBw_nn
      _ = B_w * ∑ k ∈ Kset, (E.T j)⁻¹ * ∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → Step E)).filter
            (fun f => E.fwdProhib (walkRaw E f)),
            (((Finset.Icc 1 (N j)).filter (fun n : ℕ => walkMatch E f (n : ℤ))).card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ B_w * ∑ k ∈ Kset, walkBoundK E k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_k) hBw_nn
  have hsum_j :
      (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
        ∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
            (deg E.P (n : ℤ) : ℝ) ≤ 6 * E.W * (E.J : ℝ) ∧ E.rare j (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      (E.bins.card : ℝ) * B_w * ∑ k ∈ Kset, walkBoundK E k := by
    calc _ ≤ ∑ _j ∈ E.bins, (B_w * ∑ k ∈ Kset, walkBoundK E k) := Finset.sum_le_sum hper_j
      _ = (E.bins.card : ℝ) * B_w * ∑ k ∈ Kset, walkBoundK E k := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hL10_pos : 0 < E.L ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hper_k_bound : ∀ k ∈ Kset,
      (E.bins.card : ℝ) * B_w * walkBoundK E k ≤
      (E.L ^ (1 / 10 : ℝ))⁻¹ * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkm : k + 1 ≤ ⌊E.L ^ (1 / 10 : ℝ)⌋₊ := by omega
    have hmain := main_walk_term_le E hL hkm
    have herr := crt_walk_err_le E hL hkm
    rw [← div_eq_inv_mul, le_div_iff₀' hL10_pos]
    unfold walkBoundK
    dsimp only [B_w]
    linarith
  have hfinal_le : (E.bins.card : ℝ) * B_w * ∑ k ∈ Kset, walkBoundK E k ≤
      Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Kset, (E.bins.card : ℝ) * B_w * walkBoundK E k
        ≤ ∑ _k ∈ Kset, (E.L ^ (1 / 10 : ℝ))⁻¹ * Real.exp (-(E.L ^ (9 / 10 : ℝ))) :=
          Finset.sum_le_sum hper_k_bound
      _ = (Kset.card : ℝ) * (E.L ^ (1 / 10 : ℝ))⁻¹ * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ 1 * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [← div_eq_mul_inv, div_le_one hL10_pos]
          exact hKcard
      _ = Real.exp (-(E.L ^ (9 / 10 : ℝ))) := one_mul _
  have hSV := SV_ge_one E
  have hexp_pos := Real.exp_pos (-(E.L ^ (9 / 10 : ℝ)))
  calc _ ≤ Real.exp (-(E.L ^ (9 / 10 : ℝ))) := hsum_j.trans hfinal_le
    _ ≤ E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by nlinarith

end EpsOai007DeletedEnvelope
