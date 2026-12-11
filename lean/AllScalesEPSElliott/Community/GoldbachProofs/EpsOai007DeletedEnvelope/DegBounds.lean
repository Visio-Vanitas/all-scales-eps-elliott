import Mathlib
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope.Defs


/-!
Vendored from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0 License)
Upstream path: `lean/Conjectures/Erdos/EpsOai007DeletedEnvelope/DegBounds.lean`
Upstream commit: `22b6047970b32bf741b4381b3250bb02f847ca40`
-/

/-!
# Degree tail bounds for `E.Q` and `E.P`

Proves `degQ_bound` and `degP_bound` using an elementary dyadic Chebyshev bound on
`∑ p ∈ E.Q, (p : ℝ)⁻¹`, divisor expansion of `env`, and CRT residue-class counting.
-/

namespace EpsOai007DeletedEnvelope

open Finset Classical

section Helpers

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

private lemma sum_powersetCard_dvd_eq_choose (Rset : Finset ℕ) (n : ℤ) (k : ℕ) :
    ∑ R ∈ Rset.powersetCard k, (if ∀ p ∈ R, (p : ℤ) ∣ n then (1 : ℝ) else 0) =
      (Nat.choose (deg Rset n) k : ℝ) := by
  rw [Finset.sum_boole]
  have hEq : (Rset.powersetCard k).filter (fun R : Finset ℕ => ∀ p ∈ R, (p : ℤ) ∣ n) =
      (Rset.filter (fun p : ℕ => (p : ℤ) ∣ n)).powersetCard k := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hdvd⟩
      exact ⟨fun p hp => ⟨hsub hp, hdvd p hp⟩, hcard⟩
    · rintro ⟨hall, hcard⟩
      exact ⟨⟨fun p hp => (hall hp).1, hcard⟩, fun p hp => (hall hp).2⟩
  rw [hEq, Finset.card_powersetCard, deg]

private lemma D_prod_primeFactors (E : EnvData) {d : ℕ} (hd : d ∈ E.D) :
    ∏ p ∈ d.primeFactors, p = d := by
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hd
  have hpr : ∀ i : Fin E.J, Nat.Prime (t i : ℕ) := fun i => (E.hband i _ (t i).2).1
  have hne : ∀ i j : Fin E.J, i ≠ j → (t i : ℕ) ≠ (t j : ℕ) := by
    intro i j hij hEq
    exact Finset.disjoint_left.mp (E.hdisj i j hij) (t i).2 (hEq ▸ (t j).2)
  have hprod_pf : ∀ s : Finset (Fin E.J),
      (∏ i ∈ s, (t i : ℕ)).primeFactors = s.image (fun i => (t i : ℕ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hs0 : ∏ i ∈ s, (t i : ℕ) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; exact fun i _ => (hpr i).ne_zero
      rw [Finset.prod_insert ha, Nat.primeFactors_mul (hpr a).ne_zero hs0,
        (hpr a).primeFactors, ih, Finset.image_insert, Finset.singleton_union]
  rw [hprod_pf Finset.univ, Finset.prod_image]
  intro i _ j _ hEq
  by_contra hij; exact hne i j hij hEq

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

private lemma P_card_le_exp (E : EnvData) : (E.P.card : ℝ) ≤ Real.exp E.L := by
  have hsub : E.P ⊆ Finset.Icc 1 ⌊Real.exp E.L⌋₊ := by
    intro p hp
    obtain ⟨hpr, _, _, hlog⟩ := E.P_prime hp
    refine Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor ?_⟩
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    rw [← Real.exp_log hppos]
    exact Real.exp_le_exp.mpr hlog
  have hle : E.P.card ≤ ⌊Real.exp E.L⌋₊ := by
    calc E.P.card ≤ (Finset.Icc 1 ⌊Real.exp E.L⌋₊).card := Finset.card_le_card hsub
      _ = ⌊Real.exp E.L⌋₊ := by simp
  exact (by exact_mod_cast hle : (E.P.card : ℝ) ≤ (⌊Real.exp E.L⌋₊ : ℝ)).trans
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

private lemma sum_bins_uW_inv_le (E : EnvData) :
    ∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ ≤ E.S * E.V := by
  have hdisj : Set.PairwiseDisjoint (E.bins : Set ℕ) E.binPairs := fun _ _ _ _ hne =>
    E.binPairs_disjoint hne
  rw [← Finset.sum_biUnion hdisj]
  have hsub : E.bins.biUnion E.binPairs ⊆ E.D ×ˢ (E.Q.powerset.image padProd) := by
    intro e he
    obtain ⟨j, _, hje⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp hje).1
  have hle : ∑ e ∈ E.bins.biUnion E.binPairs, (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ ≤
      ∑ e ∈ E.D ×ˢ (E.Q.powerset.image padProd), (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
      mul_nonneg (div_nonneg (EnvData.uW_nonneg _) (Nat.cast_nonneg _))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hprod : ∑ e ∈ E.D ×ˢ (E.Q.powerset.image padProd), (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ =
      (∑ d ∈ E.D, (d : ℝ)⁻¹) * (∑ q ∈ E.Q.powerset.image padProd, uW q / (q : ℝ)) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hQsum : ∑ q ∈ E.Q.powerset.image padProd, uW q / (q : ℝ) = E.S := by
    rw [Finset.sum_image (fun s hs t ht hEq => E.padProd_injOn hs ht hEq), ← E.sum_uW_inv_Q]
    refine Finset.sum_congr rfl fun qS hqS => ?_
    have hqsub : qS ⊆ E.Q := Finset.mem_powerset.mp hqS
    rw [uW, E.padProd_primeFactors hqsub]
  rw [hprod, E.sum_inv_D, hQsum, mul_comm] at hle
  exact hle

private lemma sum_bins_uW_le (E : EnvData) (hL : Real.exp 20 ≤ E.L) :
    ∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2 ≤ Real.exp (500 * E.L ^ 2) := by
  have hLpos : 0 < E.L := lt_of_lt_of_le (Real.exp_pos 20) hL
  have hL1 : 1 ≤ E.L := E.hL1
  have hlogL_le : Real.log E.L ≤ E.L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  have hlogL_nn : 0 ≤ Real.log E.L := Real.log_nonneg hL1
  set mQ := ⌊100 * Real.log E.L⌋₊
  have hmQ_nn : (0 : ℝ) ≤ (mQ : ℝ) := Nat.cast_nonneg _
  have hmQ_le : (mQ : ℝ) ≤ 100 * E.L :=
    (Nat.floor_le (by positivity)).trans (by linarith)
  set Qtrunc := (E.Q.powerset.filter (fun s => s.card ≤ mQ)).image padProd
  have hdisj : Set.PairwiseDisjoint (E.bins : Set ℕ) E.binPairs := fun _ _ _ _ hne =>
    E.binPairs_disjoint hne
  rw [← Finset.sum_biUnion hdisj]
  have hsub : E.bins.biUnion E.binPairs ⊆ E.D ×ˢ Qtrunc := by
    intro e he
    obtain ⟨j, _, hje⟩ := Finset.mem_biUnion.mp he
    rw [EnvData.binPairs, Finset.mem_filter, Finset.mem_product] at hje
    refine Finset.mem_product.mpr ⟨hje.1.1, ?_⟩
    obtain ⟨qS, hqS, hEq⟩ := Finset.mem_image.mp hje.1.2
    refine Finset.mem_image.mpr ⟨qS, Finset.mem_filter.mpr ⟨hqS, ?_⟩, hEq⟩
    have hpf : e.2.primeFactors = qS := by
      rw [← hEq]; exact E.padProd_primeFactors (Finset.mem_powerset.mp hqS)
    rw [← hpf]
    exact Nat.le_floor hje.2.1
  have hQtrunc_card : (Qtrunc.card : ℝ) ≤ ((mQ : ℝ) + 1) * Real.exp (E.L * (mQ : ℝ)) := by
    have hsub2 : E.Q.powerset.filter (fun s => s.card ≤ mQ) ⊆
        (Finset.range (mQ + 1)).biUnion (fun c => E.Q.powersetCard c) := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_powerset] at hs
      exact Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨hs.1, rfl⟩⟩
    have hc1 : Qtrunc.card ≤ ((Finset.range (mQ + 1)).biUnion (fun c => E.Q.powersetCard c)).card :=
      Finset.card_image_le.trans (Finset.card_le_card hsub2)
    have hc2 : ((Finset.range (mQ + 1)).biUnion (fun c => E.Q.powersetCard c)).card ≤
        ∑ c ∈ Finset.range (mQ + 1), (E.Q.powersetCard c).card := Finset.card_biUnion_le
    have hcR : (Qtrunc.card : ℝ) ≤ ∑ c ∈ Finset.range (mQ + 1), ((Nat.choose E.Q.card c : ℕ) : ℝ) := by
      have h3 : Qtrunc.card ≤ ∑ c ∈ Finset.range (mQ + 1), Nat.choose E.Q.card c := by
        simpa [Finset.card_powersetCard] using hc1.trans hc2
      exact_mod_cast h3
    calc (Qtrunc.card : ℝ)
        ≤ ∑ c ∈ Finset.range (mQ + 1), ((Nat.choose E.Q.card c : ℕ) : ℝ) := hcR
      _ ≤ ∑ _c ∈ Finset.range (mQ + 1), Real.exp (E.L * (mQ : ℝ)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hcm : c ≤ mQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
          have hch : ((Nat.choose E.Q.card c : ℕ) : ℝ) ≤ (E.Q.card : ℝ) ^ c := by
            exact_mod_cast choose_le_pow_nat E.Q.card c
          have hpow1 : (E.Q.card : ℝ) ^ c ≤ (Real.exp E.L) ^ c :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Q_card_le_exp E) c
          have hpow2 : (Real.exp E.L) ^ c ≤ (Real.exp E.L) ^ mQ :=
            pow_le_pow_right₀ (Real.one_le_exp hLpos.le) hcm
          have hpow3 : (Real.exp E.L) ^ mQ = Real.exp (E.L * (mQ : ℝ)) := by
            rw [← Real.exp_nat_mul, mul_comm]
          exact hch.trans (hpow1.trans (hpow2.trans_eq hpow3))
      _ = ((mQ : ℝ) + 1) * Real.exp (E.L * (mQ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have huW_le : ∀ e ∈ E.D ×ˢ Qtrunc, uW e.2 ≤ Real.exp (2 * (mQ : ℝ)) := by
    intro e he
    obtain ⟨qS, hqS, hEq⟩ := Finset.mem_image.mp (Finset.mem_product.mp he).2
    rw [Finset.mem_filter, Finset.mem_powerset] at hqS
    have hpf : e.2.primeFactors = qS := by
      rw [← hEq]; exact E.padProd_primeFactors hqS.1
    rw [uW, hpf]
    have h4le : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc (4 : ℝ) ^ qS.card ≤ (Real.exp 2) ^ qS.card := pow_le_pow_left₀ (by norm_num) h4le _
      _ ≤ (Real.exp 2) ^ mQ := pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hqS.2
      _ = Real.exp (2 * (mQ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  calc ∑ e ∈ E.bins.biUnion E.binPairs, uW e.2
      ≤ ∑ e ∈ E.D ×ˢ Qtrunc, uW e.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => EnvData.uW_nonneg _
    _ ≤ ∑ _e ∈ E.D ×ˢ Qtrunc, Real.exp (2 * (mQ : ℝ)) := Finset.sum_le_sum huW_le
    _ = (E.D.card : ℝ) * (Qtrunc.card : ℝ) * Real.exp (2 * (mQ : ℝ)) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ Real.exp (2 * E.L) * (((mQ : ℝ) + 1) * Real.exp (E.L * (mQ : ℝ))) * Real.exp (2 * (mQ : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul (D_card_le_exp E) hQtrunc_card (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (2 * E.L) * (Real.exp (mQ : ℝ) * Real.exp (E.L * (mQ : ℝ))) * Real.exp (2 * (mQ : ℝ)) := by
        have hm1 : (mQ : ℝ) + 1 ≤ Real.exp (mQ : ℝ) := Real.add_one_le_exp _
        gcongr
    _ = Real.exp (2 * E.L + (mQ : ℝ) + E.L * (mQ : ℝ) + 2 * (mQ : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (500 * E.L ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hmQ_le, hmQ_nn, hL1]

private lemma sum_Icc_uW_env_choose_le (E : EnvData) (e : ℕ × ℕ)
    (hd : e.1 ∈ E.D) (hq : e.2 ∈ E.Q.powerset.image padProd)
    (Rset : Finset ℕ) (hRsub : Rset ⊆ E.Q ∪ E.P)
    (hdisjD : Disjoint e.1.primeFactors Rset) (hdisjQ : Disjoint e.2.primeFactors Rset)
    (k N : ℕ) (T : ℝ) (hT : 0 < T) (hN : (N : ℝ) ≤ 2 * T) :
    T⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0) ≤
    2 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ *
      ((∑ p ∈ Rset, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ)) +
    T⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * (Rset.card : ℝ) ^ k := by
  obtain ⟨hd_card, hd_sub, _, _, _⟩ := E.D_mem_primeFactors hd
  obtain ⟨qS, hqS_mem, hqEq⟩ := Finset.mem_image.mp hq
  have hqS_sub : qS ⊆ E.Q := Finset.mem_powerset.mp hqS_mem
  have hq_pf : e.2.primeFactors = qS := by rw [← hqEq]; exact E.padProd_primeFactors hqS_sub
  have hq_prod : ∏ p ∈ e.2.primeFactors, p = e.2 := by rw [hq_pf, ← hqEq]; rfl
  have hd_prod : ∏ p ∈ e.1.primeFactors, p = e.1 := D_prod_primeFactors E hd
  have hRpr : ∀ p ∈ Rset, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp (hRsub hp) with hQ | hP
    · exact (E.Q_prime hQ).1
    · exact (E.P_prime hP).1
  have hq_pr : ∀ p ∈ e.2.primeFactors, Nat.Prime p := fun p hp =>
    (E.Q_prime (hqS_sub (hq_pf ▸ hp))).1
  have hd_pr : ∀ p ∈ e.1.primeFactors, Nat.Prime p := fun p hp =>
    (E.P_prime (hd_sub hp)).1
  have hdisj_qd : Disjoint e.2.primeFactors e.1.primeFactors :=
    E.disjoint_Q_P.mono (hq_pf ▸ hqS_sub) hd_sub
  have hexpand : ∑ n ∈ Finset.Icc 1 N,
      (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0) =
      ∑ s ∈ e.1.primeFactors.powerset, ∑ R ∈ Rset.powersetCard k,
        uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) *
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          ((∏ p ∈ e.2.primeFactors ∪ s ∪ R, p : ℕ) : ℤ) ∣ (n : ℤ) + 0)).card : ℝ) := by
    have hstep1 : ∀ n ∈ Finset.Icc 1 N,
        (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0) =
        ∑ s ∈ e.1.primeFactors.powerset, ∑ R ∈ Rset.powersetCard k,
          uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) *
          (if ((∏ p ∈ e.2.primeFactors ∪ s ∪ R, p : ℕ) : ℤ) ∣ (n : ℤ) + 0 then (1 : ℝ) else 0) := by
      intro n _
      rw [EnvData.env_eq_sum_powerset, ← sum_powersetCard_dvd_eq_choose]
      have h1 : ∀ s ∈ e.1.primeFactors.powerset, ∀ R ∈ Rset.powersetCard k,
          (((∏ p ∈ e.2.primeFactors ∪ s ∪ R, p : ℕ) : ℤ) ∣ (n : ℤ) + 0) ↔
          (e.2 ∣ n ∧ (∀ p ∈ s, (p : ℤ) ∣ (n : ℤ)) ∧ (∀ p ∈ R, (p : ℤ) ∣ (n : ℤ))) := by
        intro s hs R hR
        have hs_sub : s ⊆ e.1.primeFactors := Finset.mem_powerset.mp hs
        have hR_sub : R ⊆ Rset := (Finset.mem_powersetCard.mp hR).1
        have hUpr : ∀ p ∈ e.2.primeFactors ∪ s ∪ R, Nat.Prime p := by
          intro p hp
          rcases Finset.mem_union.mp hp with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact hq_pr p h1
            · exact hd_pr p (hs_sub h2)
          · exact hRpr p (hR_sub h3)
        rw [add_zero, prod_primes_dvd_iff hUpr]
        have hq_iff : e.2 ∣ n ↔ ∀ p ∈ e.2.primeFactors, (p : ℤ) ∣ (n : ℤ) := by
          rw [← Int.ofNat_dvd]
          conv_lhs => rw [← hq_prod]
          exact prod_primes_dvd_iff hq_pr (n : ℤ)
        rw [hq_iff]
        simp only [Finset.mem_union]
        constructor
        · intro hall
          exact ⟨fun p hp => hall p (Or.inl (Or.inl hp)),
            fun p hp => hall p (Or.inl (Or.inr hp)),
            fun p hp => hall p (Or.inr hp)⟩
        · rintro ⟨h1, h2, h3⟩ p (⟨hp | hp⟩ | hp)
          · exact h1 p hp
          · exact h2 p hp
          · exact h3 p hp
      by_cases hqn : e.2 ∣ n
      · rw [ite_eq_left hqn, Finset.mul_sum (a := uW e.2), Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R hR => ?_
        by_cases hsn : ∀ p ∈ s, (p : ℤ) ∣ (n : ℤ)
        · by_cases hRn : ∀ p ∈ R, (p : ℤ) ∣ (n : ℤ)
          · have hboth : ((∏ p ∈ e.2.primeFactors ∪ s ∪ R, p : ℕ) : ℤ) ∣ (n : ℤ) + 0 :=
              (h1 s hs R hR).mpr ⟨hqn, hsn, hRn⟩
            rw [ite_eq_left hsn, ite_eq_left hRn, ite_eq_left hboth]; ring
          · have hnot : ¬(((∏ p ∈ e.2.primeFactors ∪ s ∪ R, p : ℕ) : ℤ) ∣ (n : ℤ) + 0) :=
              fun h => hRn ((h1 s hs R hR).mp h).2.2
            rw [ite_eq_left hsn, ite_eq_right hRn, ite_eq_right hnot]; ring
        · have hnot : ¬(((∏ p ∈ e.2.primeFactors ∪ s ∪ R, p : ℕ) : ℤ) ∣ (n : ℤ) + 0) :=
            fun h => hsn ((h1 s hs R hR).mp h).2.1
          rw [ite_eq_right hsn, ite_eq_right hnot]; ring
      · rw [ite_eq_right hqn]
        symm
        refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun R hR => ?_
        have hnot : ¬(((∏ p ∈ e.2.primeFactors ∪ s ∪ R, p : ℕ) : ℤ) ∣ (n : ℤ) + 0) :=
          fun h => hqn ((h1 s hs R hR).mp h).1
        rw [ite_eq_right hnot, mul_zero]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.mul_sum, Finset.sum_boole]
  rw [hexpand, Finset.mul_sum]
  have hterm : ∀ s ∈ e.1.primeFactors.powerset, ∀ R ∈ Rset.powersetCard k,
      T⁻¹ * (uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) *
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          ((∏ p ∈ e.2.primeFactors ∪ s ∪ R, p : ℕ) : ℤ) ∣ (n : ℤ) + 0)).card : ℝ)) ≤
      2 * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * (∏ p ∈ R, (p : ℝ)⁻¹) +
      T⁻¹ * uW e.2 := by
    intro s hs R hR
    have hs_sub : s ⊆ e.1.primeFactors := Finset.mem_powerset.mp hs
    have hR_sub : R ⊆ Rset := (Finset.mem_powersetCard.mp hR).1
    have hdisj_qs : Disjoint e.2.primeFactors s := hdisj_qd.mono_right hs_sub
    have hdisj_qR : Disjoint e.2.primeFactors R := hdisjQ.mono_right hR_sub
    have hdisj_sR : Disjoint s R := hdisjD.mono hs_sub hR_sub
    have hdisj_qsR : Disjoint (e.2.primeFactors ∪ s) R :=
      Finset.disjoint_union_left.mpr ⟨hdisj_qR, hdisj_sR⟩
    set M := ∏ p ∈ e.2.primeFactors ∪ s ∪ R, p
    have hM_eq : M = e.2 * (∏ p ∈ s, p) * (∏ p ∈ R, p) := by
      dsimp only [M]
      rw [Finset.prod_union hdisj_qsR, Finset.prod_union hdisj_qs, hq_prod]
    have hMpos : 0 < M := by
      rw [hM_eq]
      refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_
      · rw [← hqEq]; exact E.padProd_pos hqS_sub
      · exact Finset.prod_pos fun p hp => (hd_pr p (hs_sub hp)).pos
      · exact Finset.prod_pos fun p hp => (hRpr p (hR_sub hp)).pos
    have hcnt := EnvData.card_Icc_dvd_shift_le N M hMpos 0
    have hcnt2 : (((Finset.Icc 1 N).filter (fun n : ℕ => (M : ℤ) ∣ (n : ℤ) + 0)).card : ℝ) ≤
        2 * T / (M : ℝ) + 1 := by
      have : (N : ℝ) / (M : ℝ) ≤ 2 * T / (M : ℝ) :=
        div_le_div_of_nonneg_right hN (Nat.cast_nonneg M)
      linarith
    have hpref_nn : 0 ≤ T⁻¹ * (uW e.2 * ∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) := by
      refine mul_nonneg (inv_nonneg.mpr hT.le) (mul_nonneg (EnvData.uW_nonneg _) ?_)
      exact Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    have hmul_le : T⁻¹ * (uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) *
        (((Finset.Icc 1 N).filter (fun n : ℕ => (M : ℤ) ∣ (n : ℤ) + 0)).card : ℝ)) ≤
        T⁻¹ * (uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹)) * (2 * T / (M : ℝ) + 1) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hcnt2 hpref_nn
    have hprod_d : (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) * ((∏ p ∈ s, p : ℕ) : ℝ)⁻¹ =
        (e.1 : ℝ)⁻¹ := by
      have h1 : ∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹ = (∏ p ∈ e.1.primeFactors \ s, (p : ℝ))⁻¹ :=
        Finset.prod_inv_distrib (s := e.1.primeFactors \ s) (f := fun p : ℕ => (p : ℝ))
      rw [h1, Nat.cast_prod, ← mul_inv,
        ← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hs_sub,
        ← Nat.cast_prod, hd_prod]
    have hmain_eq : T⁻¹ * (uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹)) * (2 * T / (M : ℝ)) =
        2 * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * (∏ p ∈ R, (p : ℝ)⁻¹) := by
      have hMR : (M : ℝ) = (e.2 : ℝ) * ((∏ p ∈ s, p : ℕ) : ℝ) * ((∏ p ∈ R, p : ℕ) : ℝ) := by
        rw [hM_eq]; push_cast; ring
      have hRinv : ((∏ p ∈ R, p : ℕ) : ℝ)⁻¹ = ∏ p ∈ R, (p : ℝ)⁻¹ := by
        rw [Nat.cast_prod, Finset.prod_inv_distrib]
      rw [hMR, div_eq_mul_inv, mul_inv, mul_inv, hRinv]
      have hTne : T ≠ 0 := hT.ne'
      calc T⁻¹ * (uW e.2 * ∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) *
            (2 * T * ((e.2 : ℝ)⁻¹ * ((∏ p ∈ s, p : ℕ) : ℝ)⁻¹ * ∏ p ∈ R, (p : ℝ)⁻¹))
          = (T⁻¹ * T) * 2 * (uW e.2 * (e.2 : ℝ)⁻¹) *
            ((∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) * ((∏ p ∈ s, p : ℕ) : ℝ)⁻¹) *
            (∏ p ∈ R, (p : ℝ)⁻¹) := by ring
        _ = 2 * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * (∏ p ∈ R, (p : ℝ)⁻¹) := by
            rw [inv_mul_cancel₀ hTne, one_mul, ← div_eq_mul_inv, hprod_d]
    have herr_le : T⁻¹ * (uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹)) * 1 ≤ T⁻¹ * uW e.2 := by
      rw [mul_one, ← mul_assoc]
      have hprod_le1 : ∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹ ≤ 1 := by
        calc ∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹
            ≤ ∏ _p ∈ e.1.primeFactors \ s, (1 : ℝ) :=
              EnvData.prod_le_prod_nn _ _ _ (fun _ _ => by positivity) fun p hp =>
                inv_le_one_of_one_le₀ (by exact_mod_cast (hd_pr p (Finset.mem_sdiff.mp hp).1).one_le)
          _ = 1 := by simp
      calc T⁻¹ * uW e.2 * ∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹
          ≤ T⁻¹ * uW e.2 * 1 :=
            mul_le_mul_of_nonneg_left hprod_le1
              (mul_nonneg (inv_nonneg.mpr hT.le) (EnvData.uW_nonneg _))
        _ = T⁻¹ * uW e.2 := mul_one _
    calc T⁻¹ * (uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) *
          (((Finset.Icc 1 N).filter (fun n : ℕ => (M : ℤ) ∣ (n : ℤ) + 0)).card : ℝ))
        ≤ T⁻¹ * (uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹)) * (2 * T / (M : ℝ)) +
          T⁻¹ * (uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹)) * 1 := by
            simpa [mul_add] using hmul_le
      _ ≤ 2 * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * (∏ p ∈ R, (p : ℝ)⁻¹) + T⁻¹ * uW e.2 := by
            rw [hmain_eq]; linarith
  calc ∑ s ∈ e.1.primeFactors.powerset, T⁻¹ * ∑ R ∈ Rset.powersetCard k,
        uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) *
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          ((∏ p ∈ e.2.primeFactors ∪ s ∪ R, p : ℕ) : ℤ) ∣ (n : ℤ) + 0)).card : ℝ)
      = ∑ s ∈ e.1.primeFactors.powerset, ∑ R ∈ Rset.powersetCard k,
        T⁻¹ * (uW e.2 * (∏ p ∈ e.1.primeFactors \ s, (p : ℝ)⁻¹) *
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          ((∏ p ∈ e.2.primeFactors ∪ s ∪ R, p : ℕ) : ℤ) ∣ (n : ℤ) + 0)).card : ℝ)) := by
        refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    _ ≤ ∑ s ∈ e.1.primeFactors.powerset, ∑ R ∈ Rset.powersetCard k,
        (2 * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * (∏ p ∈ R, (p : ℝ)⁻¹) + T⁻¹ * uW e.2) :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun R hR => hterm s hs R hR
    _ = (2 : ℝ) ^ E.J * (2 * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ *
          (∑ R ∈ Rset.powersetCard k, ∏ p ∈ R, (p : ℝ)⁻¹)) +
        (2 : ℝ) ^ E.J * ((Nat.choose Rset.card k : ℕ) : ℝ) * (T⁻¹ * uW e.2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_powersetCard, Finset.card_powerset, hd_card, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        ring
    _ ≤ 2 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ *
          ((∑ p ∈ Rset, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ)) +
        T⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * (Rset.card : ℝ) ^ k := by
        have h1 : ∑ R ∈ Rset.powersetCard k, ∏ p ∈ R, (p : ℝ)⁻¹ ≤
            (∑ p ∈ Rset, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ) :=
          EnvData.sum_powersetCard_prod_le Rset (fun p => (p : ℝ)⁻¹) (fun _ _ => by positivity) k
        have h2 : ((Nat.choose Rset.card k : ℕ) : ℝ) ≤ (Rset.card : ℝ) ^ k := by
          exact_mod_cast choose_le_pow_nat Rset.card k
        have hcoeff1 : 0 ≤ (2 : ℝ) ^ E.J * (2 * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹) :=
          mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num)
            (div_nonneg (EnvData.uW_nonneg _) (Nat.cast_nonneg _)))
            (inv_nonneg.mpr (Nat.cast_nonneg _)))
        have hcoeff2 : 0 ≤ (2 : ℝ) ^ E.J * (T⁻¹ * uW e.2) :=
          mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hT.le) (EnvData.uW_nonneg _))
        have hp1 := mul_le_mul_of_nonneg_left h1 hcoeff1
        have hp2 := mul_le_mul_of_nonneg_right h2 hcoeff2
        linarith

private lemma exp_crt_err_le (E : EnvData) (hL : Real.exp 20 ≤ E.L) :
    Real.exp (1000 * E.L ^ 2 - E.L ^ (1000 : ℝ)) ≤ Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
  have hL10 : 10 ≤ E.L := by
    have : (10 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    exact this.trans hL
  have hL1 : 1 ≤ E.L := by linarith
  have h910 : E.L ^ (9 / 10 : ℝ) ≤ E.L ^ 2 := by
    calc E.L ^ (9 / 10 : ℝ) ≤ E.L ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = E.L ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow6 : 1001 * E.L ^ 2 ≤ E.L ^ (1000 : ℝ) := by
    have hLsq : (100 : ℝ) ≤ E.L ^ 2 := by nlinarith
    have h1001 : (1001 : ℝ) ≤ E.L ^ 4 := by
      have hsq : E.L ^ 4 = (E.L ^ 2) ^ 2 := by ring
      nlinarith
    calc 1001 * E.L ^ 2 ≤ E.L ^ 4 * E.L ^ 2 := by nlinarith
      _ = E.L ^ (6 : ℕ) := by ring
      _ = E.L ^ (6 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ E.L ^ (1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  refine Real.exp_le_exp.mpr ?_
  linarith

private lemma T_inv_le_exp (E : EnvData) (j : ℕ) :
    (E.T j)⁻¹ ≤ Real.exp (-(E.L ^ (1000 : ℝ))) := by
  have hL1 : 1 ≤ E.L := E.hL1
  have hLA : E.L ^ (1000 : ℝ) ≤ E.L ^ E.A := Real.rpow_le_rpow_of_exponent_le hL1 E.hA
  have hTge : Real.exp (E.L ^ (1000 : ℝ)) ≤ E.T j :=
    (Real.exp_le_exp.mpr hLA).trans (E.hX.trans (E.T_ge_X j))
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hTge

private lemma T_pos (E : EnvData) (j : ℕ) : 0 < E.T j :=
  lt_of_lt_of_le (Real.exp_pos _) (E.hX.trans (E.T_ge_X j))

private lemma SV_ge_one (E : EnvData) : 1 ≤ E.S * E.V := by
  have hV : 1 ≤ E.V := by
    have hW1 : 1 ≤ E.W := by linarith [E.hW]
    exact (one_le_pow₀ hW1).trans E.V_ge_W_pow
  nlinarith [E.S_ge_one]

private lemma two_pow_J_le_exp_L (E : EnvData) : (2 : ℝ) ^ E.J ≤ Real.exp E.L := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hJle : (E.J : ℝ) ≤ E.L := by
    have hLpos : 0 < E.L := lt_of_lt_of_le zero_lt_one E.hL1
    have hlogL : Real.log E.L ≤ E.L := by linarith [Real.log_le_sub_one_of_pos hLpos]
    have hW : 1200 * E.W ≥ 1 := by linarith [E.hW]
    have hdiv : Real.log E.L / (1200 * E.W) ≤ Real.log E.L :=
      div_le_self (Real.log_nonneg E.hL1) hW
    exact E.hJU.trans (hdiv.trans hlogL)
  calc (2 : ℝ) ^ E.J ≤ (Real.exp 1) ^ E.J := pow_le_pow_left₀ (by norm_num) h2e E.J
    _ = Real.exp (E.J : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp E.L := Real.exp_le_exp.mpr hJle

private lemma factorial_inv_le_exp_div_pow (k : ℕ) (hk : 0 < (k : ℝ)) :
    ((k.factorial : ℝ))⁻¹ ≤ Real.exp (k : ℝ) / (k : ℝ) ^ k := by
  have hfac := EnvData.pow_div_exp_le_factorial k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hkk_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk k
  rw [inv_le_iff_one_le_mul₀ hfac_pos, div_mul_eq_mul_div, one_le_div hkk_pos, mul_comm]
  rw [div_le_iff₀ (Real.exp_pos _)] at hfac
  linarith

private lemma pow_div_factorial_le_ratio_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : 0 < (k : ℝ)) :
    x ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * x / (k : ℝ)) ^ k := by
  have hdiv := factorial_inv_le_exp_div_pow k hk
  calc x ^ k / (k.factorial : ℝ)
      = x ^ k * ((k.factorial : ℝ))⁻¹ := div_eq_mul_inv _ _
    _ ≤ x ^ k * (Real.exp (k : ℝ) / (k : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hdiv (pow_nonneg hx k)
    _ = (Real.exp 1 * x / (k : ℝ)) ^ k := by
        rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one],
          div_pow, mul_pow]
        ring

end Helpers

theorem degQ_bound :
    ∀ A : ℝ, 1000 ≤ A → ∀ W : ℝ, 10 ≤ W →
      Filter.Eventually (fun L : ℝ =>
        ∀ (E : EnvData), E.A = A → E.W = W → E.L = L →
        ∀ N : ℕ → ℕ, (∀ j ∈ E.bins, (N j : ℝ) ≤ 2 * E.T j) →
          (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
            ∑ e ∈ E.binPairs j,
              if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
              then uW e.2 * env e.1 (n : ℤ) else 0) ≤
            4 * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ) + Real.exp (-(E.L ^ (9 / 10 : ℝ)))))
      Filter.atTop := by
  intro A _hA W _hW
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 20)] with L hL E hEA hEW hEL N hN
  rw [← hEL] at hL
  have hlogL20 : 20 ≤ Real.log E.L := by
    have h := Real.log_le_log (Real.exp_pos 20) hL
    rwa [Real.log_exp] at h
  have hLpos : 0 < E.L := lt_of_lt_of_le (Real.exp_pos 20) hL
  have hlogL_le : Real.log E.L ≤ E.L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  set k := ⌊300 * Real.log E.L⌋₊
  have hk_ge : 200 * Real.log E.L ≤ (k : ℝ) := by
    have h1 := Nat.lt_floor_add_one (300 * Real.log E.L)
    linarith
  have hk_le : (k : ℝ) ≤ 300 * E.L :=
    (Nat.floor_le (by linarith)).trans (by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have htail : (∑ p ∈ E.Q, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ) ≤ E.L ^ (-100 : ℝ) := by
    have hQsum : ∑ p ∈ E.Q, (p : ℝ)⁻¹ ≤ 4 * Real.log E.L := sum_inv_Q_le E hL
    have hratio : Real.exp 1 * (4 * Real.log E.L) / (k : ℝ) ≤ Real.exp (-1) := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h1 : Real.exp 1 * (4 * Real.log E.L) / (k : ℝ) ≤
          2.72 * (4 * Real.log E.L) / (200 * Real.log E.L) := by
        have hnum : Real.exp 1 * (4 * Real.log E.L) ≤ 2.72 * (4 * Real.log E.L) :=
          mul_le_mul_of_nonneg_right he1.le (by linarith)
        exact (div_le_div_of_nonneg_right hnum hk_pos.le).trans
          (div_le_div_of_nonneg_left (by linarith) (by linarith) hk_ge)
      have h2 : 2.72 * (4 * Real.log E.L) / (200 * Real.log E.L) = 10.88 / 200 := by
        have hne : Real.log E.L ≠ 0 := by linarith
        field_simp [hne]; ring
      have h3 : (10.88 : ℝ) / 200 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
        linarith
      linarith
    calc (∑ p ∈ E.Q, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ)
        ≤ (4 * Real.log E.L) ^ k / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hQsum k)
            (Nat.cast_nonneg _)
      _ ≤ (Real.exp 1 * (4 * Real.log E.L) / (k : ℝ)) ^ k :=
          pow_div_factorial_le_ratio_pow _ (by linarith) k hk_pos
      _ ≤ (Real.exp (-1)) ^ k :=
          pow_le_pow_left₀ (by positivity) hratio k
      _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-100 * Real.log E.L) := Real.exp_le_exp.mpr (by linarith)
      _ = E.L ^ (-100 : ℝ) := by rw [Real.rpow_def_of_pos hLpos]; ring_nf
  have hstep : ∀ j ∈ E.bins,
      (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), ∑ e ∈ E.binPairs j,
        (if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
        then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      ∑ e ∈ E.binPairs j,
        (2 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * E.L ^ (-100 : ℝ) +
         (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k) := by
    intro j hj
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have he_mem := Finset.mem_filter.mp he
    have hd : e.1 ∈ E.D := (Finset.mem_product.mp he_mem.1).1
    have hq : e.2 ∈ E.Q.powerset.image padProd := (Finset.mem_product.mp he_mem.1).2
    have hq_card : (e.2.primeFactors.card : ℝ) ≤ 100 * Real.log E.L := he_mem.2.1
    set Rset := E.Q \ e.2.primeFactors
    have hRsub : Rset ⊆ E.Q ∪ E.P := Finset.sdiff_subset.trans Finset.subset_union_left
    have hdisjD : Disjoint e.1.primeFactors Rset :=
      E.disjoint_Q_P.symm.mono (E.D_mem_primeFactors hd).2.1 Finset.sdiff_subset
    have hdisjQ : Disjoint e.2.primeFactors Rset := Finset.disjoint_sdiff
    have hind : ∀ n ∈ Finset.Icc 1 (N j),
        (if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
        then uW e.2 * env e.1 (n : ℤ) else 0) ≤
        (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0) := by
      intro n _
      by_cases hqn : e.2 ∣ n
      · by_cases hdeg : 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
        · rw [ite_eq_left ⟨hqn, hdeg⟩, ite_eq_left hqn]
          have hsub_deg : E.Q.filter (fun p : ℕ => (p : ℤ) ∣ (n : ℤ)) ⊆
              (Rset.filter (fun p : ℕ => (p : ℤ) ∣ (n : ℤ))) ∪ e.2.primeFactors := by
            intro p hp
            rw [Finset.mem_filter] at hp
            by_cases hpq : p ∈ e.2.primeFactors
            · exact Finset.mem_union_right _ hpq
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp.1, hpq⟩, hp.2⟩)
          have hcard_le : deg E.Q (n : ℤ) ≤ deg Rset (n : ℤ) + e.2.primeFactors.card :=
            (Finset.card_le_card hsub_deg).trans (Finset.card_union_le _ _)
          have hcardR : (deg E.Q (n : ℤ) : ℝ) ≤ (deg Rset (n : ℤ) : ℝ) + (e.2.primeFactors.card : ℝ) := by
            exact_mod_cast hcard_le
          have hk_le_deg : k ≤ deg Rset (n : ℤ) := Nat.floor_le_of_le (by linarith)
          have hch1 : (1 : ℝ) ≤ (Nat.choose (deg Rset (n : ℤ)) k : ℝ) := by
            exact_mod_cast Nat.choose_pos hk_le_deg
          calc uW e.2 * env e.1 (n : ℤ)
              = uW e.2 * env e.1 (n : ℤ) * 1 := (mul_one _).symm
            _ ≤ uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) :=
                mul_le_mul_of_nonneg_left hch1
                  (mul_nonneg (EnvData.uW_nonneg _) (EnvData.env_nonneg _ _))
        · rw [ite_eq_right (by tauto), ite_eq_left hqn]
          exact mul_nonneg (mul_nonneg (EnvData.uW_nonneg _) (EnvData.env_nonneg _ _))
            (Nat.cast_nonneg _)
      · rw [ite_eq_right (by tauto), ite_eq_right hqn]
    have hmain := sum_Icc_uW_env_choose_le E e hd hq Rset hRsub hdisjD hdisjQ k (N j) (E.T j)
      (T_pos E j) (hN j hj)
    have hRinv : (∑ p ∈ Rset, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ) ≤ E.L ^ (-100 : ℝ) := by
      have hsub_sum : ∑ p ∈ Rset, (p : ℝ)⁻¹ ≤ ∑ p ∈ E.Q, (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity
      have hpow : (∑ p ∈ Rset, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ) ≤
          (∑ p ∈ E.Q, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsub_sum k)
          (Nat.cast_nonneg _)
      exact hpow.trans htail
    have hRcard : (Rset.card : ℝ) ^ k ≤ (E.Q.card : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) k
    calc (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
          (if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
          then uW e.2 * env e.1 (n : ℤ) else 0)
        ≤ (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
          (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hind) (inv_nonneg.mpr (T_pos E j).le)
      _ ≤ 2 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ *
            ((∑ p ∈ Rset, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ)) +
          (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * (Rset.card : ℝ) ^ k := hmain
      _ ≤ 2 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * E.L ^ (-100 : ℝ) +
          (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k := by
          have hc1 : 0 ≤ 2 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ :=
            mul_nonneg (mul_nonneg (by positivity)
              (div_nonneg (EnvData.uW_nonneg _) (Nat.cast_nonneg _)))
              (inv_nonneg.mpr (Nat.cast_nonneg _))
          have hc2 : 0 ≤ (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J :=
            mul_nonneg (mul_nonneg (inv_nonneg.mpr (T_pos E j).le) (EnvData.uW_nonneg _))
              (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_left hRinv hc1) (mul_le_mul_of_nonneg_left hRcard hc2)
  have hsum_all :
      (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
        ∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ 400 * Real.log E.L < (deg E.Q (n : ℤ) : ℝ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      2 * (2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ) *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹) +
      Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2) := by
    calc _ ≤ ∑ j ∈ E.bins, ∑ e ∈ E.binPairs j,
            (2 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * E.L ^ (-100 : ℝ) +
             (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k) :=
          Finset.sum_le_sum hstep
      _ = (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j,
            2 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * E.L ^ (-100 : ℝ)) +
          (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j,
            (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ 2 * (2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ) *
            (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹) +
          Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k *
            (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2) := by
          refine add_le_add ?_ ?_
          · rw [Finset.mul_sum]
            refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring
          · rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun e _ => ?_
            have hTinv := T_inv_le_exp E j
            have hfac_nn : 0 ≤ uW e.2 * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k :=
              mul_nonneg (mul_nonneg (EnvData.uW_nonneg _) (by positivity)) (by positivity)
            calc (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k
                = (E.T j)⁻¹ * (uW e.2 * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k) := by ring
              _ ≤ Real.exp (-(E.L ^ (1000 : ℝ))) * (uW e.2 * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k) :=
                  mul_le_mul_of_nonneg_right hTinv hfac_nn
              _ = Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k * uW e.2 := by ring
  have hmain_final :
      2 * (2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ) *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹) ≤
      4 * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (sum_bins_uW_inv_le E)
      (show 0 ≤ 2 * (2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ) by positivity)
    have h2 : 0 ≤ E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ)) := by
      have := E.S_pos; have := E.V_pos; positivity
    linarith
  have herr_final :
      Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2) ≤
      4 * E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
    have hQk : (E.Q.card : ℝ) ^ k ≤ Real.exp (300 * E.L ^ 2) := by
      calc (E.Q.card : ℝ) ^ k ≤ (Real.exp E.L) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Q_card_le_exp E) k
        _ = Real.exp ((k : ℝ) * E.L) := (Real.exp_nat_mul E.L k).symm
        _ ≤ Real.exp (300 * E.L ^ 2) := Real.exp_le_exp.mpr (by nlinarith [hk_le, hLpos])
    have huW_nn : 0 ≤ ∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => EnvData.uW_nonneg _
    have hmul1 : Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J ≤
        Real.exp (-(E.L ^ (1000 : ℝ))) * Real.exp E.L :=
      mul_le_mul_of_nonneg_left (two_pow_J_le_exp_L E) (Real.exp_pos _).le
    have hmul2 : Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k ≤
        Real.exp (-(E.L ^ (1000 : ℝ))) * Real.exp E.L * Real.exp (300 * E.L ^ 2) :=
      mul_le_mul hmul1 hQk (by positivity) (by positivity)
    have hmul3 : Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2) ≤
        Real.exp (-(E.L ^ (1000 : ℝ))) * Real.exp E.L * Real.exp (300 * E.L ^ 2) *
          Real.exp (500 * E.L ^ 2) :=
      mul_le_mul hmul2 (sum_bins_uW_le E hL) huW_nn (by positivity)
    have hcomb : Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * (E.Q.card : ℝ) ^ k *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2) ≤
        Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
      calc _ ≤ Real.exp (-(E.L ^ (1000 : ℝ))) * Real.exp E.L * Real.exp (300 * E.L ^ 2) *
              Real.exp (500 * E.L ^ 2) := hmul3
        _ = Real.exp (E.L + 300 * E.L ^ 2 + 500 * E.L ^ 2 - E.L ^ (1000 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (1000 * E.L ^ 2 - E.L ^ (1000 : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith [E.hL1])
        _ ≤ Real.exp (-(E.L ^ (9 / 10 : ℝ))) := exp_crt_err_le E hL
    have hSV := SV_ge_one E
    have hexp_pos := Real.exp_pos (-(E.L ^ (9 / 10 : ℝ)))
    nlinarith
  calc _ ≤ 4 * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ)) +
          4 * E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) :=
        hsum_all.trans (add_le_add hmain_final herr_final)
    _ = 4 * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ) + Real.exp (-(E.L ^ (9 / 10 : ℝ)))) := by
        ring

section DegPHelpers

private lemma indicator_ge_le_exp_choose (M r Np : ℕ) (hMN : M ≤ Np) :
    (1 : ℝ) ≤ Real.exp (-(M : ℝ)) *
      (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (Nat.choose Np k : ℝ)) +
      (Nat.choose Np r : ℝ) := by
  have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  by_cases hr : r ≤ Np
  · have hch1 : (1 : ℝ) ≤ (Nat.choose Np r : ℝ) := by exact_mod_cast Nat.choose_pos hr
    have hnn : 0 ≤ Real.exp (-(M : ℝ)) *
        (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (Nat.choose Np k : ℝ)) :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => by positivity)
    linarith
  · push Not at hr
    have hsum_eq : ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (Nat.choose Np k : ℝ) =
        Real.exp (Np : ℝ) := by
      have hsub : Finset.range (Np + 1) ⊆ Finset.range r :=
        Finset.range_mono (Nat.succ_le_of_lt hr)
      have hzero : ∀ k ∈ Finset.range r, k ∉ Finset.range (Np + 1) →
          (Real.exp 1 - 1) ^ k * (Nat.choose Np k : ℝ) = 0 := by
        intro k _ hk
        rw [Finset.mem_range] at hk
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      rw [← Finset.sum_subset hsub hzero]
      have hbin := add_pow (Real.exp 1 - 1) (1 : ℝ) Np
      simp only [sub_add_cancel, one_pow, mul_one] at hbin
      rw [← Real.exp_nat_mul, mul_one] at hbin
      exact hbin.symm
    rw [hsum_eq, ← Real.exp_add]
    have hMN_R : (M : ℝ) ≤ (Np : ℝ) := by exact_mod_cast hMN
    have hge1 : (1 : ℝ) ≤ Real.exp (-(M : ℝ) + (Np : ℝ)) :=
      Real.one_le_exp (by linarith)
    have hnn : (0 : ℝ) ≤ (Nat.choose Np r : ℝ) := Nat.cast_nonneg _
    linarith

private lemma sum_inv_P_le (E : EnvData) :
    ∑ p ∈ E.P, (p : ℝ)⁻¹ ≤ 2 * E.W * (E.J : ℝ) := by
  unfold EnvData.P
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin E.J)) : Set (Fin E.J)) E.bands :=
    fun i _ j _ hij => E.hdisj i j hij
  rw [Finset.sum_biUnion hdisj]
  calc ∑ i : Fin E.J, ∑ p ∈ E.bands i, (p : ℝ)⁻¹
      ≤ ∑ _i : Fin E.J, (2 * E.W) := Finset.sum_le_sum fun i _ => (E.hmass i).2
    _ = 2 * E.W * (E.J : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma degP_tails_le (E : EnvData) :
    let μ := 2 * E.W * (E.J : ℝ)
    let M := ⌈5.9 * E.W * (E.J : ℝ)⌉₊
    let r := ⌈20 * E.W * (E.J : ℝ)⌉₊
    Real.exp (-(M : ℝ)) *
      (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (μ ^ k / (k.factorial : ℝ))) ≤ Real.exp (-μ) ∧
    μ ^ r / (r.factorial : ℝ) ≤ Real.exp (-μ) := by
  intro μ M r
  have hWpos : 0 < E.W := by linarith [E.hW]
  have hJpos : (0 : ℝ) < (E.J : ℝ) := by exact_mod_cast E.hJ1
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hM_ge : 5.9 * E.W * (E.J : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hr_ge : 20 * E.W * (E.J : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith [hr_ge, hμ_pos]
  have he1_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he1_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  constructor
  · have hsum : ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (μ ^ k / (k.factorial : ℝ)) ≤
        Real.exp ((Real.exp 1 - 1) * μ) := by
      have hrew : ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (μ ^ k / (k.factorial : ℝ)) =
          ∑ k ∈ Finset.range r, ((Real.exp 1 - 1) * μ) ^ k / (k.factorial : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_div_assoc, ← mul_pow]
      rw [hrew]
      exact Real.sum_le_exp_of_nonneg (mul_nonneg he1_nn hμ_pos.le) r
    calc Real.exp (-(M : ℝ)) *
          (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (μ ^ k / (k.factorial : ℝ)))
        ≤ Real.exp (-(M : ℝ)) * Real.exp ((Real.exp 1 - 1) * μ) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = Real.exp (-(M : ℝ) + (Real.exp 1 - 1) * μ) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-μ) := by
          refine Real.exp_le_exp.mpr ?_
          have hM' : 2.95 * μ ≤ (M : ℝ) := by dsimp only [μ]; linarith [hM_ge]
          nlinarith [hM', he1_lt, hμ_pos]
  · have hratio : Real.exp 1 * μ / (r : ℝ) ≤ Real.exp (-1) := by
      have hr10 : 10 * μ ≤ (r : ℝ) := by dsimp only [μ]; linarith [hr_ge]
      have hnum : Real.exp 1 * μ ≤ 2.72 * μ := mul_le_mul_of_nonneg_right he1_lt.le hμ_pos.le
      have h1 : Real.exp 1 * μ / (r : ℝ) ≤ 2.72 * μ / (10 * μ) :=
        (div_le_div_of_nonneg_right hnum hr_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hr10)
      have h2 : 2.72 * μ / (10 * μ) = 2.72 / 10 := by field_simp [hμ_pos.ne']
      have h3 : (2.72 : ℝ) / 10 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
        linarith
      linarith
    calc μ ^ r / (r.factorial : ℝ)
        ≤ (Real.exp 1 * μ / (r : ℝ)) ^ r := pow_div_factorial_le_ratio_pow μ hμ_pos.le r hr_pos
      _ ≤ (Real.exp (-1)) ^ r := pow_le_pow_left₀ (by positivity) hratio r
      _ = Real.exp (-(r : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-μ) := Real.exp_le_exp.mpr (by dsimp only [μ]; linarith [hr_ge, hμ_pos])

private lemma degP_errFac_le (E : EnvData) (hL : Real.exp 20 ≤ E.L) :
    let M := ⌈5.9 * E.W * (E.J : ℝ)⌉₊
    let r := ⌈20 * E.W * (E.J : ℝ)⌉₊
    Real.exp (-(M : ℝ)) *
      (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k) +
      (E.P.card : ℝ) ^ r ≤ Real.exp (4 * E.L ^ 2) := by
  intro M r
  have hLpos : 0 < E.L := lt_of_lt_of_le (Real.exp_pos 20) hL
  have hlogL20 : 20 ≤ Real.log E.L := by
    have h := Real.log_le_log (Real.exp_pos 20) hL
    rwa [Real.log_exp] at h
  have hlogL_le : Real.log E.L ≤ E.L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  have hWpos : 0 < E.W := by linarith [E.hW]
  have hJnn : (0 : ℝ) ≤ (E.J : ℝ) := Nat.cast_nonneg _
  have hWJ_le : E.W * (E.J : ℝ) ≤ Real.log E.L / 1200 := by
    have h := mul_le_mul_of_nonneg_left E.hJU hWpos.le
    have hEq : E.W * (Real.log E.L / (1200 * E.W)) = Real.log E.L / 1200 := by
      field_simp [hWpos.ne']
    linarith
  have hr_le : (r : ℝ) ≤ E.L := by
    have h1 : (r : ℝ) < 20 * E.W * (E.J : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have he1_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hP_pow : ∀ k ≤ r, (E.P.card : ℝ) ^ k ≤ Real.exp (E.L ^ 2) := by
    intro k hk
    calc (E.P.card : ℝ) ^ k ≤ (Real.exp E.L) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (P_card_le_exp E) k
      _ ≤ (Real.exp E.L) ^ r := pow_le_pow_right₀ (Real.one_le_exp hLpos.le) hk
      _ = Real.exp ((r : ℝ) * E.L) := (Real.exp_nat_mul E.L r).symm
      _ ≤ Real.exp (E.L ^ 2) := Real.exp_le_exp.mpr (by nlinarith [hr_le, hLpos])
  have he_pow : ∀ k ≤ r, (Real.exp 1 - 1) ^ k ≤ Real.exp E.L := by
    intro k hk
    have hsub_le : Real.exp 1 - 1 ≤ Real.exp 1 := by linarith
    calc (Real.exp 1 - 1) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ he1_nn hsub_le k
      _ ≤ (Real.exp 1) ^ r := pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hk
      _ = Real.exp (r : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp E.L := Real.exp_le_exp.mpr hr_le
  have hsum_le : ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k ≤
      (r : ℝ) * (Real.exp E.L * Real.exp (E.L ^ 2)) := by
    calc ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k
        ≤ ∑ _k ∈ Finset.range r, (Real.exp E.L * Real.exp (E.L ^ 2)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkr : k ≤ r := le_of_lt (Finset.mem_range.mp hk)
          exact mul_le_mul (he_pow k hkr) (hP_pow k hkr) (by positivity) (Real.exp_pos _).le
      _ = (r : ℝ) * (Real.exp E.L * Real.exp (E.L ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hexpM : Real.exp (-(M : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hr_exp : (r : ℝ) + 1 ≤ Real.exp E.L :=
    (by linarith [hr_le] : (r : ℝ) + 1 ≤ E.L + 1).trans (Real.add_one_le_exp E.L)
  have h1 : Real.exp (-(M : ℝ)) *
      (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k) ≤
      (r : ℝ) * (Real.exp E.L * Real.exp (E.L ^ 2)) := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    calc Real.exp (-(M : ℝ)) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hexpM hnn
      _ = _ := one_mul _
      _ ≤ _ := hsum_le
  have h2 : (E.P.card : ℝ) ^ r ≤ 1 * (Real.exp E.L * Real.exp (E.L ^ 2)) := by
    rw [one_mul]
    calc (E.P.card : ℝ) ^ r ≤ Real.exp (E.L ^ 2) := hP_pow r le_rfl
      _ = 1 * Real.exp (E.L ^ 2) := (one_mul _).symm
      _ ≤ Real.exp E.L * Real.exp (E.L ^ 2) :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp hLpos.le) (Real.exp_pos _).le
  calc Real.exp (-(M : ℝ)) *
        (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k) + (E.P.card : ℝ) ^ r
      ≤ ((r : ℝ) + 1) * (Real.exp E.L * Real.exp (E.L ^ 2)) := by linarith
    _ ≤ Real.exp E.L * (Real.exp E.L * Real.exp (E.L ^ 2)) :=
        mul_le_mul_of_nonneg_right hr_exp (by positivity)
    _ = Real.exp (E.L + E.L + E.L ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (4 * E.L ^ 2) := Real.exp_le_exp.mpr (by nlinarith [E.hL1])

private lemma degP_single_edge_le (E : EnvData) (j : ℕ) (Nj : ℕ) (hNj : (Nj : ℝ) ≤ 2 * E.T j)
    (e : ℕ × ℕ) (he : e ∈ E.binPairs j) :
    let μ := 2 * E.W * (E.J : ℝ)
    let M := ⌈5.9 * E.W * (E.J : ℝ)⌉₊
    let r := ⌈20 * E.W * (E.J : ℝ)⌉₊
    (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
      (if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
      then uW e.2 * env e.1 (n : ℤ) else 0) ≤
    4 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * Real.exp (-μ) +
    (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J *
      (Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k) +
       (E.P.card : ℝ) ^ r) := by
  intro μ M r
  obtain ⟨hmain_part1, hmain_part2⟩ := degP_tails_le E
  have he1_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_mem := Finset.mem_filter.mp he
  have hd : e.1 ∈ E.D := (Finset.mem_product.mp he_mem.1).1
  have hq : e.2 ∈ E.Q.powerset.image padProd := (Finset.mem_product.mp he_mem.1).2
  have hd_card : e.1.primeFactors.card = E.J := (E.D_mem_primeFactors hd).1
  set Rset := E.P \ e.1.primeFactors
  have hRsub : Rset ⊆ E.Q ∪ E.P := Finset.sdiff_subset.trans Finset.subset_union_right
  have hdisjD : Disjoint e.1.primeFactors Rset := Finset.disjoint_sdiff
  have hdisjQ : Disjoint e.2.primeFactors Rset := by
    obtain ⟨qS, hqS, hEq⟩ := Finset.mem_image.mp hq
    have hpf : e.2.primeFactors = qS := by
      rw [← hEq]; exact E.padProd_primeFactors (Finset.mem_powerset.mp hqS)
    exact E.disjoint_Q_P.mono (hpf ▸ Finset.mem_powerset.mp hqS) Finset.sdiff_subset
  have hRsum : ∑ p ∈ Rset, (p : ℝ)⁻¹ ≤ μ :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity).trans
      (sum_inv_P_le E)
  have hRcard_le : (Rset.card : ℝ) ≤ (E.P.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hind : ∀ n ∈ Finset.Icc 1 Nj,
      (if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
      then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k *
        (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0)) +
      (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) r : ℝ) else 0) := by
    intro n _
    by_cases hqn : e.2 ∣ n
    · have hrew : Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k *
          (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0)) +
          (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) r : ℝ) else 0) =
          uW e.2 * env e.1 (n : ℤ) *
          (Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (Nat.choose (deg Rset (n : ℤ)) k : ℝ)) +
           (Nat.choose (deg Rset (n : ℤ)) r : ℝ)) := by
        simp only [ite_eq_left hqn]
        have hsum_fac : ∑ k ∈ Finset.range r,
            (Real.exp 1 - 1) ^ k * (uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ)) =
            uW e.2 * env e.1 (n : ℤ) *
              ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_fac]; ring
      rw [hrew]
      by_cases hdeg : 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
      · rw [ite_eq_left ⟨hqn, hdeg⟩]
        have hsub_deg : E.P.filter (fun p : ℕ => (p : ℤ) ∣ (n : ℤ)) ⊆
            (Rset.filter (fun p : ℕ => (p : ℤ) ∣ (n : ℤ))) ∪ e.1.primeFactors := by
          intro p hp
          rw [Finset.mem_filter] at hp
          by_cases hpd : p ∈ e.1.primeFactors
          · exact Finset.mem_union_right _ hpd
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp.1, hpd⟩, hp.2⟩)
        have hcard_le : deg E.P (n : ℤ) ≤ deg Rset (n : ℤ) + E.J := by
          rw [← hd_card]
          exact (Finset.card_le_card hsub_deg).trans (Finset.card_union_le _ _)
        have hcardR : (deg E.P (n : ℤ) : ℝ) ≤ (deg Rset (n : ℤ) : ℝ) + (E.J : ℝ) := by
          exact_mod_cast hcard_le
        have hM_le_deg : M ≤ deg Rset (n : ℤ) := by
          refine Nat.ceil_le.mpr ?_
          have hW10 : (10 : ℝ) ≤ E.W := E.hW
          have hJ0 : (0 : ℝ) ≤ (E.J : ℝ) := Nat.cast_nonneg _
          nlinarith
        have h1 := indicator_ge_le_exp_choose M r (deg Rset (n : ℤ)) hM_le_deg
        calc uW e.2 * env e.1 (n : ℤ)
            = uW e.2 * env e.1 (n : ℤ) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h1
              (mul_nonneg (EnvData.uW_nonneg _) (EnvData.env_nonneg _ _))
      · rw [ite_eq_right (by tauto)]
        refine mul_nonneg (mul_nonneg (EnvData.uW_nonneg _) (EnvData.env_nonneg _ _)) ?_
        have hnn1 : 0 ≤ Real.exp (-(M : ℝ)) *
            ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) :=
          mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => by positivity)
        exact add_nonneg hnn1 (Nat.cast_nonneg _)
    · rw [ite_eq_right (by tauto), ite_eq_right hqn, add_zero]
      simp only [ite_eq_right hqn, mul_zero, Finset.sum_const_zero, mul_zero, le_rfl]
  have hsplit_sum :
      (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
        (Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k *
          (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0)) +
        (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) r : ℝ) else 0)) =
      Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k *
        ((E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
          (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0))) +
      ((E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
        (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) r : ℝ) else 0)) := by
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (E.T j)⁻¹ (Real.exp (-(M : ℝ))), mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (E.T j)⁻¹ ((Real.exp 1 - 1) ^ k), mul_assoc]
  set C1 := 2 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹
  set C2 := (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J
  have hC1_nn : 0 ≤ C1 :=
    mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (EnvData.uW_nonneg _) (Nat.cast_nonneg _)))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hC2_nn : 0 ≤ C2 :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (T_pos E j).le) (EnvData.uW_nonneg _)) (by positivity)
  have hbound_k : ∀ k : ℕ,
      (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
        (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0) ≤
      C1 * (μ ^ k / (k.factorial : ℝ)) + C2 * (E.P.card : ℝ) ^ k := by
    intro k
    have hk_le := sum_Icc_uW_env_choose_le E e hd hq Rset hRsub hdisjD hdisjQ k Nj (E.T j)
      (T_pos E j) hNj
    have h1 : (∑ p ∈ Rset, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ) ≤ μ ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hRsum k)
        (Nat.cast_nonneg _)
    have h2 : (Rset.card : ℝ) ^ k ≤ (E.P.card : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hRcard_le k
    exact hk_le.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hC1_nn)
      (mul_le_mul_of_nonneg_left h2 hC2_nn))
  have hsum_range : Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k *
        ((E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
          (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0))) ≤
      C1 * (Real.exp (-(M : ℝ)) * ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (μ ^ k / (k.factorial : ℝ))) +
      C2 * (Real.exp (-(M : ℝ)) * ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k) := by
    have h1 : Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k *
          ((E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
            (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0))) ≤
        Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k *
            (C1 * (μ ^ k / (k.factorial : ℝ)) + C2 * (E.P.card : ℝ) ^ k)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hbound_k k) (by positivity))
        (Real.exp_pos _).le
    have h2 : ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k *
          (C1 * (μ ^ k / (k.factorial : ℝ)) + C2 * (E.P.card : ℝ) ^ k) =
        C1 * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (μ ^ k / (k.factorial : ℝ))) +
        C2 * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h2] at h1
    linarith
  calc (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
        (if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
        then uW e.2 * env e.1 (n : ℤ) else 0)
      ≤ (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
        (Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k *
          (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0)) +
        (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) r : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hind) (inv_nonneg.mpr (T_pos E j).le)
    _ = Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k *
          ((E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
            (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) k : ℝ) else 0))) +
        ((E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 Nj,
          (if e.2 ∣ n then uW e.2 * env e.1 (n : ℤ) * (Nat.choose (deg Rset (n : ℤ)) r : ℝ) else 0)) :=
        hsplit_sum
    _ ≤ (C1 * (Real.exp (-(M : ℝ)) * ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (μ ^ k / (k.factorial : ℝ))) +
         C2 * (Real.exp (-(M : ℝ)) * ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k)) +
        (C1 * (μ ^ r / (r.factorial : ℝ)) + C2 * (E.P.card : ℝ) ^ r) := by
        exact add_le_add hsum_range (hbound_k r)
    _ ≤ (C1 * Real.exp (-μ) +
         C2 * (Real.exp (-(M : ℝ)) * ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k)) +
        (C1 * Real.exp (-μ) + C2 * (E.P.card : ℝ) ^ r) := by
        have hp1 : C1 * (Real.exp (-(M : ℝ)) *
            ∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (μ ^ k / (k.factorial : ℝ))) ≤
            C1 * Real.exp (-μ) := mul_le_mul_of_nonneg_left hmain_part1 hC1_nn
        have hp2 : C1 * (μ ^ r / (r.factorial : ℝ)) ≤ C1 * Real.exp (-μ) :=
          mul_le_mul_of_nonneg_left hmain_part2 hC1_nn
        linarith
    _ = 4 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * Real.exp (-μ) +
        (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J *
          (Real.exp (-(M : ℝ)) * (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k) +
           (E.P.card : ℝ) ^ r) := by
        dsimp only [C1, C2]; ring

end DegPHelpers

theorem degP_bound :
    ∀ A : ℝ, 1000 ≤ A → ∀ W : ℝ, 10 ≤ W →
      Filter.Eventually (fun L : ℝ =>
        ∀ (E : EnvData), E.A = A → E.W = W → E.L = L →
        ∀ N : ℕ → ℕ, (∀ j ∈ E.bins, (N j : ℝ) ≤ 2 * E.T j) →
          (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
            ∑ e ∈ E.binPairs j,
              if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
              then uW e.2 * env e.1 (n : ℤ) else 0) ≤
            8 * E.S * E.V * ((2 : ℝ) ^ E.J * Real.exp (-2 * E.W * (E.J : ℝ)) +
              Real.exp (-(E.L ^ (9 / 10 : ℝ)))))
      Filter.atTop := by
  intro A _hA W _hW
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 20)] with L hL E hEA hEW hEL N hN
  rw [← hEL] at hL
  set μ := 2 * E.W * (E.J : ℝ)
  set M := ⌈5.9 * E.W * (E.J : ℝ)⌉₊
  set r := ⌈20 * E.W * (E.J : ℝ)⌉₊
  set ErrFac := Real.exp (-(M : ℝ)) *
      (∑ k ∈ Finset.range r, (Real.exp 1 - 1) ^ k * (E.P.card : ℝ) ^ k) + (E.P.card : ℝ) ^ r
  have he1_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hErrFac_nn : 0 ≤ ErrFac := by
    dsimp only [ErrFac]
    exact add_nonneg
      (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => by positivity))
      (by positivity)
  have hErrFac_le : ErrFac ≤ Real.exp (4 * E.L ^ 2) := degP_errFac_le E hL
  have hstep : ∀ j ∈ E.bins,
      (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), ∑ e ∈ E.binPairs j,
        (if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
        then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      ∑ e ∈ E.binPairs j,
        (4 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * Real.exp (-μ) +
         (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * ErrFac) := by
    intro j hj
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun e he => degP_single_edge_le E j (N j) (hN j hj) e he
  have hsum_all :
      (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
        ∑ e ∈ E.binPairs j,
          if e.2 ∣ n ∧ 6 * E.W * (E.J : ℝ) < (deg E.P (n : ℤ) : ℝ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      4 * (2 : ℝ) ^ E.J * Real.exp (-μ) *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹) +
      Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * ErrFac *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2) := by
    calc _ ≤ ∑ j ∈ E.bins, ∑ e ∈ E.binPairs j,
            (4 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * Real.exp (-μ) +
             (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * ErrFac) :=
          Finset.sum_le_sum hstep
      _ = (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j,
            4 * (2 : ℝ) ^ E.J * (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹ * Real.exp (-μ)) +
          (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j,
            (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * ErrFac) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · rw [Finset.mul_sum]
            refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring
          · rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun e _ => ?_
            have hTinv := T_inv_le_exp E j
            have hfac_nn : 0 ≤ uW e.2 * (2 : ℝ) ^ E.J * ErrFac :=
              mul_nonneg (mul_nonneg (EnvData.uW_nonneg _) (by positivity)) hErrFac_nn
            calc (E.T j)⁻¹ * uW e.2 * (2 : ℝ) ^ E.J * ErrFac
                = (E.T j)⁻¹ * (uW e.2 * (2 : ℝ) ^ E.J * ErrFac) := by ring
              _ ≤ Real.exp (-(E.L ^ (1000 : ℝ))) * (uW e.2 * (2 : ℝ) ^ E.J * ErrFac) :=
                  mul_le_mul_of_nonneg_right hTinv hfac_nn
              _ = Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * ErrFac * uW e.2 := by ring
  have hmain_final :
      4 * (2 : ℝ) ^ E.J * Real.exp (-μ) *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, (uW e.2 / (e.2 : ℝ)) * (e.1 : ℝ)⁻¹) ≤
      8 * E.S * E.V * ((2 : ℝ) ^ E.J * Real.exp (-2 * E.W * (E.J : ℝ))) := by
    have hneg : -μ = -2 * E.W * (E.J : ℝ) := by dsimp only [μ]; ring
    rw [hneg]
    have h1 := mul_le_mul_of_nonneg_left (sum_bins_uW_inv_le E)
      (show 0 ≤ 4 * (2 : ℝ) ^ E.J * Real.exp (-2 * E.W * (E.J : ℝ)) by positivity)
    have h2 : 0 ≤ E.S * E.V * ((2 : ℝ) ^ E.J * Real.exp (-2 * E.W * (E.J : ℝ))) := by
      have := E.S_pos; have := E.V_pos; positivity
    linarith
  have herr_final :
      Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * ErrFac *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2) ≤
      8 * E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
    have huW_nn : 0 ≤ ∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => EnvData.uW_nonneg _
    have hmul1 : Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J ≤
        Real.exp (-(E.L ^ (1000 : ℝ))) * Real.exp E.L :=
      mul_le_mul_of_nonneg_left (two_pow_J_le_exp_L E) (Real.exp_pos _).le
    have hmul2 : Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * ErrFac ≤
        Real.exp (-(E.L ^ (1000 : ℝ))) * Real.exp E.L * Real.exp (4 * E.L ^ 2) :=
      mul_le_mul hmul1 hErrFac_le hErrFac_nn (by positivity)
    have hmul3 : Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * ErrFac *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2) ≤
        Real.exp (-(E.L ^ (1000 : ℝ))) * Real.exp E.L * Real.exp (4 * E.L ^ 2) *
          Real.exp (500 * E.L ^ 2) :=
      mul_le_mul hmul2 (sum_bins_uW_le E hL) huW_nn (by positivity)
    have hcomb : Real.exp (-(E.L ^ (1000 : ℝ))) * (2 : ℝ) ^ E.J * ErrFac *
        (∑ j ∈ E.bins, ∑ e ∈ E.binPairs j, uW e.2) ≤
        Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
      calc _ ≤ Real.exp (-(E.L ^ (1000 : ℝ))) * Real.exp E.L * Real.exp (4 * E.L ^ 2) *
              Real.exp (500 * E.L ^ 2) := hmul3
        _ = Real.exp (E.L + 4 * E.L ^ 2 + 500 * E.L ^ 2 - E.L ^ (1000 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (1000 * E.L ^ 2 - E.L ^ (1000 : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith [E.hL1])
        _ ≤ Real.exp (-(E.L ^ (9 / 10 : ℝ))) := exp_crt_err_le E hL
    have hSV := SV_ge_one E
    have hexp_pos := Real.exp_pos (-(E.L ^ (9 / 10 : ℝ)))
    nlinarith
  calc _ ≤ 8 * E.S * E.V * ((2 : ℝ) ^ E.J * Real.exp (-2 * E.W * (E.J : ℝ))) +
          8 * E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) :=
        hsum_all.trans (add_le_add hmain_final herr_final)
    _ = 8 * E.S * E.V * ((2 : ℝ) ^ E.J * Real.exp (-2 * E.W * (E.J : ℝ)) +
          Real.exp (-(E.L ^ (9 / 10 : ℝ)))) := by ring

end EpsOai007DeletedEnvelope
