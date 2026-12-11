import Mathlib
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope.Defs


/-!
Vendored from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0 License)
Upstream path: `lean/Conjectures/Erdos/EpsOai007DeletedEnvelope/PrimeCosine.lean`
Upstream commit: `22b6047970b32bf741b4381b3250bb02f847ca40`
-/

/-!
# Prime reciprocal sum and Fejer anti-concentration bound for `Q`

Uses Mathlib's prime number theorem in arithmetic progressions mod 5
(`Chebyshev.tendsto_sum_log_prime_modEq_div_atTop`) to prove:
1. `sum_inv_Q_le`: `∑ p ∈ Q, p⁻¹ ≤ 2 * log L` for large `L`.
2. `anti_conc_Q`: anti-concentration bound for `|log (padProd q₁) - log (padProd q₂)| < 1`
   via the compactly supported Fejer kernel and constant-step prime cosine lower bounds.
-/

namespace EpsOai007DeletedEnvelope

open Finset Classical

/-! ## Chebyshev theta for primes not congruent to 1 mod 5 -/

private noncomputable def thetaQ (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p % 5 ≠ 1), Real.log (p : ℝ)

private lemma thetaQ_split (y : ℝ) (hy : 5 ≤ y) :
    thetaQ y = Real.log (5 : ℝ) +
      (∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ 2 [MOD 5]), Real.log (p : ℝ)) +
      (∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ 3 [MOD 5]), Real.log (p : ℝ)) +
      (∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ 4 [MOD 5]), Real.log (p : ℝ)) := by
  unfold thetaQ
  set I := Finset.Ioc 0 ⌊y⌋₊
  set S0 : Finset ℕ := {5}
  set S2 := I.filter (fun p => Nat.Prime p ∧ p ≡ 2 [MOD 5])
  set S3 := I.filter (fun p => Nat.Prime p ∧ p ≡ 3 [MOD 5])
  set S4 := I.filter (fun p => Nat.Prime p ∧ p ≡ 4 [MOD 5])
  have h5I : 5 ∈ I := by
    rw [Finset.mem_Ioc]
    exact ⟨by norm_num, Nat.le_floor hy⟩
  have hEq : I.filter (fun p => Nat.Prime p ∧ p % 5 ≠ 1) = ((S0 ∪ S2) ∪ S3) ∪ S4 := by
    ext p
    dsimp only [S0, S2, S3, S4]
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Nat.ModEq]
    constructor
    · rintro ⟨hpI, hpr, hmod⟩
      have hlt : p % 5 < 5 := Nat.mod_lt p (by norm_num)
      have hcases : p % 5 = 0 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
      rcases hcases with h0 | h2 | h3 | h4
      · have h5dvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have hp5 : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hpr).mp h5dvd).symm
        left; left; left; exact hp5
      · left; left; right; exact ⟨hpI, hpr, h2⟩
      · left; right; exact ⟨hpI, hpr, h3⟩
      · right; exact ⟨hpI, hpr, h4⟩
    · rintro (((rfl | ⟨hpI, hpr, h2⟩) | ⟨hpI, hpr, h3⟩) | ⟨hpI, hpr, h4⟩)
      · exact ⟨h5I, by norm_num, by norm_num⟩
      · exact ⟨hpI, hpr, by omega⟩
      · exact ⟨hpI, hpr, by omega⟩
      · exact ⟨hpI, hpr, by omega⟩
  have hd02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro p hp0 hp2
    rw [Finset.mem_singleton] at hp0; subst hp0
    have h := (Finset.mem_filter.mp hp2).2.2
    change 5 % 5 = 2 % 5 at h; norm_num at h
  have hd02_3 : Disjoint (S0 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p hp hp3
    have h3 : p % 5 = 3 := (Finset.mem_filter.mp hp3).2.2
    rcases Finset.mem_union.mp hp with hp0 | hp2
    · rw [Finset.mem_singleton] at hp0; subst hp0; norm_num at h3
    · have h2 : p % 5 = 2 := (Finset.mem_filter.mp hp2).2.2; omega
  have hd023_4 : Disjoint ((S0 ∪ S2) ∪ S3) S4 := by
    rw [Finset.disjoint_left]
    intro p hp hp4
    have h4 : p % 5 = 4 := (Finset.mem_filter.mp hp4).2.2
    rcases Finset.mem_union.mp hp with hp02 | hp3
    · rcases Finset.mem_union.mp hp02 with hp0 | hp2
      · rw [Finset.mem_singleton] at hp0; subst hp0; norm_num at h4
      · have h2 : p % 5 = 2 := (Finset.mem_filter.mp hp2).2.2; omega
    · have h3 : p % 5 = 3 := (Finset.mem_filter.mp hp3).2.2; omega
  rw [hEq, Finset.sum_union hd023_4, Finset.sum_union hd02_3, Finset.sum_union hd02,
    Finset.sum_singleton]
  simp only [Nat.cast_ofNat]

private lemma tendsto_thetaQ_div :
    Filter.Tendsto (fun y : ℝ => thetaQ y / y) Filter.atTop (nhds (3 / 4 : ℝ)) := by
  have h0 : Filter.Tendsto (fun y : ℝ => Real.log (5 : ℝ) / y) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 5) (a := 2) (by decide)
  have h3 := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 5) (a := 3) (by decide)
  have h4 := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 5) (a := 4) (by decide)
  have hphi : ((Nat.totient 5 : ℕ) : ℝ)⁻¹ = (1 / 4 : ℝ) := by
    have : Nat.totient 5 = 4 := by decide
    rw [this]; norm_num
  rw [hphi] at h2 h3 h4
  have hsum := ((h0.add h2).add h3).add h4
  have hlim : (0 : ℝ) + 1 / 4 + 1 / 4 + 1 / 4 = 3 / 4 := by norm_num
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (5 : ℝ)] with y hy
  rw [thetaQ_split y hy]
  ring

private lemma thetaQ_bounds :
    ∃ Y₀ : ℝ, 1000 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      (3 / 4 - 1 / 10000 : ℝ) * y ≤ thetaQ y ∧ thetaQ y ≤ (3 / 4 + 1 / 10000 : ℝ) * y := by
  have ht := Metric.tendsto_atTop.mp tendsto_thetaQ_div (1 / 10000) (by norm_num)
  obtain ⟨Y₁, hY₁⟩ := ht
  refine ⟨max Y₁ 1000, le_max_right _ _, fun y hy => ?_⟩
  have hy1 : Y₁ ≤ y := (le_max_left _ _).trans hy
  have hypos : 0 < y := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hy)
  have hdist := hY₁ y hy1
  rw [Real.dist_eq, abs_lt] at hdist
  constructor
  · have h1 : (3 / 4 - 1 / 10000 : ℝ) ≤ thetaQ y / y := by linarith [hdist.1]
    exact (le_div_iff₀ hypos).mp h1
  · have h2 : thetaQ y / y ≤ (3 / 4 + 1 / 10000 : ℝ) := by linarith [hdist.2]
    exact (div_le_iff₀ hypos).mp h2

private lemma thetaQ_sub (a b : ℝ) (hab : a ≤ b) :
    thetaQ b - thetaQ a =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ p % 5 ≠ 1), Real.log (p : ℝ) := by
  unfold thetaQ
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  set Pa := (Finset.Ioc 0 ⌊a⌋₊).filter (fun p => Nat.Prime p ∧ p % 5 ≠ 1)
  set Pb := (Finset.Ioc 0 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ p % 5 ≠ 1)
  have hsub : Pa ⊆ Pb := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hfl⟩, hp.2⟩
  have hsdiff : Pb \ Pa = (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ p % 5 ≠ 1) := by
    ext p
    simp only [Pa, Pb, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hpb⟩, hpr, hm⟩, hnot⟩
      refine ⟨⟨?_, hpb⟩, hpr, hm⟩
      by_contra hle
      exact hnot ⟨⟨hpr.pos, by omega⟩, hpr, hm⟩
    · rintro ⟨⟨hpa, hpb⟩, hpr, hm⟩
      exact ⟨⟨⟨hpr.pos, hpb⟩, hpr, hm⟩, fun h => by omega⟩
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]

/-! ## Reciprocal prime sum upper bound `sum_inv_Q_le` -/

private lemma log_le_div_two_hundred {L : ℝ} (hL : 160000 ≤ L) :
    Real.log L ≤ L / 200 := by
  have hLpos : 0 < L := by linarith
  have hsq : 400 ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 400)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog : Real.log L = 2 * Real.log (Real.sqrt L) := by
    rw [Real.log_sqrt hLpos.le]; ring
  have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L :=
    (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hLpos)).trans (by linarith)
  have h2 : 400 * Real.sqrt L ≤ L := by
    calc 400 * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
          mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg L)
      _ = L := Real.mul_self_sqrt hLpos.le
  linarith

theorem sum_inv_Q_le :
    Filter.Eventually (fun L : ℝ =>
      ∀ (Q : Finset ℕ),
        Q = (Nat.primesLE ⌊Real.exp L⌋₊).filter (fun p : ℕ => L ^ (100 : ℝ) < (p : ℝ) ∧ p % 5 ≠ 1) →
        ∑ p ∈ Q, (p : ℝ)⁻¹ ≤ 2 * Real.log L) Filter.atTop := by
  obtain ⟨Y₀, hY₀_ge, hY₀⟩ := thetaQ_bounds
  filter_upwards [Filter.eventually_ge_atTop (max 160000 (3 * Y₀))] with L hL Q hQ
  have hL4 : 160000 ≤ L := (le_max_left _ _).trans hL
  have hLY : 3 * Y₀ ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hlogL_ge : 3 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have hexp3 : Real.exp (3 : ℝ) ≤ 30 := by
      have h1 : Real.exp (1 : ℝ) < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp (3 : ℝ) = Real.exp ((1 : ℝ) + 1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [Real.exp_add, Real.exp_add]
        _ ≤ 3 * 3 * 3 := by nlinarith [Real.exp_pos (1 : ℝ)]
        _ ≤ 30 := by norm_num
    linarith
  set K₁ := ⌊100 * Real.log L⌋₊
  set K₂ := ⌈L⌉₊
  have hK1_ge : 200 ≤ K₁ := Nat.le_floor (by push_cast; linarith)
  have hK1_le_K2 : K₁ ≤ K₂ := by
    have h1 : (K₁ : ℝ) ≤ 100 * Real.log L := Nat.floor_le (by linarith)
    have h2 : 100 * Real.log L ≤ L := by linarith [log_le_div_two_hundred hL4]
    have h3 : L ≤ (K₂ : ℝ) := Nat.le_ceil L
    exact_mod_cast (h1.trans (h2.trans h3))
  have hexpK1_ge : Y₀ ≤ Real.exp (K₁ : ℝ) := by
    have h1 : 100 * Real.log L - 1 < (K₁ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : Real.log L ≤ (K₁ : ℝ) := by linarith
    have h3 : L ≤ Real.exp (K₁ : ℝ) := by
      calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
        _ ≤ Real.exp (K₁ : ℝ) := Real.exp_le_exp.mpr h2
    linarith
  set block : ℕ → Finset ℕ := fun k =>
    (Finset.Ioc ⌊Real.exp (k : ℝ)⌋₊ ⌊Real.exp ((k + 1 : ℕ) : ℝ)⌋₊).filter
      (fun p => Nat.Prime p ∧ p % 5 ≠ 1)
  have hQsub : Q ⊆ (Finset.Ico K₁ K₂).biUnion block := by
    intro p hp
    rw [hQ, Finset.mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨hple, hpr⟩, hpgt, hmod⟩ := hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hK1_lt_logp : (K₁ : ℝ) < Real.log (p : ℝ) := by
      have h1 : Real.exp (K₁ : ℝ) ≤ L ^ (100 : ℝ) := by
        rw [Real.rpow_def_of_pos hLpos]
        exact Real.exp_le_exp.mpr (by linarith [Nat.floor_le (show 0 ≤ 100 * Real.log L by linarith)])
      rw [← Real.exp_lt_exp, Real.exp_log hp_pos]
      exact h1.trans_lt hpgt
    have hlogp_le_K2 : Real.log (p : ℝ) ≤ (K₂ : ℝ) := by
      have h1 : (p : ℝ) ≤ Real.exp L :=
        (Nat.cast_le.mpr hple).trans (Nat.floor_le (Real.exp_pos _).le)
      have h2 : Real.log (p : ℝ) ≤ L := (Real.log_le_log hp_pos h1).trans (by rw [Real.log_exp])
      exact h2.trans (Nat.le_ceil L)
    set m := ⌈Real.log (p : ℝ)⌉₊
    have hm_gt : K₁ < m := by
      have : (K₁ : ℝ) < (m : ℝ) := hK1_lt_logp.trans_le (Nat.le_ceil _)
      exact_mod_cast this
    have hm_le : m ≤ K₂ := Nat.ceil_le.mpr hlogp_le_K2
    refine Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ioc]
    have hm_sub : ((m - 1 : ℕ) : ℝ) < Real.log (p : ℝ) := by
      by_contra hle
      push Not at hle
      have hceil : m ≤ m - 1 := Nat.ceil_le.mpr hle
      omega
    have hm_succ : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
      have : m - 1 + 1 = m := by omega
      rw [this]
    refine ⟨⟨?_, ?_⟩, hpr, hmod⟩
    · rw [Nat.floor_lt (Real.exp_pos _).le]
      calc Real.exp ((m - 1 : ℕ) : ℝ) < Real.exp (Real.log (p : ℝ)) := Real.exp_lt_exp.mpr hm_sub
        _ = (p : ℝ) := Real.exp_log hp_pos
    · rw [Nat.le_floor_iff (Real.exp_pos _).le, hm_succ]
      calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
        _ ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil _)
  have hblock_le : ∀ k ∈ Finset.Ico K₁ K₂,
      ∑ p ∈ block k, (p : ℝ)⁻¹ ≤ (3 / 2 : ℝ) * (k : ℝ)⁻¹ := by
    intro k hk
    have hk_ge : K₁ ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := by omega
      exact_mod_cast this
    have hexpk_ge : Y₀ ≤ Real.exp (k : ℝ) :=
      hexpK1_ge.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr hk_ge))
    have hexpk1_ge : Y₀ ≤ Real.exp ((k + 1 : ℕ) : ℝ) :=
      hexpk_ge.trans (Real.exp_le_exp.mpr (by push_cast; linarith))
    have hterm : ∀ p ∈ block k,
        (p : ℝ)⁻¹ ≤ Real.log (p : ℝ) / ((k : ℝ) * Real.exp (k : ℝ)) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_gt : Real.exp (k : ℝ) < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hp.1.1
      have hp_pos : (0 : ℝ) < (p : ℝ) := (Real.exp_pos _).trans hp_gt
      have hlog_gt : (k : ℝ) < Real.log (p : ℝ) := by
        rw [← Real.exp_lt_exp, Real.exp_log hp_pos]; exact hp_gt
      rw [inv_eq_one_div, div_le_div_iff₀ hp_pos (mul_pos hk_pos (Real.exp_pos _)), one_mul]
      exact mul_le_mul hlog_gt.le hp_gt.le (Real.exp_pos _).le (by linarith)
    have hsum_le : ∑ p ∈ block k, (p : ℝ)⁻¹ ≤
        (∑ p ∈ block k, Real.log (p : ℝ)) / ((k : ℝ) * Real.exp (k : ℝ)) := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hterm
    have htheta_eq : ∑ p ∈ block k, Real.log (p : ℝ) =
        thetaQ (Real.exp ((k + 1 : ℕ) : ℝ)) - thetaQ (Real.exp (k : ℝ)) :=
      (thetaQ_sub _ _ (Real.exp_le_exp.mpr (by push_cast; linarith))).symm
    have hb1 := (hY₀ _ hexpk1_ge).2
    have hb0 := (hY₀ _ hexpk_ge).1
    have hexp_succ : Real.exp ((k + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Real.exp_add, mul_comm]
    have he1 : Real.exp (1 : ℝ) < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hdiff : thetaQ (Real.exp ((k + 1 : ℕ) : ℝ)) - thetaQ (Real.exp (k : ℝ)) ≤
        (3 / 2 : ℝ) * Real.exp (k : ℝ) := by
      rw [hexp_succ] at hb1 ⊢
      have : (3 / 4 + 1 / 10000 : ℝ) * (Real.exp 1 * Real.exp (k : ℝ)) ≤
          (3 / 4 + 1 / 10000 : ℝ) * (2.72 * Real.exp (k : ℝ)) := by
        nlinarith [Real.exp_pos (k : ℝ)]
      nlinarith [Real.exp_pos (k : ℝ)]
    calc ∑ p ∈ block k, (p : ℝ)⁻¹
        ≤ (thetaQ (Real.exp ((k + 1 : ℕ) : ℝ)) - thetaQ (Real.exp (k : ℝ))) /
            ((k : ℝ) * Real.exp (k : ℝ)) := by rwa [← htheta_eq]
      _ ≤ ((3 / 2 : ℝ) * Real.exp (k : ℝ)) / ((k : ℝ) * Real.exp (k : ℝ)) :=
          div_le_div_of_nonneg_right hdiff (mul_pos hk_pos (Real.exp_pos _)).le
      _ = (3 / 2 : ℝ) * (k : ℝ)⁻¹ := by
          have hexp0 : Real.exp (k : ℝ) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp0, hk_pos.ne']
  have hharm : ∑ k ∈ Finset.Ico K₁ K₂, (k : ℝ)⁻¹ ≤ Real.log L := by
    have hterm : ∀ k ∈ Finset.Ico K₁ K₂,
        (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hdiv_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hkm1_pos hk_pos
      have hlog_le := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hkm1_pos.ne' hk_pos.ne'] at hlog_le
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hlog_le ⊢
      have hsimp : ((k : ℝ) - 1) / (k : ℝ) - 1 = - (k : ℝ)⁻¹ := by field_simp [hk_pos.ne']; ring
      linarith
    have hshift : ∑ k ∈ Finset.Ico K₁ K₂, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
        Real.log ((K₂ - 1 : ℕ) : ℝ) - Real.log ((K₁ - 1 : ℕ) : ℝ) := by
      have hbij : ∑ k ∈ Finset.Ico K₁ K₂, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
          ∑ i ∈ Finset.range (K₂ - K₁),
            (Real.log ((K₁ - 1 + (i + 1) : ℕ) : ℝ) - Real.log ((K₁ - 1 + i : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun k _ => k - K₁) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
        · intro i hi; rw [Finset.mem_range] at hi
          refine ⟨K₁ + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk
          have h1 : K₁ - 1 + (k - K₁ + 1) = k := by omega
          have h2 : K₁ - 1 + (k - K₁) = k - 1 := by omega
          rw [h1, h2]
      rw [hbij, Finset.sum_range_sub (fun i => Real.log ((K₁ - 1 + i : ℕ) : ℝ))]
      have h1 : K₁ - 1 + (K₂ - K₁) = K₂ - 1 := by omega
      have h2 : K₁ - 1 + 0 = K₁ - 1 := by omega
      rw [h1, h2]
    have hK2m1 : ((K₂ - 1 : ℕ) : ℝ) ≤ L := by
      have hK2_pos : 1 ≤ K₂ := by omega
      rw [Nat.cast_sub hK2_pos, Nat.cast_one]
      have hlt := Nat.ceil_lt_add_one hLpos.le
      linarith
    have hK2m1_pos : (0 : ℝ) < ((K₂ - 1 : ℕ) : ℝ) := by
      have : 1 ≤ K₂ - 1 := by omega
      exact_mod_cast (by omega : 0 < K₂ - 1)
    have hlogK1_nn : 0 ≤ Real.log ((K₁ - 1 : ℕ) : ℝ) := by
      apply Real.log_nonneg
      have : 1 ≤ K₁ - 1 := by omega
      exact_mod_cast this
    calc ∑ k ∈ Finset.Ico K₁ K₂, (k : ℝ)⁻¹
        ≤ ∑ k ∈ Finset.Ico K₁ K₂, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = Real.log ((K₂ - 1 : ℕ) : ℝ) - Real.log ((K₁ - 1 : ℕ) : ℝ) := hshift
      _ ≤ Real.log L - 0 := sub_le_sub (Real.log_le_log hK2m1_pos hK2m1) hlogK1_nn
      _ = Real.log L := sub_zero _
  have hblock_disj : Set.PairwiseDisjoint (↑(Finset.Ico K₁ K₂) : Set ℕ) block := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hfl : ⌊Real.exp ((k₁ + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊Real.exp (k₂ : ℝ)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hlt))
      omega
    · have hfl : ⌊Real.exp ((k₂ + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊Real.exp (k₁ : ℝ)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hgt))
      omega
  calc ∑ p ∈ Q, (p : ℝ)⁻¹
      ≤ ∑ p ∈ (Finset.Ico K₁ K₂).biUnion block, (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hQsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.Ico K₁ K₂, ∑ p ∈ block k, (p : ℝ)⁻¹ :=
        Finset.sum_biUnion hblock_disj
    _ ≤ ∑ k ∈ Finset.Ico K₁ K₂, (3 / 2 : ℝ) * (k : ℝ)⁻¹ := Finset.sum_le_sum hblock_le
    _ = (3 / 2 : ℝ) * ∑ k ∈ Finset.Ico K₁ K₂, (k : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (3 / 2 : ℝ) * Real.log L := mul_le_mul_of_nonneg_left hharm (by norm_num)
    _ ≤ 2 * Real.log L := by linarith

/-! ## Compactly supported Fejer kernel on `[-1, 1]` -/

private noncomputable def fejerK (x : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, (1 - |t|) * Real.cos (t * x)

private lemma fejerK_eq_two_mul_zero_one (x : ℝ) :
    fejerK x = 2 * ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (t * x) := by
  unfold fejerK
  have hcont : Continuous (fun t : ℝ => (1 - |t|) * Real.cos (t * x)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hpos : ∫ t in (0 : ℝ)..1, (1 - |t|) * Real.cos (t * x) =
      ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (t * x) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [abs_of_nonneg ht.1]
  have hneg : ∫ t in (-1 : ℝ)..0, (1 - |t|) * Real.cos (t * x) =
      ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (t * x) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t : ℝ => (1 - |t|) * Real.cos (t * x)) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero, abs_neg, neg_mul, Real.cos_neg] at hcomp
    rw [← hcomp, hpos]
  rw [hneg, hpos]; ring

private lemma fejerK_eval (x : ℝ) (hx : x ≠ 0) :
    fejerK x = 2 * (1 - Real.cos x) / x ^ 2 := by
  rw [fejerK_eq_two_mul_zero_one]
  set F : ℝ → ℝ := fun t => (1 - t) * Real.sin (t * x) / x - Real.cos (t * x) / x ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) * Real.cos (t * x)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * Real.sin (s * x))
        ((-1) * Real.sin (t * x) + (1 - t) * (Real.cos (t * x) * x)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
        norm_num
      have hb : HasDerivAt (fun s : ℝ => Real.sin (s * x)) (Real.cos (t * x) * x) t := by
        have hm : HasDerivAt (fun s : ℝ => s * x) x t := by
          simpa using (hasDerivAt_id' t).mul_const x
        exact (Real.hasDerivAt_sin (t * x)).comp t hm
      exact ha.mul hb
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) * Real.sin (s * x) / x)
        (((-1) * Real.sin (t * x) + (1 - t) * (Real.cos (t * x) * x)) / x) t :=
      h1.div_const x
    have h3 : HasDerivAt (fun s : ℝ => Real.cos (s * x) / x ^ 2)
        ((-Real.sin (t * x) * x) / x ^ 2) t := by
      have hm : HasDerivAt (fun s : ℝ => s * x) x t := by
        simpa using (hasDerivAt_id' t).mul_const x
      exact ((Real.hasDerivAt_cos (t * x)).comp t hm).div_const (x ^ 2)
    have hsub := h2.sub h3
    convert hsub using 1
    field_simp [hx]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t) * Real.cos (t * x)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t) * Real.cos (t * x)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, zero_mul, zero_div, zero_sub, one_mul, sub_zero, Real.sin_zero,
    Real.cos_zero]
  field_simp [hx]
  ring

private lemma fejerK_zero : fejerK 0 = 1 := by
  rw [fejerK_eq_two_mul_zero_one]
  simp only [mul_zero, Real.cos_zero, mul_one]
  set F : ℝ → ℝ := fun t => t - t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 - t) t := by
    intro t _
    have h1 := (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)
    convert h1 using 1
    norm_num
  have hint : IntervalIntegrable (fun t : ℝ => 1 - t) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => 1 - t).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [F]

private lemma fejerK_nonneg (x : ℝ) : 0 ≤ fejerK x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [fejerK_zero]; norm_num
  · rw [fejerK_eval x hx]
    have h1 : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
    positivity

private lemma ind_abs_lt_one_le_two_fejerK (x : ℝ) :
    (if |x| < 1 then (1 : ℝ) else 0) ≤ 2 * fejerK x := by
  split_ifs with hx
  · rcases eq_or_ne x 0 with rfl | hx0
    · rw [fejerK_zero]; norm_num
    · rw [fejerK_eval x hx0]
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hx_lo : -(3 * Real.pi / 2) ≤ x := by linarith [(abs_lt.mp hx).1]
      have hx_hi : x ≤ 3 * Real.pi / 2 := by linarith [(abs_lt.mp hx).2]
      have hcos := Real.cos_le_one_div_sqrt_sq_add_one hx_lo hx_hi
      have hx2_le : x ^ 2 ≤ 1 := by
        nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
      have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
      have hsq_pos : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr (by linarith)
      have h1 : 1 / Real.sqrt (x ^ 2 + 1) ≤ 1 - x ^ 2 / 4 := by
        rw [div_le_iff₀ hsq_pos]
        have hpos : 0 ≤ 1 - x ^ 2 / 4 := by linarith
        have hsq_le : 1 ≤ (1 - x ^ 2 / 4) ^ 2 * (x ^ 2 + 1) := by
          have hdecomp : (1 - x ^ 2 / 4) ^ 2 * (x ^ 2 + 1) - 1 =
              x ^ 2 * (1 - x ^ 2) * (7 / 16) + x ^ 2 * (1 / 16) + (x ^ 2) ^ 3 / 16 := by ring
          have hcube : 0 ≤ (x ^ 2) ^ 3 := by positivity
          nlinarith
        have hmul_sq : ((1 - x ^ 2 / 4) * Real.sqrt (x ^ 2 + 1)) ^ 2 =
            (1 - x ^ 2 / 4) ^ 2 * (x ^ 2 + 1) := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith [mul_nonneg hpos hsq_pos.le]
      have h2 : x ^ 2 / 4 ≤ 1 - Real.cos x := by linarith
      have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
      rw [mul_div_assoc', le_div_iff₀ hx2_pos]
      linarith
  · linarith [fejerK_nonneg x]

/-! ## Exact product characteristic function identity -/

private noncomputable def pairWeight (Q q₁ q₂ : Finset ℕ) : ℝ :=
  (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / ((5 : ℝ) ^ (q₁ ∪ q₂).card) *
    (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
    (∏ p ∈ Q \ (q₁ ∪ q₂), (1 - (4 : ℝ) / (5 * (p : ℝ))))

private lemma pairWeight_nonneg {Q q₁ q₂ : Finset ℕ} (hQ : ∀ p ∈ Q, 1 ≤ p) :
    0 ≤ pairWeight Q q₁ q₂ := by
  unfold pairWeight
  refine mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)) ?_
  refine Finset.prod_nonneg fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hQ p (Finset.mem_sdiff.mp hp).1
  have h5p : (5 : ℝ) ≤ 5 * (p : ℝ) := by linarith
  have hdiv : (4 : ℝ) / (5 * (p : ℝ)) ≤ 4 / 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5p
  linarith

private lemma sum_powerset_insert_eq {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a : α} {s : Finset α} (ha : a ∉ s) (f : Finset α → β) :
    ∑ q ∈ (insert a s).powerset, f q =
      (∑ q ∈ s.powerset, f q) + ∑ q ∈ s.powerset, f (insert a q) := by
  rw [Finset.powerset_insert]
  have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
    exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
  rw [Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_image fun u hu v hv huv => ?_
  have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
  have hav : a ∉ v := fun h => ha (Finset.mem_powerset.mp hv h)
  have h1 := congrArg (fun t => t.erase a) huv
  simpa [Finset.erase_insert hau, Finset.erase_insert hav] using h1

private lemma log_padProd_insert {a : ℕ} {q : Finset ℕ} (ha : a ∉ q) (ha_pos : 0 < a)
    (hq_pos : ∀ p ∈ q, 0 < p) :
    Real.log (padProd (insert a q) : ℝ) = Real.log (a : ℝ) + Real.log (padProd q : ℝ) := by
  unfold padProd
  rw [Finset.prod_insert ha, Nat.cast_mul, Real.log_mul]
  · exact_mod_cast ha_pos.ne'
  · have hpos : 0 < ∏ p ∈ q, p := Finset.prod_pos hq_pos
    exact_mod_cast hpos.ne'

private lemma pairWeight_insert_nn {a : ℕ} {s q₁ q₂ : Finset ℕ} (ha : a ∉ s)
    (hq₁ : q₁ ⊆ s) (hq₂ : q₂ ⊆ s) :
    pairWeight (insert a s) q₁ q₂ = (1 - (4 : ℝ) / (5 * (a : ℝ))) * pairWeight s q₁ q₂ := by
  unfold pairWeight
  have hau : a ∉ q₁ ∪ q₂ := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact ha (hq₁ h1)
    · exact ha (hq₂ h2)
  have hsdiff : (insert a s) \ (q₁ ∪ q₂) = insert a (s \ (q₁ ∪ q₂)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hnot⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hnot⟩
    · rintro (rfl | ⟨hx, hnot⟩)
      · exact ⟨Or.inl rfl, hau⟩
      · exact ⟨Or.inr hx, hnot⟩
  have ha_sdiff : a ∉ s \ (q₁ ∪ q₂) := fun h => ha (Finset.mem_sdiff.mp h).1
  rw [hsdiff, Finset.prod_insert ha_sdiff]; ring

private lemma pairWeight_insert_yy {a : ℕ} {s q₁ q₂ : Finset ℕ} (ha : a ∉ s)
    (hq₁ : q₁ ⊆ s) (hq₂ : q₂ ⊆ s) :
    pairWeight (insert a s) (insert a q₁) (insert a q₂) =
      (16 : ℝ) / (5 * (a : ℝ)) * pairWeight s q₁ q₂ := by
  unfold pairWeight
  have ha1 : a ∉ q₁ := fun h => ha (hq₁ h)
  have ha2 : a ∉ q₂ := fun h => ha (hq₂ h)
  have hau : a ∉ q₁ ∪ q₂ := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2 <;> [exact ha1 h1; exact ha2 h2]
  have hunion : insert a q₁ ∪ insert a q₂ = insert a (q₁ ∪ q₂) := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have hsdiff : (insert a s) \ insert a (q₁ ∪ q₂) = s \ (q₁ ∪ q₂) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨hx, fun h => hnot (Or.inr h)⟩
    · rintro ⟨hx, hnot⟩
      refine ⟨Or.inr hx, ?_⟩
      rintro (rfl | h)
      · exact ha hx
      · exact hnot h
  rw [hunion, hsdiff, Finset.card_insert_of_notMem ha1, Finset.card_insert_of_notMem ha2,
    Finset.card_insert_of_notMem hau, Finset.prod_insert hau, pow_succ, pow_succ, pow_succ]
  ring

private lemma pairWeight_insert_yn {a : ℕ} {s q₁ q₂ : Finset ℕ} (ha : a ∉ s)
    (hq₁ : q₁ ⊆ s) (hq₂ : q₂ ⊆ s) :
    pairWeight (insert a s) (insert a q₁) q₂ =
      (4 : ℝ) / (5 * (a : ℝ)) * pairWeight s q₁ q₂ := by
  unfold pairWeight
  have ha1 : a ∉ q₁ := fun h => ha (hq₁ h)
  have ha2 : a ∉ q₂ := fun h => ha (hq₂ h)
  have hau : a ∉ q₁ ∪ q₂ := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2 <;> [exact ha1 h1; exact ha2 h2]
  have hunion : insert a q₁ ∪ q₂ = insert a (q₁ ∪ q₂) := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have hsdiff : (insert a s) \ insert a (q₁ ∪ q₂) = s \ (q₁ ∪ q₂) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨hx, fun h => hnot (Or.inr h)⟩
    · rintro ⟨hx, hnot⟩
      refine ⟨Or.inr hx, ?_⟩
      rintro (rfl | h)
      · exact ha hx
      · exact hnot h
  rw [hunion, hsdiff, Finset.card_insert_of_notMem ha1, Finset.card_insert_of_notMem hau,
    Finset.prod_insert hau, pow_succ, pow_succ]
  ring

private lemma pairWeight_insert_ny {a : ℕ} {s q₁ q₂ : Finset ℕ} (ha : a ∉ s)
    (hq₁ : q₁ ⊆ s) (hq₂ : q₂ ⊆ s) :
    pairWeight (insert a s) q₁ (insert a q₂) =
      (4 : ℝ) / (5 * (a : ℝ)) * pairWeight s q₁ q₂ := by
  unfold pairWeight
  have ha1 : a ∉ q₁ := fun h => ha (hq₁ h)
  have ha2 : a ∉ q₂ := fun h => ha (hq₂ h)
  have hau : a ∉ q₁ ∪ q₂ := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2 <;> [exact ha1 h1; exact ha2 h2]
  have hunion : q₁ ∪ insert a q₂ = insert a (q₁ ∪ q₂) := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have hsdiff : (insert a s) \ insert a (q₁ ∪ q₂) = s \ (q₁ ∪ q₂) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨hx, fun h => hnot (Or.inr h)⟩
    · rintro ⟨hx, hnot⟩
      refine ⟨Or.inr hx, ?_⟩
      rintro (rfl | h)
      · exact ha hx
      · exact hnot h
  rw [hunion, hsdiff, Finset.card_insert_of_notMem ha2, Finset.card_insert_of_notMem hau,
    Finset.prod_insert hau, pow_succ, pow_succ]
  ring

private lemma cexp_add_cexp_neg_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp ((-(θ : ℂ)) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

private lemma char_fn_complex_prod (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p) (t : ℝ) :
    ∑ q₁ ∈ Q.powerset, ∑ q₂ ∈ Q.powerset,
      (pairWeight Q q₁ q₂ : ℂ) *
        Complex.exp (((t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)) : ℝ) : ℂ) *
          Complex.I) =
    ∏ p ∈ Q, ((1 + 4 / (p : ℝ) -
      (8 / 5) * (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) : ℝ) : ℂ) := by
  induction Q using Finset.induction_on with
  | empty =>
    simp [pairWeight, padProd]
  | insert a s ha ih =>
    have ha_pos : 0 < a := hQ a (Finset.mem_insert_self a s)
    have hs_pos : ∀ p ∈ s, 0 < p := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, ← ih hs_pos]
    rw [sum_powerset_insert_eq ha]
    simp_rw [sum_powerset_insert_eq ha]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    set F : Finset ℕ → Finset ℕ → ℂ := fun q₁ q₂ =>
      (pairWeight s q₁ q₂ : ℂ) *
        Complex.exp (((t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)) : ℝ) : ℂ) *
          Complex.I)
    have hnn : ∀ q₁ ∈ s.powerset, ∀ q₂ ∈ s.powerset,
        (pairWeight (insert a s) q₁ q₂ : ℂ) *
          Complex.exp (((t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)) : ℝ) : ℂ) *
            Complex.I) =
        ((1 - (4 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) * F q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂
      dsimp only [F]
      rw [pairWeight_insert_nn ha (Finset.mem_powerset.mp hq₁) (Finset.mem_powerset.mp hq₂),
        Complex.ofReal_mul]
      ring
    have hny : ∀ q₁ ∈ s.powerset, ∀ q₂ ∈ s.powerset,
        (pairWeight (insert a s) q₁ (insert a q₂) : ℂ) *
          Complex.exp (((t * (Real.log (padProd q₁ : ℝ) -
            Real.log (padProd (insert a q₂) : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (((4 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((-(t * Real.log (a : ℝ)) : ℝ) : ℂ) * Complex.I) * F q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂
      dsimp only [F]
      have hq₁s := Finset.mem_powerset.mp hq₁
      have hq₂s := Finset.mem_powerset.mp hq₂
      have ha2 : a ∉ q₂ := fun h => ha (hq₂s h)
      rw [pairWeight_insert_ny ha hq₁s hq₂s, Complex.ofReal_mul,
        log_padProd_insert ha2 ha_pos (fun p hp => hs_pos p (hq₂s hp))]
      have hexp :
          Complex.exp (((t * (Real.log (padProd q₁ : ℝ) -
            (Real.log (a : ℝ) + Real.log (padProd q₂ : ℝ))) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-(t * Real.log (a : ℝ)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)) : ℝ) : ℂ) *
            Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        rw [← add_mul, ← Complex.ofReal_add]
        congr 2; ring
      rw [hexp]; ring
    have hyn : ∀ q₁ ∈ s.powerset, ∀ q₂ ∈ s.powerset,
        (pairWeight (insert a s) (insert a q₁) q₂ : ℂ) *
          Complex.exp (((t * (Real.log (padProd (insert a q₁) : ℝ) -
            Real.log (padProd q₂ : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (((4 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((t * Real.log (a : ℝ) : ℝ) : ℂ) * Complex.I) * F q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂
      dsimp only [F]
      have hq₁s := Finset.mem_powerset.mp hq₁
      have hq₂s := Finset.mem_powerset.mp hq₂
      have ha1 : a ∉ q₁ := fun h => ha (hq₁s h)
      rw [pairWeight_insert_yn ha hq₁s hq₂s, Complex.ofReal_mul,
        log_padProd_insert ha1 ha_pos (fun p hp => hs_pos p (hq₁s hp))]
      have hexp :
          Complex.exp (((t * (Real.log (a : ℝ) + Real.log (padProd q₁ : ℝ) -
            Real.log (padProd q₂ : ℝ)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((t * Real.log (a : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)) : ℝ) : ℂ) *
            Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        rw [← add_mul, ← Complex.ofReal_add]
        congr 2; ring
      rw [hexp]; ring
    have hyy : ∀ q₁ ∈ s.powerset, ∀ q₂ ∈ s.powerset,
        (pairWeight (insert a s) (insert a q₁) (insert a q₂) : ℂ) *
          Complex.exp (((t * (Real.log (padProd (insert a q₁) : ℝ) -
            Real.log (padProd (insert a q₂) : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (((16 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) * F q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂
      dsimp only [F]
      have hq₁s := Finset.mem_powerset.mp hq₁
      have hq₂s := Finset.mem_powerset.mp hq₂
      have ha1 : a ∉ q₁ := fun h => ha (hq₁s h)
      have ha2 : a ∉ q₂ := fun h => ha (hq₂s h)
      rw [pairWeight_insert_yy ha hq₁s hq₂s, Complex.ofReal_mul,
        log_padProd_insert ha1 ha_pos (fun p hp => hs_pos p (hq₁s hp)),
        log_padProd_insert ha2 ha_pos (fun p hp => hs_pos p (hq₂s hp))]
      have hsub : Real.log (a : ℝ) + Real.log (padProd q₁ : ℝ) -
          (Real.log (a : ℝ) + Real.log (padProd q₂ : ℝ)) =
          Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ) := by ring
      rw [hsub]; ring
    have hsum1 : ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset,
        (pairWeight (insert a s) q₁ q₂ : ℂ) *
          Complex.exp (((t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)) : ℝ) : ℂ) *
            Complex.I) =
        ((1 - (4 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) * ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ q₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q₂ hq₂ => hnn q₁ hq₁ q₂ hq₂
    have hsum2 : ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset,
        (pairWeight (insert a s) q₁ (insert a q₂) : ℂ) *
          Complex.exp (((t * (Real.log (padProd q₁ : ℝ) -
            Real.log (padProd (insert a q₂) : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (((4 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((-(t * Real.log (a : ℝ)) : ℝ) : ℂ) * Complex.I) *
          ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ q₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q₂ hq₂ => hny q₁ hq₁ q₂ hq₂
    have hsum3 : ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset,
        (pairWeight (insert a s) (insert a q₁) q₂ : ℂ) *
          Complex.exp (((t * (Real.log (padProd (insert a q₁) : ℝ) -
            Real.log (padProd q₂ : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (((4 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((t * Real.log (a : ℝ) : ℝ) : ℂ) * Complex.I) *
          ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ q₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q₂ hq₂ => hyn q₁ hq₁ q₂ hq₂
    have hsum4 : ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset,
        (pairWeight (insert a s) (insert a q₁) (insert a q₂) : ℂ) *
          Complex.exp (((t * (Real.log (padProd (insert a q₁) : ℝ) -
            Real.log (padProd (insert a q₂) : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (((16 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) *
          ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ q₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q₂ hq₂ => hyy q₁ hq₁ q₂ hq₂
    rw [hsum1, hsum2, hsum3, hsum4]
    set Ssum := ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ q₂
    have hcomb :
        ((1 - (4 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) * Ssum +
          (((4 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) *
            Complex.exp (((-(t * Real.log (a : ℝ)) : ℝ) : ℂ) * Complex.I) * Ssum +
        ((((4 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) *
            Complex.exp (((t * Real.log (a : ℝ) : ℝ) : ℂ) * Complex.I) * Ssum +
          (((16 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) * Ssum) =
        (((1 - (4 : ℝ) / (5 * (a : ℝ)) + (16 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) +
          (((4 : ℝ) / (5 * (a : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (((t * Real.log (a : ℝ) : ℝ) : ℂ) * Complex.I) +
              Complex.exp ((-((t * Real.log (a : ℝ) : ℝ) : ℂ)) * Complex.I))) * Ssum := by
      rw [Complex.ofReal_neg, Complex.ofReal_add]
      ring
    rw [hcomb, cexp_add_cexp_neg_I (t * Real.log (a : ℝ))]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
    field_simp [ha_ne]
    ring

private lemma char_fn_prod (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p) (t : ℝ) :
    ∑ q₁ ∈ Q.powerset, ∑ q₂ ∈ Q.powerset,
      pairWeight Q q₁ q₂ *
        Real.cos (t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ))) =
    ∏ p ∈ Q, (1 + 4 / (p : ℝ) -
      (8 / 5) * (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ)) := by
  have h := congrArg Complex.re (char_fn_complex_prod Q hQ t)
  have hrhs : (∏ p ∈ Q, ((1 + 4 / (p : ℝ) -
      (8 / 5) * (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) : ℝ) : ℂ)).re =
      ∏ p ∈ Q, (1 + 4 / (p : ℝ) -
        (8 / 5) * (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ)) := by
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hrhs] at h
  rw [← h]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
  congr 1
  rw [Complex.exp_ofReal_mul_I_re]

private lemma char_fn_prod_le_exp (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p) (t : ℝ) :
    ∏ p ∈ Q, (1 + 4 / (p : ℝ) -
      (8 / 5) * (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ)) ≤
    (∏ p ∈ Q, (1 + 4 / (p : ℝ))) *
      Real.exp (-(8 / 5) * ∑ p ∈ Q, (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4)) := by
  have hfac : ∀ p ∈ Q,
      1 + 4 / (p : ℝ) - (8 / 5) * (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) =
      (1 + 4 / (p : ℝ)) *
        (1 - (8 / 5) * (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4)) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hQ p hp
    have hp4_pos : (0 : ℝ) < (p : ℝ) + 4 := by linarith
    field_simp [hp_pos.ne', hp4_pos.ne']
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun p _ => by positivity)
  rw [Finset.mul_sum, Real.exp_sum]
  refine EnvData.prod_le_prod_nn Q _ _ ?_ ?_
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hQ p hp
    have hcos : 1 - Real.cos (t * Real.log (p : ℝ)) ≤ 2 := by
      linarith [Real.neg_one_le_cos (t * Real.log (p : ℝ))]
    have hdiv : (8 / 5 : ℝ) * (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith
    linarith
  · intro p _
    have h1 := Real.add_one_le_exp
      (-(8 / 5 : ℝ) * ((1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4)))
    have heq : 1 - (8 / 5 : ℝ) * (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) =
        -(8 / 5 : ℝ) * ((1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4)) + 1 := by ring
    rw [heq]; exact h1

/-! ## Dirichlet kernel and Abel summation for the prime cosine lower bound -/

private lemma sum_cos_arith_abs_le (α θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 50) (m : ℕ) :
    |∑ k ∈ Finset.range m, Real.cos (α + θ * (k : ℝ))| ≤ 4 / θ := by
  have hhalf_pos : 0 < θ / 2 := by linarith
  have hhalf_le : θ / 2 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin_ge : θ / 4 ≤ Real.sin (θ / 2) := by
    have hj := Real.mul_le_sin hhalf_pos.le hhalf_le
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h1 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    nlinarith
  have hsin_pos : 0 < Real.sin (θ / 2) := lt_of_lt_of_le (by linarith) hsin_ge
  have htele : 2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range m, Real.cos (α + θ * (k : ℝ)) =
      Real.sin (α + θ * (m : ℝ) - θ / 2) - Real.sin (α - θ / 2) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range m,
        2 * Real.sin (θ / 2) * Real.cos (α + θ * (k : ℝ)) =
        Real.sin (α + θ * ((k + 1 : ℕ) : ℝ) - θ / 2) -
          Real.sin (α + θ * (k : ℝ) - θ / 2) := by
      intro k _
      have h1 : α + θ * ((k + 1 : ℕ) : ℝ) - θ / 2 = (α + θ * (k : ℝ)) + θ / 2 := by
        push_cast; ring
      have h2 : α + θ * (k : ℝ) - θ / 2 = (α + θ * (k : ℝ)) - θ / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k => Real.sin (α + θ * (k : ℝ) - θ / 2))]
    simp
  have habs_rhs : |Real.sin (α + θ * (m : ℝ) - θ / 2) - Real.sin (α - θ / 2)| ≤ 2 := by
    calc |Real.sin (α + θ * (m : ℝ) - θ / 2) - Real.sin (α - θ / 2)|
        ≤ |Real.sin (α + θ * (m : ℝ) - θ / 2)| + |Real.sin (α - θ / 2)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have hmul_abs : |2 * Real.sin (θ / 2)| * |∑ k ∈ Finset.range m, Real.cos (α + θ * (k : ℝ))| ≤ 2 := by
    rw [← abs_mul, htele]; exact habs_rhs
  rw [abs_of_pos (mul_pos zero_lt_two hsin_pos)] at hmul_abs
  have hdenom_ge : θ / 2 ≤ 2 * Real.sin (θ / 2) := by linarith
  have h1 : (θ / 2) * |∑ k ∈ Finset.range m, Real.cos (α + θ * (k : ℝ))| ≤ 2 :=
    (mul_le_mul_of_nonneg_right hdenom_ge (abs_nonneg _)).trans hmul_abs
  rw [le_div_iff₀ hθ0]
  linarith

private lemma abel_sum_le (a b : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ha_nn : ∀ k, 0 ≤ a k) (ha_dec : ∀ k, a (k + 1) ≤ a k)
    (hS : ∀ m, |∑ k ∈ Finset.range m, b k| ≤ B) (M : ℕ) :
    ∑ k ∈ Finset.range M, a k * b k ≤ a 0 * B := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [mul_nonneg (ha_nn 0) hB]
  set S : ℕ → ℝ := fun m => ∑ k ∈ Finset.range m, b k
  have hident : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, a k * b k =
      a (n - 1) * S n + ∑ k ∈ Finset.range (n - 1), (a k - a (k + 1)) * S (k + 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [S]
      · have ih' := ih (by omega)
        have hstep : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
          have : n - 1 + 1 = n := by omega
          conv_lhs => rw [← this]
          rw [Finset.range_add_one]
        rw [Finset.sum_range_succ, ih', Nat.add_sub_cancel, hstep,
          Finset.sum_insert Finset.notMem_range_self]
        have hSn : S (n + 1) = S n + b n := Finset.sum_range_succ _ _
        have hnm : n - 1 + 1 = n := by omega
        rw [hnm, hSn]; ring
  rw [hident M (Nat.one_le_iff_ne_zero.mpr hM)]
  have h1 : a (M - 1) * S M ≤ a (M - 1) * B :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hS M)) (ha_nn (M - 1))
  have h2 : ∑ k ∈ Finset.range (M - 1), (a k - a (k + 1)) * S (k + 1) ≤
      ∑ k ∈ Finset.range (M - 1), (a k - a (k + 1)) * B := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hS (k + 1))) (sub_nonneg.mpr (ha_dec k))
  have htele : ∑ k ∈ Finset.range (M - 1), (a k - a (k + 1)) = a 0 - a (M - 1) := by
    have := Finset.sum_range_sub' a (M - 1)
    linarith
  rw [← Finset.sum_mul, htele] at h2
  linarith

private lemma prime_cos_sum_lower_bound (Y₀ : ℝ) (hY₀_ge : 1000 ≤ Y₀)
    (hY₀ : ∀ y : ℝ, Y₀ ≤ y →
      (3 / 4 - 1 / 10000 : ℝ) * y ≤ thetaQ y ∧ thetaQ y ≤ (3 / 4 + 1 / 10000 : ℝ) * y)
    {L t : ℝ} (hL_log : max 1000 (Real.log Y₀ + 1) ≤ 100 * Real.log L + 1)
    (hL_ge : 100 * Real.log L + 1 ≤ L) (ht_lo : 1 / L ≤ t) (ht_hi : t ≤ 1)
    {Q : Finset ℕ}
    (hQ : Q = (Nat.primesLE ⌊Real.exp L⌋₊).filter
      (fun p : ℕ => L ^ (100 : ℝ) < (p : ℝ) ∧ p % 5 ≠ 1)) :
    (11 / 16 : ℝ) * Real.log (L / max (100 * Real.log L + 1) (1 / t)) - 4 ≤
      ∑ p ∈ Q, (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) := by
  set u₀ := max (100 * Real.log L + 1) (1 / t)
  have hu₀_ge_1000 : 1000 ≤ u₀ :=
    (le_max_left _ _).trans (hL_log.trans (le_max_left _ _))
  have hu₀_ge_logY : Real.log Y₀ + 1 ≤ u₀ :=
    (le_max_right _ _).trans (hL_log.trans (le_max_left _ _))
  have hL_pos : 0 < L := by
    have : 1000 ≤ 100 * Real.log L + 1 := (le_max_left _ _).trans hL_log
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos zero_lt_one hL_pos) ht_lo
  have hu₀_le_L : u₀ ≤ L := max_le hL_ge ((div_le_iff₀ ht_pos).mpr (by
    have := (div_le_iff₀ hL_pos).mp ht_lo; linarith))
  have hsum_nn : 0 ≤ ∑ p ∈ Q, (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) :=
    Finset.sum_nonneg fun p _ => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)
  by_cases hshort : L - 1 ≤ u₀
  · have hratio : L / u₀ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog_le : Real.log (L / u₀) ≤ 1 := by
      calc Real.log (L / u₀) ≤ Real.log 2 :=
            Real.log_le_log (div_pos hL_pos (by linarith)) hratio
        _ ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        _ = 1 := by norm_num
    linarith
  push Not at hshort
  set δ : ℝ := 1 / 50
  set u : ℕ → ℝ := fun k => u₀ + δ * (k : ℝ)
  set M := ⌊(L - u₀) / δ⌋₊
  set B : ℕ → Finset ℕ := fun k =>
    (Finset.Ioc ⌊Real.exp (u k)⌋₊ ⌊Real.exp (u k + δ)⌋₊).filter (fun p => Nat.Prime p ∧ p % 5 ≠ 1)
  have hB_sub : ∀ k ∈ Finset.range M, B k ⊆ Q := by
    intro k hk p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [hQ, Finset.mem_filter, Nat.mem_primesLE]
    have hk_lt : k < M := Finset.mem_range.mp hk
    have huk_le : u k + δ ≤ L := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_lt
      have hM : (M : ℝ) ≤ (L - u₀) / δ := Nat.floor_le (by positivity)
      have : δ * ((k + 1 : ℕ) : ℝ) ≤ L - u₀ := by
        have := mul_le_mul_of_nonneg_left (hk1.trans hM) (by positivity : (0 : ℝ) ≤ δ)
        rwa [mul_div_cancel₀ _ (by norm_num : δ ≠ 0)] at this
      dsimp only [u]; push_cast at this; linarith
    have hp_gt : Real.exp (u k) < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hp.1.1
    have hp_le : (p : ℝ) ≤ Real.exp (u k + δ) :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp hp.1.2
    have hL100_lt : L ^ (100 : ℝ) < (p : ℝ) := by
      rw [Real.rpow_def_of_pos hL_pos]
      have h1 : Real.log L * 100 < u k := by
        have : 100 * Real.log L + 1 ≤ u₀ := le_max_left _ _
        dsimp only [u]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ δ) (Nat.cast_nonneg k)]
      exact (Real.exp_lt_exp.mpr h1).trans hp_gt
    have hp_le_L : p ≤ ⌊Real.exp L⌋₊ :=
      Nat.le_floor (hp_le.trans (Real.exp_le_exp.mpr huk_le))
    exact ⟨⟨hp_le_L, hp.2.1⟩, hL100_lt, hp.2.2⟩
  have hB_disj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ) B := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : u k₁ + δ ≤ u k₂ := by
        have : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        dsimp only [u]; push_cast at this; norm_num [δ] at this ⊢; linarith
      have hfl : ⌊Real.exp (u k₁ + δ)⌋₊ ≤ ⌊Real.exp (u k₂)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr hle)
      omega
    · have hle : u k₂ + δ ≤ u k₁ := by
        have : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        dsimp only [u]; push_cast at this; norm_num [δ] at this ⊢; linarith
      have hfl : ⌊Real.exp (u k₂ + δ)⌋₊ ≤ ⌊Real.exp (u k₁)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr hle)
      omega
  have hQ_ge_blocks :
      ∑ k ∈ Finset.range M, ∑ p ∈ B k, (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) ≤
      ∑ p ∈ Q, (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) := by
    rw [← Finset.sum_biUnion hB_disj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hB_sub)
      fun p _ _ => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)
  have hexpδ_lo : (51 / 50 : ℝ) ≤ Real.exp δ := by
    have := Real.add_one_le_exp δ; norm_num [δ] at this ⊢; linarith
  have hexpδ_hi : Real.exp δ ≤ 50 / 49 := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by
      have := Real.add_one_le_exp (-δ); linarith
    rw [Real.exp_neg] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos δ).le
    rw [inv_mul_cancel₀ (Real.exp_pos δ).ne'] at h2
    norm_num [δ] at h2 ⊢; linarith
  have hblock_lb : ∀ k ∈ Finset.range M,
      (1 - Real.cos (t * u k) - δ) * ((72 / 100 : ℝ) * (δ / u k)) ≤
      ∑ p ∈ B k, (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) := by
    intro k _
    have huk_ge : 1000 ≤ u k := by
      dsimp only [u]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ δ) (Nat.cast_nonneg k)]
    have hexpk_geY : Y₀ ≤ Real.exp (u k) := by
      have hYpos : 0 < Y₀ := by linarith
      calc Y₀ = Real.exp (Real.log Y₀) := (Real.exp_log hYpos).symm
        _ ≤ Real.exp (u k) := Real.exp_le_exp.mpr (by
          dsimp only [u]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ δ) (Nat.cast_nonneg k)])
    have hexpk_big : (100000 : ℝ) ≤ Real.exp (u k) := by
      have h1 : (500 : ℝ) ≤ Real.exp (u k / 2) := by
        linarith [Real.add_one_le_exp (u k / 2)]
      calc (100000 : ℝ) ≤ 500 * 500 := by norm_num
        _ ≤ Real.exp (u k / 2) * Real.exp (u k / 2) := mul_le_mul h1 h1 (by norm_num) (by linarith)
        _ = Real.exp (u k) := by rw [← Real.exp_add]; ring_nf
    have h1_sum : (72 / 100 : ℝ) * (δ / u k) ≤ ∑ p ∈ B k, ((p : ℝ) + 4)⁻¹ := by
      have hterm : ∀ p ∈ B k,
          Real.log (p : ℝ) / ((1023 / 1000 : ℝ) * Real.exp (u k) * u k) ≤ ((p : ℝ) + 4)⁻¹ := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp_gt : Real.exp (u k) < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hp.1.1
        have hp_le : (p : ℝ) ≤ Real.exp (u k + δ) :=
          (Nat.le_floor_iff (Real.exp_pos _).le).mp hp.1.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := (Real.exp_pos _).trans hp_gt
        have hlog_le : Real.log (p : ℝ) ≤ u k + δ := by
          calc Real.log (p : ℝ) ≤ Real.log (Real.exp (u k + δ)) := Real.log_le_log hp_pos hp_le
            _ = u k + δ := Real.log_exp _
        have hlog_le' : Real.log (p : ℝ) ≤ (1001 / 1000 : ℝ) * u k := by
          norm_num [δ] at hlog_le ⊢; linarith
        have hp4_le : (p : ℝ) + 4 ≤ (1021 / 1000 : ℝ) * Real.exp (u k) := by
          have hexp_mul : Real.exp (u k + δ) = Real.exp δ * Real.exp (u k) := by
            rw [Real.exp_add, mul_comm]
          rw [hexp_mul] at hp_le
          have h1 : (p : ℝ) ≤ (50 / 49 : ℝ) * Real.exp (u k) :=
            hp_le.trans (mul_le_mul_of_nonneg_right hexpδ_hi (Real.exp_pos _).le)
          nlinarith [Real.exp_pos (u k)]
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc Real.log (p : ℝ) * ((p : ℝ) + 4)
            ≤ ((1001 / 1000 : ℝ) * u k) * ((1021 / 1000 : ℝ) * Real.exp (u k)) :=
              mul_le_mul hlog_le' hp4_le (by positivity) (by positivity)
          _ ≤ (1023 / 1000 : ℝ) * Real.exp (u k) * u k := by
              nlinarith [Real.exp_pos (u k)]
      have htheta_eq : ∑ p ∈ B k, Real.log (p : ℝ) =
          thetaQ (Real.exp (u k + δ)) - thetaQ (Real.exp (u k)) :=
        (thetaQ_sub _ _ (Real.exp_le_exp.mpr (by norm_num [δ]))).symm
      have hexp_mono : Real.exp (u k) ≤ Real.exp (u k + δ) :=
        Real.exp_le_exp.mpr (by norm_num [δ])
      have hb1 := (hY₀ (Real.exp (u k + δ)) (hexpk_geY.trans hexp_mono)).1
      have hb0 := (hY₀ _ hexpk_geY).2
      have hdiff : (72 / 100 : ℝ) * δ * (1023 / 1000 : ℝ) * Real.exp (u k) ≤
          thetaQ (Real.exp (u k + δ)) - thetaQ (Real.exp (u k)) := by
        have hexp_mul : Real.exp (u k + δ) = Real.exp δ * Real.exp (u k) := by
          rw [Real.exp_add, mul_comm]
        rw [hexp_mul] at hb1 ⊢
        have h1 : (3 / 4 - 1 / 10000 : ℝ) * ((51 / 50 : ℝ) * Real.exp (u k)) ≤
            thetaQ (Real.exp δ * Real.exp (u k)) := by
          refine le_trans ?_ hb1
          nlinarith [Real.exp_pos (u k)]
        norm_num [δ] at h1 ⊢
        nlinarith [Real.exp_pos (u k)]
      calc (72 / 100 : ℝ) * (δ / u k)
          = ((72 / 100 : ℝ) * δ * (1023 / 1000 : ℝ) * Real.exp (u k)) /
              ((1023 / 1000 : ℝ) * Real.exp (u k) * u k) := by
            have he0 : Real.exp (u k) ≠ 0 := (Real.exp_pos _).ne'
            have hu0 : u k ≠ 0 := by linarith
            field_simp [he0, hu0]
        _ ≤ (thetaQ (Real.exp (u k + δ)) - thetaQ (Real.exp (u k))) /
              ((1023 / 1000 : ℝ) * Real.exp (u k) * u k) :=
            div_le_div_of_nonneg_right hdiff (by positivity)
        _ = ∑ p ∈ B k, Real.log (p : ℝ) / ((1023 / 1000 : ℝ) * Real.exp (u k) * u k) := by
            rw [← htheta_eq, Finset.sum_div]
        _ ≤ ∑ p ∈ B k, ((p : ℝ) + 4)⁻¹ := Finset.sum_le_sum hterm
    have hcos_pt : ∀ p ∈ B k,
        max 0 (1 - Real.cos (t * u k) - δ) * ((p : ℝ) + 4)⁻¹ ≤
        (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) := by
      intro p hp
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [max_le_iff]
      refine ⟨sub_nonneg.mpr (Real.cos_le_one _), ?_⟩
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_gt : Real.exp (u k) < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hp.1.1
      have hp_le : (p : ℝ) ≤ Real.exp (u k + δ) :=
        (Nat.le_floor_iff (Real.exp_pos _).le).mp hp.1.2
      have hp_pos : (0 : ℝ) < (p : ℝ) := (Real.exp_pos _).trans hp_gt
      have hlog_lo : u k < Real.log (p : ℝ) := by
        rw [← Real.exp_lt_exp, Real.exp_log hp_pos]; exact hp_gt
      have hlog_hi : Real.log (p : ℝ) ≤ u k + δ := by
        calc Real.log (p : ℝ) ≤ Real.log (Real.exp (u k + δ)) := Real.log_le_log hp_pos hp_le
          _ = u k + δ := Real.log_exp _
      have hlip := Real.abs_cos_sub_cos_le (t * Real.log (p : ℝ)) (t * u k)
      have hdiff_abs : |t * Real.log (p : ℝ) - t * u k| ≤ δ := by
        rw [← mul_sub, abs_mul, abs_of_pos ht_pos, abs_of_pos (by linarith)]
        nlinarith
      have hcos_le : Real.cos (t * Real.log (p : ℝ)) - Real.cos (t * u k) ≤ δ :=
        (le_abs_self _).trans (hlip.trans hdiff_abs)
      linarith
    calc (1 - Real.cos (t * u k) - δ) * ((72 / 100 : ℝ) * (δ / u k))
        ≤ max 0 (1 - Real.cos (t * u k) - δ) * ((72 / 100 : ℝ) * (δ / u k)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ max 0 (1 - Real.cos (t * u k) - δ) * ∑ p ∈ B k, ((p : ℝ) + 4)⁻¹ :=
          mul_le_mul_of_nonneg_left h1_sum (le_max_left _ _)
      _ = ∑ p ∈ B k, max 0 (1 - Real.cos (t * u k) - δ) * ((p : ℝ) + 4)⁻¹ := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ B k, (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) :=
          Finset.sum_le_sum hcos_pt
  have hlog_sum : Real.log (L / u₀) - 1 ≤ ∑ k ∈ Finset.range M, δ / u k := by
    have hterm : ∀ k ∈ Finset.range M, Real.log (u (k + 1)) - Real.log (u k) ≤ δ / u k := by
      intro k _
      have huk_pos : 0 < u k := by
        dsimp only [u]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ δ) (Nat.cast_nonneg k)]
      have huk1_eq : u (k + 1) = u k + δ := by dsimp only [u]; push_cast; ring
      rw [huk1_eq, ← Real.log_div (by positivity) huk_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < u k + δ) huk_pos)
      have h2 : (u k + δ) / u k - 1 = δ / u k := by field_simp [huk_pos.ne']; ring
      linarith
    have htele : ∑ k ∈ Finset.range M, (Real.log (u (k + 1)) - Real.log (u k)) =
        Real.log (u M) - Real.log u₀ := by
      rw [Finset.sum_range_sub (fun k => Real.log (u k))]
      simp [u]
    have huM_ge : L / 2 ≤ u M := by
      have hM_gt : (L - u₀) / δ - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
      have h1 : L - u₀ - δ < δ * (M : ℝ) := by
        have := mul_lt_mul_of_pos_left hM_gt (by positivity : (0 : ℝ) < δ)
        rw [mul_sub, mul_div_cancel₀ _ (by norm_num : δ ≠ 0), mul_one] at this
        exact this
      dsimp only [u]; norm_num [δ] at h1 ⊢; linarith
    have huM_pos : 0 < u M := lt_of_lt_of_le (by linarith) huM_ge
    have hlog2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        _ = 1 := by norm_num
    calc Real.log (L / u₀) - 1
        ≤ Real.log (L / u₀) - Real.log 2 := by linarith
      _ = Real.log (L / 2) - Real.log u₀ := by
          rw [Real.log_div hL_pos.ne' (by linarith), Real.log_div hL_pos.ne' (by norm_num)]; ring
      _ ≤ Real.log (u M) - Real.log u₀ :=
          sub_le_sub_right (Real.log_le_log (by linarith) huM_ge) _
      _ = ∑ k ∈ Finset.range M, (Real.log (u (k + 1)) - Real.log (u k)) := htele.symm
      _ ≤ ∑ k ∈ Finset.range M, δ / u k := Finset.sum_le_sum hterm
  have hcos_sum : ∑ k ∈ Finset.range M, (δ / u k) * Real.cos (t * u k) ≤ 4 := by
    have habel := abel_sum_le (fun k => δ / u k) (fun k => Real.cos (t * u k))
      (4 / (t * δ)) (by positivity)
      (fun k => div_nonneg (by positivity) (by
        dsimp only [u]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ δ) (Nat.cast_nonneg k)]))
      (fun k => by
        refine div_le_div_of_nonneg_left (by positivity) (by
          dsimp only [u]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ δ) (Nat.cast_nonneg k)]) ?_
        dsimp only [u]; push_cast; norm_num [δ])
      (fun m => by
        have hrew : ∀ k, Real.cos (t * u k) = Real.cos (t * u₀ + (t * δ) * (k : ℝ)) := by
          intro k; congr 1; dsimp only [u]; ring
        simp_rw [hrew]
        exact sum_cos_arith_abs_le (t * u₀) (t * δ) (mul_pos ht_pos (by norm_num [δ]))
          (by norm_num [δ]; nlinarith) m)
      M
    have hprod : (δ / u 0) * (4 / (t * δ)) ≤ 4 := by
      have hu0_eq : u 0 = u₀ := by simp [u]
      rw [hu0_eq]
      have htu : 1 ≤ t * u₀ := by
        have h1 : 1 / t ≤ u₀ := le_max_right _ _
        have := (div_le_iff₀ ht_pos).mp h1
        linarith
      have hδne : δ ≠ 0 := by norm_num [δ]
      have hsimp : δ / u₀ * (4 / (t * δ)) = 4 / (t * u₀) := by
        field_simp [hδne, ht_pos.ne', (show u₀ ≠ 0 by linarith)]
      rw [hsimp, div_le_iff₀ (by linarith)]
      linarith
    exact habel.trans hprod
  have hblocks_sum :
      (72 / 100 : ℝ) * (1 - δ) * (∑ k ∈ Finset.range M, δ / u k) -
        (72 / 100 : ℝ) * (∑ k ∈ Finset.range M, (δ / u k) * Real.cos (t * u k)) ≤
      ∑ k ∈ Finset.range M, ∑ p ∈ B k, (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) := by
    have hrew :
        (72 / 100 : ℝ) * (1 - δ) * (∑ k ∈ Finset.range M, δ / u k) -
          (72 / 100 : ℝ) * (∑ k ∈ Finset.range M, (δ / u k) * Real.cos (t * u k)) =
        ∑ k ∈ Finset.range M, (1 - Real.cos (t * u k) - δ) * ((72 / 100 : ℝ) * (δ / u k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    exact Finset.sum_le_sum hblock_lb
  have hlog_nn : 0 ≤ Real.log (L / u₀) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr hu₀_le_L)
  have hfinal : (11 / 16 : ℝ) * Real.log (L / u₀) - 4 ≤
      (72 / 100 : ℝ) * (1 - δ) * (∑ k ∈ Finset.range M, δ / u k) -
        (72 / 100 : ℝ) * (∑ k ∈ Finset.range M, (δ / u k) * Real.cos (t * u k)) := by
    norm_num [δ]
    nlinarith
  exact hfinal.trans (hblocks_sum.trans hQ_ge_blocks)

/-! ## Anti-concentration bound `anti_conc_Q` -/

private lemma poly_log_le_rpow_eventually :
    Filter.Eventually (fun L : ℝ =>
      (100 * Real.log L + 1) ^ (11 / 10 : ℝ) ≤ L ^ (1 / 10 : ℝ)) Filter.atTop := by
  have hten : Filter.Tendsto (fun L : ℝ => Real.log L / L ^ (1 / 20 : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)
    exact h1.tendsto_div_nhds_zero
  have hev : Filter.Eventually (fun L : ℝ => Real.log L / L ^ (1 / 20 : ℝ) < 1 / 200) Filter.atTop := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hten (1 / 200) (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop N] with L hL
    have hLt := hN L hL
    rw [Real.dist_eq, sub_zero] at hLt
    exact (le_abs_self _).trans_lt hLt
  filter_upwards [hev,
    Filter.eventually_ge_atTop (200 ^ (20 : ℕ) : ℝ)] with L h1 hLge
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hLge
  have hlog_le : 100 * Real.log L ≤ (1 / 2 : ℝ) * L ^ (1 / 20 : ℝ) := by
    have hpow_pos : 0 < L ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have := (div_lt_iff₀ hpow_pos).mp h1
    linarith
  have h200 : (200 : ℝ) ≤ L ^ (1 / 20 : ℝ) := by
    have h1 : ((200 : ℝ) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) ≤ L ^ (1 / 20 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      simpa using hLge
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 200)] at h1
    norm_num at h1
    exact h1
  have hsum : 100 * Real.log L + 1 ≤ L ^ (1 / 20 : ℝ) := by linarith
  have hrpow : (100 * Real.log L + 1) ^ (11 / 10 : ℝ) ≤ (L ^ (1 / 20 : ℝ)) ^ (11 / 10 : ℝ) :=
    Real.rpow_le_rpow (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ L)]) hsum (by norm_num)
  rw [← Real.rpow_mul hLpos.le] at hrpow
  have hexp_le : L ^ ((1 / 20 : ℝ) * (11 / 10)) ≤ L ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  exact hrpow.trans hexp_le

theorem anti_conc_Q :
    ∃ C_anti : ℝ, 0 < C_anti ∧
      Filter.Eventually (fun L : ℝ =>
        ∀ (Q : Finset ℕ),
          Q = (Nat.primesLE ⌊Real.exp L⌋₊).filter (fun p : ℕ => L ^ (100 : ℝ) < (p : ℝ) ∧ p % 5 ≠ 1) →
          (∑ q₁ ∈ Q.powerset, ∑ q₂ ∈ Q.powerset,
            if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
              (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / ((5 : ℝ) ^ (q₁ ∪ q₂).card) *
                (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
                (∏ p ∈ Q \ (q₁ ∪ q₂), (1 - (4 : ℝ) / (5 * (p : ℝ))))
            else 0) ≤
            C_anti * (∏ p ∈ Q, (1 + 4 / (p : ℝ))) / L) Filter.atTop := by
  obtain ⟨Y₀, hY₀_ge, hY₀⟩ := thetaQ_bounds
  refine ⟨4 * (1 + 11 * Real.exp (32 / 5)), by positivity, ?_⟩
  filter_upwards [poly_log_le_rpow_eventually,
    Filter.eventually_ge_atTop (max 160000 (Real.exp (max 1000 (Real.log Y₀ + 1))))] with L hpoly hL Q hQ
  have hL4 : 160000 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hL_log : max 1000 (Real.log Y₀ + 1) ≤ 100 * Real.log L + 1 := by
    have h1 : Real.exp (max 1000 (Real.log Y₀ + 1)) ≤ L := (le_max_right _ _).trans hL
    have h2 : max 1000 (Real.log Y₀ + 1) ≤ Real.log L := (Real.le_log_iff_exp_le hLpos).mpr h1
    have h3 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    linarith
  have hL_ge : 100 * Real.log L + 1 ≤ L := by
    linarith [log_le_div_two_hundred hL4]
  have hQ_pos : ∀ p ∈ Q, 0 < p := by
    intro p hp
    rw [hQ, Finset.mem_filter, Nat.mem_primesLE] at hp
    exact hp.1.2.pos
  have hQ_one : ∀ p ∈ Q, 1 ≤ p := fun p hp => hQ_pos p hp
  set S : ℝ := ∏ p ∈ Q, (1 + 4 / (p : ℝ))
  have hS_nn : 0 ≤ S := Finset.prod_nonneg fun p _ => by positivity
  set charFn : ℝ → ℝ := fun t =>
    ∏ p ∈ Q, (1 + 4 / (p : ℝ) -
      (8 / 5) * (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ))
  have hchar_cont : Continuous charFn := by
    unfold charFn; fun_prop
  have hchar_nn : ∀ t : ℝ, 0 ≤ charFn t := by
    intro t
    refine Finset.prod_nonneg fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hQ_pos p hp
    have hcos : 1 - Real.cos (t * Real.log (p : ℝ)) ≤ 2 := by
      linarith [Real.neg_one_le_cos (t * Real.log (p : ℝ))]
    have hdiv : (8 / 5 : ℝ) * (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) ≤ 4 / (p : ℝ) := by
      rw [div_le_div_iff_of_pos_right hp_pos]; linarith
    linarith
  have hchar_even : ∀ t : ℝ, charFn (-t) = charFn t := by
    intro t
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [neg_mul, Real.cos_neg]
  have hstep1 :
      (∑ q₁ ∈ Q.powerset, ∑ q₂ ∈ Q.powerset,
        if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
          pairWeight Q q₁ q₂ else 0) ≤
      2 * ∫ t in (-1 : ℝ)..1, (1 - |t|) * charFn t := by
    have hterm : ∀ q₁ ∈ Q.powerset, ∀ q₂ ∈ Q.powerset,
        (if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
          pairWeight Q q₁ q₂ else 0) ≤
        pairWeight Q q₁ q₂ * (2 * fejerK (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ))) := by
      intro q₁ _ q₂ _
      have hw := pairWeight_nonneg (q₁ := q₁) (q₂ := q₂) hQ_one
      have hfe := ind_abs_lt_one_le_two_fejerK (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ))
      split_ifs at hfe ⊢
      · nlinarith
      · exact mul_nonneg hw hfe
    have hsum_le :
        (∑ q₁ ∈ Q.powerset, ∑ q₂ ∈ Q.powerset,
          if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
            pairWeight Q q₁ q₂ else 0) ≤
        2 * ∑ q₁ ∈ Q.powerset, ∑ q₂ ∈ Q.powerset,
          ∫ t in (-1 : ℝ)..1, (1 - |t|) * (pairWeight Q q₁ q₂ *
            Real.cos (t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q₁ hq₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q₂ hq₂ => ?_
      refine (hterm q₁ hq₁ q₂ hq₂).trans_eq ?_
      rw [← mul_assoc, mul_comm (pairWeight Q q₁ q₂) 2, mul_assoc]
      congr 1
      unfold fejerK
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    refine hsum_le.trans_eq ?_
    congr 1
    have hpull1 : ∀ q₁ ∈ Q.powerset,
        ∑ q₂ ∈ Q.powerset, ∫ t in (-1 : ℝ)..1, (1 - |t|) * (pairWeight Q q₁ q₂ *
          Real.cos (t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)))) =
        ∫ t in (-1 : ℝ)..1, ∑ q₂ ∈ Q.powerset, (1 - |t|) * (pairWeight Q q₁ q₂ *
          Real.cos (t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)))) := by
      intro q₁ _
      exact (intervalIntegral.integral_finsetSum fun q₂ _ =>
        (by fun_prop : Continuous fun t : ℝ => (1 - |t|) * (pairWeight Q q₁ q₂ *
          Real.cos (t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ))))).intervalIntegrable _ _).symm
    rw [Finset.sum_congr rfl hpull1]
    rw [← intervalIntegral.integral_finsetSum fun q₁ _ =>
      (by fun_prop : Continuous fun t : ℝ => ∑ q₂ ∈ Q.powerset, (1 - |t|) * (pairWeight Q q₁ q₂ *
        Real.cos (t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ))))).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hfac :
        ∑ q₁ ∈ Q.powerset, ∑ q₂ ∈ Q.powerset, (1 - |t|) * (pairWeight Q q₁ q₂ *
          Real.cos (t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)))) =
        (1 - |t|) * ∑ q₁ ∈ Q.powerset, ∑ q₂ ∈ Q.powerset, pairWeight Q q₁ q₂ *
          Real.cos (t * (Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hfac, char_fn_prod Q hQ_pos t]
  have hstep2 : 2 * ∫ t in (-1 : ℝ)..1, (1 - |t|) * charFn t ≤
      4 * ∫ t in (0 : ℝ)..1, charFn t := by
    have hint1 : IntervalIntegrable (fun t => (1 - |t|) * charFn t) MeasureTheory.volume (-1) 1 :=
      (by fun_prop : Continuous fun t => (1 - |t|) * charFn t).intervalIntegrable _ _
    have hint2 : IntervalIntegrable charFn MeasureTheory.volume (-1) 1 :=
      hchar_cont.intervalIntegrable _ _
    have hmono : ∫ t in (-1 : ℝ)..1, (1 - |t|) * charFn t ≤ ∫ t in (-1 : ℝ)..1, charFn t := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun t _ => ?_
      have h1 : 1 - |t| ≤ 1 := by linarith [abs_nonneg t]
      nlinarith [hchar_nn t]
    have hsplit : ∫ t in (-1 : ℝ)..1, charFn t = 2 * ∫ t in (0 : ℝ)..1, charFn t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hchar_cont.intervalIntegrable (-1) 0) (hchar_cont.intervalIntegrable 0 1)]
      have hcomp := intervalIntegral.integral_comp_neg charFn (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero, hchar_even] at hcomp
      rw [← hcomp]; ring
    linarith
  set a : ℝ := 1 / L
  set b : ℝ := 1 / (100 * Real.log L + 1)
  have hlogL_pos : 0 < 100 * Real.log L + 1 := by linarith [le_max_left 1000 (Real.log Y₀ + 1)]
  have ha_pos : 0 < a := div_pos zero_lt_one hLpos
  have hab : a ≤ b := div_le_div_of_nonneg_left zero_le_one hlogL_pos hL_ge
  have hb_le : b ≤ 1 := div_le_one_of_le₀ (by linarith [le_max_left 1000 (Real.log Y₀ + 1)]) hlogL_pos.le
  have hsplit01 : ∫ t in (0 : ℝ)..1, charFn t =
      (∫ t in (0 : ℝ)..a, charFn t) + (∫ t in a..b, charFn t) + (∫ t in b..1, charFn t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hchar_cont.intervalIntegrable 0 a) (hchar_cont.intervalIntegrable a b),
      intervalIntegral.integral_add_adjacent_intervals
        (hchar_cont.intervalIntegrable 0 b) (hchar_cont.intervalIntegrable b 1)]
  have hint_0a : ∫ t in (0 : ℝ)..a, charFn t ≤ S / L := by
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) a, charFn t ≤ S := fun t _ => by
      refine (char_fn_prod_le_exp Q hQ_pos t).trans ?_
      have hexp_le : Real.exp (-(8 / 5) * ∑ p ∈ Q,
          (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hsn : 0 ≤ ∑ p ∈ Q, (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) :=
          Finset.sum_nonneg fun p _ => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)
        linarith
      nlinarith
    calc ∫ t in (0 : ℝ)..a, charFn t
        ≤ ∫ _t in (0 : ℝ)..a, S :=
          intervalIntegral.integral_mono_on ha_pos.le (hchar_cont.intervalIntegrable 0 a)
            intervalIntegrable_const hle
      _ = a * S := by simp [intervalIntegral.integral_const]
      _ = S / L := by dsimp only [a]; ring
  have hint_ab : ∫ t in a..b, charFn t ≤ 10 * Real.exp (32 / 5) * S / L := by
    have hpt : ∀ t ∈ Set.Icc a b,
        charFn t ≤ S * Real.exp (32 / 5) * L ^ (-(11 / 10 : ℝ)) * t ^ (-(11 / 10 : ℝ)) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have ht_hi : t ≤ 1 := ht.2.trans hb_le
      have hmax : max (100 * Real.log L + 1) (1 / t) = 1 / t := by
        refine max_eq_right ?_
        have h1 : t ≤ 1 / (100 * Real.log L + 1) := ht.2
        rw [le_div_iff₀ ht_pos]
        have := (le_div_iff₀ hlogL_pos).mp h1
        linarith
      have hlb := prime_cos_sum_lower_bound Y₀ hY₀_ge hY₀ hL_log hL_ge ht.1 ht_hi hQ
      have hdiv_inv : L / (1 / t) = L * t := by field_simp [ht_pos.ne']
      rw [hmax, hdiv_inv] at hlb
      have hexp : Real.exp (-(8 / 5) * ∑ p ∈ Q,
          (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4)) ≤
          Real.exp (32 / 5) * (L ^ (-(11 / 10 : ℝ)) * t ^ (-(11 / 10 : ℝ))) := by
        have h1 : -(8 / 5 : ℝ) * ∑ p ∈ Q,
            (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) ≤
            32 / 5 + (-(11 / 10 : ℝ)) * Real.log (L * t) := by linarith
        calc Real.exp (-(8 / 5) * ∑ p ∈ Q,
              (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4))
            ≤ Real.exp (32 / 5 + (-(11 / 10 : ℝ)) * Real.log (L * t)) := Real.exp_le_exp.mpr h1
          _ = Real.exp (32 / 5) * Real.exp (Real.log (L * t) * (-(11 / 10 : ℝ))) := by
              rw [Real.exp_add, mul_comm (-(11 / 10 : ℝ))]
          _ = Real.exp (32 / 5) * (L * t) ^ (-(11 / 10 : ℝ)) := by
              rw [Real.rpow_def_of_pos (mul_pos hLpos ht_pos)]
          _ = Real.exp (32 / 5) * (L ^ (-(11 / 10 : ℝ)) * t ^ (-(11 / 10 : ℝ))) := by
              rw [Real.mul_rpow hLpos.le ht_pos.le]
      calc charFn t
          ≤ S * Real.exp (-(8 / 5) * ∑ p ∈ Q,
              (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4)) := char_fn_prod_le_exp Q hQ_pos t
        _ ≤ S * (Real.exp (32 / 5) * (L ^ (-(11 / 10 : ℝ)) * t ^ (-(11 / 10 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexp hS_nn
        _ = S * Real.exp (32 / 5) * L ^ (-(11 / 10 : ℝ)) * t ^ (-(11 / 10 : ℝ)) := by ring
    have h0not : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab, Set.mem_Icc]
      rintro ⟨h0, _⟩; linarith
    have hint_rpow : IntervalIntegrable (fun t : ℝ => t ^ (-(11 / 10 : ℝ))) MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      refine fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl ?_)).continuousWithinAt
      linarith [ht.1]
    have hrpow_eval : ∫ t in a..b, t ^ (-(11 / 10 : ℝ)) ≤ 10 * L ^ (1 / 10 : ℝ) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, h0not⟩)]
      have hsub : (-(11 / 10 : ℝ)) + 1 = -(1 / 10 : ℝ) := by norm_num
      rw [hsub]
      have hb_nn : 0 ≤ b ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg (lt_of_lt_of_le ha_pos hab).le _
      have ha_eq : a ^ (-(1 / 10 : ℝ)) = L ^ (1 / 10 : ℝ) := by
        dsimp only [a]
        rw [one_div, Real.inv_rpow hLpos.le, ← Real.rpow_neg hLpos.le]; norm_num
      rw [ha_eq]
      have hdiv : (b ^ (-(1 / 10 : ℝ)) - L ^ (1 / 10 : ℝ)) / (-(1 / 10 : ℝ)) =
          10 * (L ^ (1 / 10 : ℝ) - b ^ (-(1 / 10 : ℝ))) := by ring
      rw [hdiv]; linarith
    calc ∫ t in a..b, charFn t
        ≤ ∫ t in a..b, S * Real.exp (32 / 5) * L ^ (-(11 / 10 : ℝ)) * t ^ (-(11 / 10 : ℝ)) :=
          intervalIntegral.integral_mono_on hab (hchar_cont.intervalIntegrable a b)
            (hint_rpow.const_mul _) hpt
      _ = S * Real.exp (32 / 5) * L ^ (-(11 / 10 : ℝ)) * ∫ t in a..b, t ^ (-(11 / 10 : ℝ)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ S * Real.exp (32 / 5) * L ^ (-(11 / 10 : ℝ)) * (10 * L ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_eval (by positivity)
      _ = 10 * Real.exp (32 / 5) * S * (L ^ (-(11 / 10 : ℝ)) * L ^ (1 / 10 : ℝ)) := by ring
      _ = 10 * Real.exp (32 / 5) * S / L := by
          rw [← Real.rpow_add hLpos]
          have : (-(11 / 10 : ℝ)) + 1 / 10 = -1 := by norm_num
          rw [this, Real.rpow_neg_one]; ring
  have hint_b1 : ∫ t in b..1, charFn t ≤ Real.exp (32 / 5) * S / L := by
    have hpt : ∀ t ∈ Set.Icc b 1, charFn t ≤ Real.exp (32 / 5) * S / L := by
      intro t ht
      have ht_lo : 1 / L ≤ t := hab.trans ht.1
      have ht_pos : 0 < t := lt_of_lt_of_le (div_pos zero_lt_one hLpos) ht_lo
      have hmax : max (100 * Real.log L + 1) (1 / t) = 100 * Real.log L + 1 := by
        refine max_eq_left ?_
        have h1 : 1 / (100 * Real.log L + 1) ≤ t := ht.1
        rw [div_le_iff₀ ht_pos]
        have := (div_le_iff₀ hlogL_pos).mp h1
        linarith
      have hlb := prime_cos_sum_lower_bound Y₀ hY₀_ge hY₀ hL_log hL_ge ht_lo ht.2 hQ
      rw [hmax] at hlb
      have hexp : Real.exp (-(8 / 5) * ∑ p ∈ Q,
          (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4)) ≤
          Real.exp (32 / 5) / L := by
        have h1 : -(8 / 5 : ℝ) * ∑ p ∈ Q,
            (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4) ≤
            32 / 5 + (-(11 / 10 : ℝ)) * Real.log (L / (100 * Real.log L + 1)) := by linarith
        have hrat_pos : 0 < L / (100 * Real.log L + 1) := div_pos hLpos hlogL_pos
        have hrpow_le : (L / (100 * Real.log L + 1)) ^ (-(11 / 10 : ℝ)) ≤ L⁻¹ := by
          rw [Real.div_rpow hLpos.le hlogL_pos.le, Real.rpow_neg hLpos.le,
            Real.rpow_neg hlogL_pos.le, inv_div_inv]
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hLpos _), ← Real.rpow_neg_one,
            ← Real.rpow_add hLpos]
          have hsub : (-1 : ℝ) + 11 / 10 = 1 / 10 := by norm_num
          rw [hsub]
          exact hpoly
        calc Real.exp (-(8 / 5) * ∑ p ∈ Q,
              (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4))
            ≤ Real.exp (32 / 5 + (-(11 / 10 : ℝ)) * Real.log (L / (100 * Real.log L + 1))) :=
              Real.exp_le_exp.mpr h1
          _ = Real.exp (32 / 5) *
                Real.exp (Real.log (L / (100 * Real.log L + 1)) * (-(11 / 10 : ℝ))) := by
              rw [Real.exp_add, mul_comm (-(11 / 10 : ℝ))]
          _ = Real.exp (32 / 5) * (L / (100 * Real.log L + 1)) ^ (-(11 / 10 : ℝ)) := by
              rw [Real.rpow_def_of_pos hrat_pos]
          _ ≤ Real.exp (32 / 5) * L⁻¹ :=
              mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
          _ = Real.exp (32 / 5) / L := by ring
      calc charFn t
          ≤ S * Real.exp (-(8 / 5) * ∑ p ∈ Q,
              (1 - Real.cos (t * Real.log (p : ℝ))) / ((p : ℝ) + 4)) := char_fn_prod_le_exp Q hQ_pos t
        _ ≤ S * (Real.exp (32 / 5) / L) := mul_le_mul_of_nonneg_left hexp hS_nn
        _ = Real.exp (32 / 5) * S / L := by ring
    calc ∫ t in b..1, charFn t
        ≤ ∫ _t in b..1, Real.exp (32 / 5) * S / L :=
          intervalIntegral.integral_mono_on hb_le (hchar_cont.intervalIntegrable b 1)
            intervalIntegrable_const hpt
      _ = (1 - b) * (Real.exp (32 / 5) * S / L) := by simp [intervalIntegral.integral_const]; ring
      _ ≤ 1 * (Real.exp (32 / 5) * S / L) :=
          mul_le_mul_of_nonneg_right (by linarith [div_pos zero_lt_one hlogL_pos]) (by positivity)
      _ = Real.exp (32 / 5) * S / L := one_mul _
  have h01 : ∫ t in (0 : ℝ)..1, charFn t ≤ (1 + 11 * Real.exp (32 / 5)) * S / L := by
    rw [hsplit01]
    have : S / L + 10 * Real.exp (32 / 5) * S / L + Real.exp (32 / 5) * S / L =
        (1 + 11 * Real.exp (32 / 5)) * S / L := by ring
    linarith
  have htot : (∑ q₁ ∈ Q.powerset, ∑ q₂ ∈ Q.powerset,
      if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
        pairWeight Q q₁ q₂ else 0) ≤
      4 * (1 + 11 * Real.exp (32 / 5)) * S / L := by
    have := hstep1.trans hstep2
    have hmul : 4 * ∫ t in (0 : ℝ)..1, charFn t ≤
        4 * ((1 + 11 * Real.exp (32 / 5)) * S / L) := by linarith
    have heq : 4 * ((1 + 11 * Real.exp (32 / 5)) * S / L) =
        4 * (1 + 11 * Real.exp (32 / 5)) * S / L := by ring
    linarith
  simpa [pairWeight, S] using htot

end EpsOai007DeletedEnvelope
