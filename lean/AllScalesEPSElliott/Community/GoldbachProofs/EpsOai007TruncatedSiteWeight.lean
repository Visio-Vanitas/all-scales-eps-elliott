import Mathlib

set_option Elab.async false

/-!
Vendored from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0 License)
Upstream path: `lean/Conjectures/Erdos/EpsOai007TruncatedSiteWeight.lean`
Upstream commit: `22b6047970b32bf741b4381b3250bb02f847ca40`
-/

namespace Conjectures.Erdos.TSWAux

theorem e_bound (Q : Finset ℕ) (D : ℕ) :
    ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D), (4 : ℝ) ^ R.card ≤
      (4 * (Q.card : ℝ) + 4) ^ D * Real.exp 1 := by
  set y : ℝ := 4 * (Q.card : ℝ) + 4 with hy
  have hy4 : 4 ≤ y := by
    have : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
    linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have step1 : ∀ R ∈ Q.powerset.filter (fun R => R.card ≤ D),
      (4 : ℝ) ^ R.card ≤ y ^ D * (4 / y) ^ R.card := by
    intro R hR
    have h := (Finset.mem_filter.mp hR).2
    have e : y ^ D = y ^ (D - R.card) * y ^ R.card := by
      rw [← pow_add, Nat.sub_add_cancel h]
    calc (4 : ℝ) ^ R.card = 1 * 4 ^ R.card := (one_mul _).symm
      _ ≤ y ^ (D - R.card) * 4 ^ R.card :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ hy1) (by positivity)
      _ = y ^ D * (4 / y) ^ R.card := by
          rw [div_pow, e]
          field_simp
  have step2 : ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D), y ^ D * (4 / y) ^ R.card ≤
      ∑ R ∈ Q.powerset, y ^ D * (4 / y) ^ R.card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  have step3 : ∑ R ∈ Q.powerset, y ^ D * (4 / y) ^ R.card = y ^ D * (4 / y + 1) ^ Q.card := by
    rw [← Finset.mul_sum, ← Finset.sum_pow_mul_eq_add_pow]
    congr 1
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [one_pow, mul_one]
  have step4 : (4 / y + 1) ^ Q.card ≤ Real.exp 1 := by
    calc (4 / y + 1) ^ Q.card ≤ (Real.exp (4 / y)) ^ Q.card :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp ((Q.card : ℝ) * (4 / y)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [← mul_div_assoc, div_le_one hy0]
          linarith
  calc ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D), (4 : ℝ) ^ R.card
      ≤ ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D), y ^ D * (4 / y) ^ R.card :=
        Finset.sum_le_sum step1
    _ ≤ y ^ D * (4 / y + 1) ^ Q.card := step2.trans (le_of_eq step3)
    _ ≤ y ^ D * Real.exp 1 :=
        mul_le_mul_of_nonneg_left step4 (by positivity)

theorem analytic (L A : ℝ) (c D : ℕ) (hL : 2000 ≤ L) (hA : 1000 ≤ A)
    (hc : (c : ℝ) ≤ Real.exp L + 1) (hD : (D : ℝ) ≤ 400 * Real.log L) :
    (4 * (c : ℝ) + 4) ^ D * Real.exp 1 ≤ Real.exp (L ^ A) - 1 := by
  have hL0 : (0 : ℝ) < L := by linarith
  have heL : L + 1 ≤ Real.exp L := Real.add_one_le_exp L
  have h1 : 4 * (c : ℝ) + 4 ≤ Real.exp (2 * L) := by
    have e : Real.exp (2 * L) = Real.exp L * Real.exp L := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    have hE : (2001 : ℝ) ≤ Real.exp L := by linarith
    have hm := mul_le_mul_of_nonneg_right hE (Real.exp_pos L).le
    linarith
  have hc0 : (0 : ℝ) ≤ 4 * (c : ℝ) + 4 := by positivity
  have h2 : (4 * (c : ℝ) + 4) ^ D ≤ Real.exp (2 * L) ^ D := pow_le_pow_left₀ hc0 h1 D
  rw [← Real.exp_nat_mul] at h2
  have hlog : Real.log L ≤ L := by
    have := Real.log_le_sub_one_of_pos hL0
    linarith
  have h3 : (D : ℝ) * (2 * L) ≤ 800 * L ^ 2 := by
    have hDL : (D : ℝ) ≤ 400 * L := by linarith
    have hm := mul_le_mul_of_nonneg_right hDL (by linarith : (0 : ℝ) ≤ 2 * L)
    nlinarith
  have h4 : L ^ (3 : ℕ) ≤ L ^ A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hsq : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
  have h5 : 800 * L ^ 2 + 1 ≤ L ^ A - 1 := by
    have hm := mul_le_mul_of_nonneg_right hL hsq
    have e3 : L ^ (3 : ℕ) = L * L ^ 2 := by ring
    have hL2 : (4000000 : ℝ) ≤ L ^ 2 := by nlinarith
    linarith
  have h6 : Real.exp (L ^ A - 1) * 2 ≤ Real.exp (L ^ A) := by
    have e : Real.exp (L ^ A) = Real.exp (L ^ A - 1) * Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    exact mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
  have h7 : 1 ≤ Real.exp (L ^ A - 1) := Real.one_le_exp (by linarith)
  calc (4 * (c : ℝ) + 4) ^ D * Real.exp 1 ≤ Real.exp (D * (2 * L)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
    _ = Real.exp (D * (2 * L) + 1) := by rw [Real.exp_add]
    _ ≤ Real.exp (L ^ A - 1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (L ^ A) - 1 := by linarith

theorem filter_mem {α : Type*} {s : Finset α} {P : α → Prop} (inst : DecidablePred P) {p : α}
    (h : p ∈ @Finset.filter α P inst s) : p ∈ s ∧ P p :=
  Finset.mem_filter.mp h

theorem count_le (N a m : ℕ) (hm : 0 < m) :
    (((Finset.range N).filter (fun t => m ∣ t + a + 1)).card : ℝ) ≤ (N : ℝ) / m + 1 := by
  set c := ((Finset.range N).filter (fun t => m ∣ t + a + 1)).card with hc
  have h1 : ((Finset.range (a + N)).filter (fun e => m ∣ e + 1)).card =
      ((Finset.range a).filter (fun e => m ∣ e + 1)).card + c := by
    rw [hc]
    simp only [Finset.card_filter]
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [show a + t + 1 = t + a + 1 by omega]
  rw [Nat.card_multiples, Nat.card_multiples] at h1
  have h2 : (a + N) / m * m ≤ a + N := Nat.div_mul_le_self _ _
  have h3 : a < a / m * m + m := Nat.lt_div_mul_add hm
  rw [h1, Nat.add_mul] at h2
  have h4 : c * m ≤ N + m := by omega
  have h5 : (c : ℝ) * m ≤ N + m := by exact_mod_cast h4
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_add_one hm'.ne', le_div_iff₀ hm']
  exact h5

theorem pointwise (Q Qn : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (n D : ℕ) (hsub : Qn ⊆ Q)
    (hdvd : ∀ p ∈ Qn, p ∣ n) (hd : Qn.card ≤ D) :
    (5 : ℝ) ^ Qn.card ≤ ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D),
      if (∏ p ∈ R, p) ∣ n then (4 : ℝ) ^ R.card else 0 := by
  have h5 : (5 : ℝ) ^ Qn.card = ∑ R ∈ Qn.powerset, (4 : ℝ) ^ R.card := by
    have := Finset.sum_pow_mul_eq_add_pow (4 : ℝ) 1 Qn
    simp only [one_pow, mul_one] at this
    rw [this]
    norm_num
  rw [h5, ← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro R hR
    rw [Finset.mem_powerset] at hR
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨hR.trans hsub, (Finset.card_le_card hR).trans hd⟩, ?_⟩
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hQ p (hsub (hR hp))).prime
    · intro p hp
      exact hdvd p (hR hp)
  · intro R _ _
    positivity

theorem main_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (D N a : ℕ) (g : ℕ → ℝ)
    (hg : ∀ t, g t ≤ ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D),
      if (∏ p ∈ R, p) ∣ t + a + 1 then (4 : ℝ) ^ R.card else 0) :
    ∑ t ∈ Finset.range N, g t ≤
      (N : ℝ) * ∏ p ∈ Q, (1 + 4 / (p : ℝ)) +
        ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D), (4 : ℝ) ^ R.card := by
  calc ∑ t ∈ Finset.range N, g t
      ≤ ∑ t ∈ Finset.range N, ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D),
          (if (∏ p ∈ R, p) ∣ t + a + 1 then (4 : ℝ) ^ R.card else 0) :=
        Finset.sum_le_sum (fun t _ => hg t)
    _ = ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D),
          (((Finset.range N).filter (fun t => (∏ p ∈ R, p) ∣ t + a + 1)).card : ℝ) *
            (4 : ℝ) ^ R.card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun R _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D),
          ((N : ℝ) * ∏ p ∈ R, (4 / (p : ℝ)) + (4 : ℝ) ^ R.card) := by
        refine Finset.sum_le_sum (fun R hR => ?_)
        have hRQ : R ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
        have hpos : 0 < ∏ p ∈ R, p := Finset.prod_pos (fun p hp => (hQ p (hRQ hp)).pos)
        have hc := count_le N a (∏ p ∈ R, p) hpos
        have he : ∏ p ∈ R, (4 / (p : ℝ)) = (4 : ℝ) ^ R.card / ((∏ p ∈ R, p : ℕ) : ℝ) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
        rw [he]
        have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ R.card := by positivity
        calc _ ≤ ((N : ℝ) / ((∏ p ∈ R, p : ℕ) : ℝ) + 1) * (4 : ℝ) ^ R.card :=
              mul_le_mul_of_nonneg_right hc h4
          _ = _ := by ring
    _ = (N : ℝ) * ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D), ∏ p ∈ R, (4 / (p : ℝ)) +
          ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D), (4 : ℝ) ^ R.card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        calc ∑ R ∈ Q.powerset.filter (fun R => R.card ≤ D), ∏ p ∈ R, (4 / (p : ℝ))
            ≤ ∑ R ∈ Q.powerset, ∏ p ∈ R, (4 / (p : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun R _ _ => Finset.prod_nonneg (fun p _ => by positivity))
          _ = ∏ p ∈ Q, (4 / (p : ℝ) + 1) := by
              rw [Finset.prod_add (fun p : ℕ => 4 / (p : ℝ)) (fun _ => (1 : ℝ)) Q]
              refine Finset.sum_congr rfl (fun R _ => ?_)
              simp only [Finset.prod_const_one, mul_one]
          _ = ∏ p ∈ Q, (1 + 4 / (p : ℝ)) := Finset.prod_congr rfl (fun p _ => add_comm _ _)

end Conjectures.Erdos.TSWAux

open Conjectures.Erdos.TSWAux in
theorem Conjectures.Erdos.EpsOai007TruncatedSiteWeight : (letI := Classical.propDecidable;
∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A →
  Filter.Eventually (fun L : ℝ =>
    let Q : Finset ℕ := (Nat.primesLE ⌊Real.exp L⌋₊).filter
      (fun p : ℕ => L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1)
    let S : ℝ := Finset.prod Q (fun p : ℕ => 1 + 4 / (p : ℝ))
    ∀ (N a : ℕ), Real.exp (L ^ A) - 1 ≤ (N : ℝ) →
      (Finset.sum (Finset.range N) (fun t : ℕ =>
        let deg : ℕ := (Q.filter (fun p : ℕ => (p : ℤ) ∣ ((t + a + 1 : ℕ) : ℤ))).card
        if (deg : ℝ) ≤ 400 * Real.log L then (5 : ℝ) ^ deg else 0)) ≤ 2 * (N : ℝ) * S)
    Filter.atTop) := by
  refine ⟨1, one_pos, fun A hA _ => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2000 : ℝ)] with L hL
  intro Q S N a hN
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.mp (filter_mem _ hp).1).2
  have hcard : (Q.card : ℝ) ≤ Real.exp L + 1 := by
    have h1 : Q.card ≤ ⌊Real.exp L⌋₊ + 1 := by
      calc Q.card ≤ (Finset.range (⌊Real.exp L⌋₊ + 1)).card := by
            apply Finset.card_le_card
            intro p hp
            have := (Nat.mem_primesLE.mp (filter_mem _ hp).1).1
            rw [Finset.mem_range]
            omega
        _ = _ := Finset.card_range _
    have h2 : (⌊Real.exp L⌋₊ : ℝ) ≤ Real.exp L := Nat.floor_le (Real.exp_pos L).le
    have h3 : (Q.card : ℝ) ≤ ((⌊Real.exp L⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hD : ((⌊400 * Real.log L⌋₊ : ℕ) : ℝ) ≤ 400 * Real.log L := Nat.floor_le (by positivity)
  have hS : 1 ≤ S := by
    show (1 : ℝ) ≤ ∏ p ∈ Q, (1 + 4 / (p : ℝ))
    exact Finset.one_le_prod₀ (fun p _ => by
      have : (0 : ℝ) ≤ 4 / (p : ℝ) := by positivity
      linarith)
  have hE := e_bound Q ⌊400 * Real.log L⌋₊
  have han := analytic L A Q.card ⌊400 * Real.log L⌋₊ hL hA hcard hD
  have hNS : (N : ℝ) ≤ N * S := le_mul_of_one_le_right (Nat.cast_nonneg _) hS
  refine (main_bound Q hQ ⌊400 * Real.log L⌋₊ N a _ (fun t => ?_)).trans ?_
  · dsimp only
    split_ifs with h
    · exact pointwise Q _ hQ (t + a + 1) _ (fun p hp => (filter_mem _ hp).1)
        (fun p hp => Int.natCast_dvd_natCast.mp (filter_mem _ hp).2) (Nat.le_floor h)
    · exact Finset.sum_nonneg (fun R _ => by positivity)
  · change (N : ℝ) * S + _ ≤ 2 * (N : ℝ) * S
    linarith
