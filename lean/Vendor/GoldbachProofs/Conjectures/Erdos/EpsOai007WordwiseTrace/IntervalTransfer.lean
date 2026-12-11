import Conjectures.Erdos.EpsOai007WordwiseTrace.ModelTrace

namespace EpsOai007Trace.Graph

open Finset Filter DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical

noncomputable section

variable {G : Graph} {A W : ℝ} (H : G.Admissible A W)

theorem eventually_affineComparison :
    ∃ C : ℕ, 1000 ≤ C ∧ ∀ W : ℝ, 10 ≤ W → ∀ᶠ L : ℝ in atTop, ∀ (G : Graph) (A : ℝ)
      (H : G.Admissible A W), G.L = L → ∀ j ∈ G.bins,
      ∀ (fwd : Fin (2 * ⌊G.L⌋₊) → Bool) (w : G.ColumnAssignment (2 * ⌊G.L⌋₊)),
      (∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ G.binPairs j) →
      wordDisplacement 1 (w.walk fwd) = 0 →
      ∀ a N : ℕ, Real.exp (G.L ^ C / 2) ≤ (N : ℝ) →
      |uniformAverage (fun u : Fin N => scalarWalkProduct 1 (G.modelWeight j 1)
        (a + G.l * u.val) (w.walk fwd)) - H.modelMean j (w.walk fwd)| ≤ Real.exp (-(G.L ^ 9)) := by
  obtain ⟨C, hC, hcomp⟩ := bravermanDepth22Input.eventually_actual_affine_word_comparison
  refine ⟨C, hC, ?_⟩
  intro W hW
  filter_upwards [hcomp, eventually_ge_atTop (4800 : ℝ)] with L hcomp hL
  intro G A H hEq j hj fwd w hpair hclosed a N hN
  subst L
  let S := H.modelFamily j
  let B := ⌊Real.exp G.L⌋₊
  have hB : ∀ p ∈ S.P ∪ S.Q, p ≤ B := fun _ hp => H.prime_le_floor hp
  have hpool : (S.P ∪ S.Q).Nonempty := by
    by_contra hn
    have hp : G.P = ∅ := not_nonempty_iff_eq_empty.mp fun h => hn (h.mono subset_union_left)
    have he := H.P_mass_pos (by linarith : 1 ≤ W)
    simp [hp] at he
    linarith
  have hs : (⌊G.L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ G.L := by
    apply (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le H.L_ge (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hJ := H.J_le_log hW
  have hJ' : (G.J : ℝ) ≤ G.L / 2 := by
    have hl := (le_div_iff₀ (by positivity : 0 < 1200 * W)).mp H.J_le
    have hlog := Real.log_le_sub_one_of_pos (show 0 < G.L by linarith)
    nlinarith [mul_nonneg (show 0 ≤ (G.J : ℝ) by positivity) (show 0 ≤ 1200 * W - 2 by linarith)]
  have hlogsmall : Real.log G.L ≤ G.L / 4 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < G.L / 8 by positivity)
    rw [Real.log_div (by linarith : G.L ≠ 0) (by norm_num : (8 : ℝ) ≠ 0)] at h
    have h8 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    linarith
  have hJM : ((G.J + ⌊100 * Real.log G.L⌋₊ : ℕ) : ℝ) ≤ G.L ^ 2 := by
    have hm := Nat.floor_le (show 0 ≤ 100 * Real.log G.L by positivity [Real.log_nonneg H.L_ge])
    push_cast
    nlinarith
  have hk : (⌊G.L⌋₊ : ℝ) ≤ G.L := Nat.floor_le (by linarith)
  have hkpos : 1 ≤ ⌊G.L⌋₊ := Nat.le_floor (by exact_mod_cast H.L_ge)
  have hRL : ((2 * ⌊G.L⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * G.L := by push_cast; linarith
  have hRJ : ((2 * ⌊G.L⌋₊ * G.J : ℕ) : ℝ) ≤ G.L ^ 2 := by
    push_cast
    nlinarith [mul_le_mul hk hJ' (Nat.cast_nonneg _) (by linarith : 0 ≤ G.L)]
  have hl (p : ℕ) (hp : p ∈ S.P ∪ S.Q) : G.l.Coprime p := by
    change p ∈ G.P ∪ G.Q at hp
    exact ((Nat.coprime_mul_iff_right.mp (H.coprime p (by simpa only [union_comm] using hp))).1).symm
  exact hcomp 1 G.J ⌊100 * Real.log G.L⌋₊ (2 * ⌊G.L⌋₊) ⌊G.L ^ (1 / 10 : ℝ)⌋₊
    B S hB hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM (H.card_binPairs hj)
    (by omega) hRL hRJ G.paddings (fun _ hp => hp) G.bands w.1 fwd (fun i => (w.2 i).val)
    (fun _ _ hp => H.band_prime hp) (fun i i' hne => H.disjoint i i' hne.symm)
    (fun i => (mem_filter.mp (hpair i)).2.1) (actualColumnLabel S band_subset_P w.1)
    (fun _ _ => rfl) hclosed (G.eligible j) G.K a G.l N hl hN

include H in
theorem Admissible.progressions_long (hL : 10 ≤ G.L) {C : ℕ} (hC : 1000 ≤ C)
    (hCA : (C : ℝ) ≤ A) (j r : ℕ) (hr : r < G.h * G.l) :
    Real.exp (G.L ^ C / 2) ≤ (progressionCount ⌊G.T j⌋₊ (G.h * G.l) r : ℝ) := by
  let m := G.h * G.l
  let N := ⌊G.T j⌋₊
  let U := G.L ^ C / 2
  have hL0 : 0 ≤ G.L := by linarith
  have hMpos : 0 < m := Nat.mul_pos H.h_pos H.l_pos
  have hM0 : (0 : ℝ) < m := by exact_mod_cast hMpos
  have hhexp : (G.h : ℝ) ≤ Real.exp G.L := H.h_le.trans (calc
    _ ≤ G.L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le H.L_ge (by norm_num)
    _ = G.L := Real.rpow_one _
    _ ≤ Real.exp G.L := by linarith [Real.add_one_le_exp G.L])
  have hM : (m : ℝ) ≤ Real.exp (2 * G.L) := by
    change ((G.h * G.l : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul hhexp H.l_le (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hU : G.L ^ 2 ≤ G.L ^ C := pow_le_pow_right₀ H.L_ge (by omega)
  have hXL : Real.exp (G.L ^ (C : ℝ)) ≤ G.T j := by
    apply (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le H.L_ge hCA)).trans
    apply H.X_ge.trans
    apply le_mul_of_one_le_right ((Real.exp_pos _).le.trans H.X_ge)
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg j) (Real.exp_pos _).le)
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp (x : ℝ) (hx : 0 ≤ x) : Real.exp x + 1 ≤ Real.exp (x + 1) := by
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le, Real.one_le_exp hx]
  have hh : (m : ℝ) * (Real.exp U + 1) + 1 ≤ G.T j := calc
    _ ≤ Real.exp (2 * G.L) * Real.exp (U + 1) + 1 := by
      simpa only [add_comm] using add_le_add_right (mul_le_mul hM (hp _ hU0) (by positivity) (Real.exp_pos _).le) 1
    _ = Real.exp (2 * G.L + (U + 1)) + 1 := by rw [← Real.exp_add]
    _ ≤ Real.exp ((2 * G.L + (U + 1)) + 1) := hp _ (by linarith)
    _ ≤ Real.exp (G.L ^ (C : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [Real.rpow_natCast]
      dsimp [U]
      nlinarith
    _ ≤ _ := hXL
  have hf := Nat.lt_floor_add_one (G.T j)
  have hn : (m : ℝ) * (Real.exp U + 1) ≤ (N : ℝ) := by
    dsimp [N]
    linarith
  have hdiv : (N : ℝ) < (m : ℝ) * (N / m : ℕ) + (m : ℝ) := by
    have he := Nat.div_add_mod N m
    have hm := Nat.mod_lt N hMpos
    exact_mod_cast (show N < m * (N / m) + m by omega)
  have hfinal : Real.exp U ≤ (N / m : ℕ) := by
    apply (mul_le_mul_iff_right₀ hM0).mp
    nlinarith
  exact hfinal.trans (by exact_mod_cast le_progressionCount (N := N) hr)

end

end EpsOai007Trace.Graph
