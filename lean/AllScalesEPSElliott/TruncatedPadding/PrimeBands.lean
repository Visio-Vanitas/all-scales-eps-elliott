import AllScalesEPSElliott.HighFrequency.CorrelationScales

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real Finset
noncomputable section

/-- The logarithmic upper endpoint after i bands. -/
def primeBandEdge (L W : ℝ) (i : ℕ) : ℝ :=
  exp ((199/200)*log L + 6*W*i)

def centeredPrimeBand (L W : ℝ) (l i : ℕ) : Finset ℕ :=
  (primesTo (exp L)).filter fun p =>
    p%5=1 ∧ primeBandEdge L W i ≤ log p ∧ log p < primeBandEdge L W (i+1) ∧ ¬p ∣ l

theorem last_primeBandEdge_le {L W : ℝ} (hL : 1 ≤ L) (hW : 0 < W) :
    primeBandEdge L W (bandCount L W) ≤ L := by
  have hf := Nat.floor_le (div_nonneg (log_nonneg hL) (show 0 ≤ 1200*W by positivity))
  have hj := (le_div_iff₀ (show 0 < 1200*W by positivity)).mp hf
  change (bandCount L W:ℝ) * (1200*W) ≤ log L at hj
  apply (le_log_iff_exp_le (zero_lt_one.trans_le hL)).mp
  linarith only [hj]

private theorem edge_sum_le {L W : ℝ} (hW : 1 ≤ W) (n : ℕ) :
    (∑ i ∈ range n, primeBandEdge L W (i+1)) ≤ 2 * primeBandEdge L W n := by
  have hg : 2 ≤ exp (6*W) := by linarith [add_one_le_exp (6*W)]
  induction n with
  | zero => simp [primeBandEdge, (exp_pos _).le]
  | succ n ih =>
    rw [sum_range_succ]
    have he : primeBandEdge L W (n+1) = primeBandEdge L W n * exp (6*W) := by
      rw [primeBandEdge, primeBandEdge, ← exp_add]
      push_cast
      congr 1
      ring
    rw [he]
    have h := mul_le_mul_of_nonneg_left hg (exp_nonneg ((199/200)*log L+6*W*n))
    change primeBandEdge L W n * 2 ≤ primeBandEdge L W n * exp (6*W) at h
    linarith only [ih,h]

/-- The logarithmic size restriction used by mass retention for the actual
geometrically spaced prime supplies. -/
theorem centered_label_log_le {L W : ℝ} (hL : 1 ≤ L) (hW : 1 ≤ W) (l : ℕ)
    (p : ℕ → ℕ) (hp : ∀ i < bandCount L W, p i ∈ centeredPrimeBand L W l i) :
    log ((∏ i ∈ range (bandCount L W), p i : ℕ) : ℝ) ≤ 2*L := by
  push_cast
  rw [Real.log_prod]
  · calc
      _ ≤ ∑ i ∈ range (bandCount L W), primeBandEdge L W (i+1) :=
        sum_le_sum fun i hi => (mem_filter.mp (hp i (mem_range.mp hi))).2.2.2.1.le
      _ ≤ 2 * primeBandEdge L W (bandCount L W) := edge_sum_le hW _
      _ ≤ 2*L := by gcongr; exact last_primeBandEdge_le hL (zero_lt_one.trans_le hW)
  · intro i hi
    exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp (hp i (mem_range.mp hi))).1).ne_zero

theorem centeredPrimeBand_disjoint {L W : ℝ} (hW : 0 ≤ W) (l : ℕ) {i j : ℕ} (hij : i < j) :
    Disjoint (centeredPrimeBand L W l i) (centeredPrimeBand L W l j) := by
  apply disjoint_left.mpr
  intro p hpi hpj
  have hlo := (mem_filter.mp hpj).2.2.1
  have hhi := (mem_filter.mp hpi).2.2.2.1
  have hm : primeBandEdge L W (i+1) ≤ primeBandEdge L W j := by
    unfold primeBandEdge
    gcongr
    exact_mod_cast hij
  exact (not_lt_of_ge (hm.trans hlo)) hhi

end
end AllScalesEPSElliott
