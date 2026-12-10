import AllScalesEPSElliott.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Real
noncomputable section

def dyadicPoint (X : ℝ) (k : ℕ) : ℝ := X / 2^k

private theorem twice_point (X : ℝ) (k : ℕ) : 2 * dyadicPoint X (k+1) = dyadicPoint X k := by
  unfold dyadicPoint
  rw [pow_succ]
  field_simp

theorem dyadic_stopping_point {X : ℝ} (hX : 1 ≤ X) :
    ∃ K : ℕ, √X / 2 ≤ dyadicPoint X K ∧ dyadicPoint X K ≤ √X := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (Real.one_le_sqrt.mpr hX) (by norm_num : (1:ℝ) < 2)
  have hp : 0 < (2:ℝ)^(n+1) := by positivity
  have hs : (√X)^2 = X := Real.sq_sqrt (by linarith)
  refine ⟨n+1, ?_, ?_⟩
  · rw [dyadicPoint, le_div_iff₀ hp, pow_succ]
    nlinarith only [hs, mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg X)]
  · rw [dyadicPoint, div_le_iff₀ hp]
    nlinarith only [hs, mul_le_mul_of_nonneg_left hn'.le (Real.sqrt_nonneg X)]

theorem dyadic_telescope (F : ℝ → ℝ) (X : ℝ) (K : ℕ) :
    F X - F (dyadicPoint X K) =
      ∑ k ∈ range K, (F (2*dyadicPoint X (k+1)) - F (dyadicPoint X (k+1))) := by
  induction K with
  | zero => simp [dyadicPoint]
  | succ k ih =>
    rw [sum_range_succ, ← ih, twice_point]
    ring

/-- Freeze the density at X. The stopped piece has length at most sqrt X, and
all tested dyadic starting points lie in the stated closed range. -/
theorem dyadic_to_prefix {X M E : ℝ} (hX : 1 ≤ X) (hE : 0 ≤ E) (F : ℝ → ℝ)
    (hprefix : ∀ y, 0 ≤ y → |F y| ≤ y)
    (hblock : ∀ x ∈ Set.Icc (√X/2) (X/2), |F (2*x)-F x-x*M| ≤ x*E) :
    |F X - X*M| ≤ X*E + √X*(1+|M|) := by
  obtain ⟨K, hK, hK'⟩ := dyadic_stopping_point hX
  have hX0 : 0 ≤ X := by linarith
  have hmono : Antitone (dyadicPoint X) := fun a b hab =>
    div_le_div_of_nonneg_left hX0 (by positivity) (pow_le_pow_right₀ (by norm_num) hab)
  let G (x : ℝ) := F x - x*M
  have hlocal (k : ℕ) (hk : k ∈ range K) :
      |G (2*dyadicPoint X (k+1)) - G (dyadicPoint X (k+1))| ≤ dyadicPoint X (k+1)*E := by
    have htop : dyadicPoint X 1 = X/2 := by simp [dyadicPoint]
    have hx := hblock (dyadicPoint X (k+1))
      ⟨hK.trans (hmono (Nat.succ_le_of_lt (mem_range.mp hk))),
       (hmono (show 1 ≤ k+1 by omega)).trans_eq htop⟩
    convert! hx using 2
    dsimp [G]
    ring
  have hlen := dyadic_telescope id X K
  simp only [id_eq, two_mul, add_sub_cancel_right] at hlen
  have hsum := abs_sum_le_sum_abs
    (fun k => G (2*dyadicPoint X (k+1)) - G (dyadicPoint X (k+1))) (range K)
  rw [← dyadic_telescope] at hsum
  have hmain := hsum.trans (sum_le_sum hlocal)
  rw [← sum_mul, ← hlen] at hmain
  have hend : 0 ≤ dyadicPoint X K := div_nonneg hX0 (by positivity)
  have hres : |G (dyadicPoint X K)| ≤ dyadicPoint X K * (1+|M|) := by
    apply (abs_sub ..).trans
    rw [abs_mul, abs_of_nonneg hend]
    linarith only [hprefix _ hend, mul_add (dyadicPoint X K) 1 |M|, mul_one (dyadicPoint X K)]
  have htotal := abs_add_le (G X-G (dyadicPoint X K)) (G (dyadicPoint X K))
  rw [sub_add_cancel] at htotal
  apply htotal.trans ((add_le_add hmain hres).trans _)
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ hend) hE)
    (mul_le_mul_of_nonneg_right hK' (by positivity))

theorem dyadic_loglog_variation {X x : ℝ} (hX : 16 ≤ X)
    (hx : x ∈ Set.Icc (√X/2) (X/2)) :
    log (log X) - log 4 ≤ log (log x) ∧ log (log x) ≤ log (log X) := by
  have h16 := log_le_log (by norm_num : (0:ℝ)<16) hX
  have hlog16 : log 16 = 4*log 2 := by
    simp only [show (16:ℝ)=2^(4:ℕ) by norm_num, log_pow, Nat.cast_ofNat]
  have hl : 0 < log X := log_pos (by linarith)
  have hxs := log_le_log (by positivity : 0 < √X/2) hx.1
  rw [log_div (by positivity) (by norm_num), log_sqrt (by linarith)] at hxs
  have hlow : log X / 4 ≤ log x := by linarith only [hxs,hlog16,h16]
  rw [← log_div hl.ne' (by norm_num)]
  exact ⟨log_le_log (by positivity) hlow,
    log_le_log (by linarith) (log_le_log (by linarith [hx.1, show 0 < √X from sqrt_pos.mpr (by linarith)]) (by linarith [hx.2]))⟩

end
end AllScalesEPSElliott
