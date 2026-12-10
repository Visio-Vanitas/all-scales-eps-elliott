import AllScalesEPSElliott.Stage2Elliott.BlockAverage
import AllScalesEPSElliott.Stage2Elliott.GraphRowsPrefix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data
open Real Finset DirectedSpectral
open scoped Classical NNReal
noncomputable section
variable (G : Stage2Graph.Data)

/-- Schur, the recorded nonbacktracking moment, and the projection control the
two compressions with one constant independent of the band mass W. -/
private theorem good_compression {A C₂ : ℝ} (ha : G.Admissible A) (hW : 10 ≤ G.W)
    (hc : 0 < C₂) (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (ha' : ∀ e, ‖a e‖ ≤ 1)
    (hok : ¬G.exceptional j t minus a (exp 1*(G.K*(C₂*sqrt G.W)^G.J))) :
    ‖G.compressedOp j t minus a‖ ≤ 6 * exp 1 * G.K * (max 3 C₂ * sqrt G.W)^G.J := by
  let c := max 3 C₂
  let m : ℝ := 2 * exp 1 * G.K * (c * sqrt G.W)^G.J
  have hc3 : 3 ≤ c := le_max_left ..
  have hce : C₂ ≤ c := le_max_right ..
  have hc0 := hc.trans_le hce
  have hw0 : 0 < G.W := by linarith
  have hk : 0 < G.K := exp_pos _
  have hs : 1 ≤ sqrt G.W := one_le_sqrt.mpr (by linarith)
  have he : 1 ≤ exp 1 := one_le_exp (by norm_num)
  have hb1 : 1 ≤ (c * sqrt G.W)^G.J := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hs)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  let mn : ℝ≥0 := ⟨m,hm⟩
  have hlo : 2*G.K ≤ m := by
    calc
      _ ≤ 2*exp 1*G.K*1 := by linarith only [mul_le_mul_of_nonneg_right he hk.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hz : exp 1*(G.K*(C₂*sqrt G.W)^G.J) ≤ m := by
    dsimp [m]; rw [← mul_assoc (exp 1), show 2 * exp 1 * G.K = 2*(exp 1*G.K) by ring]
    apply mul_le_mul _ (pow_le_pow_left₀ (mul_nonneg hc.le (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hce (sqrt_nonneg _)) _) (by positivity) (by positivity)
    linarith only [mul_nonneg (exp_nonneg 1) hk.le]
  have hp : (8*G.W)^G.J ≤ ((c * sqrt G.W)^G.J)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul,mul_pow c _ 2,sq_sqrt hw0.le]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (by nlinarith only [hc3,sq_nonneg (c-3)] : (8:ℝ) ≤ c^2) hw0.le) _
  have hsquare : (2*G.K)^2*(8*G.W)^G.J ≤ m^2 := by
    apply (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    dsimp [m]
    gcongr
    linarith only [he]
  have hcomp := G.compressedOp_le j t minus a mn (fun ⟨z,hz',v,hv,he'⟩ =>
    hok ⟨z,hz.trans hz',v,hv,he'⟩) (G.schurWeight t) (G.level t)
    (fun i => sqrt_pos.mpr (G.siteWeight_pos _))
    (fun d i => by unfold level; positivity) (fun d i => (G.level_le t d i).trans hlo)
    (G.labelMatrix_level j t minus a) (G.labelMatrix_row ha j t minus a ha')
    (fun i hi => (G.level_sum_sq ha hw0 t i (mem_filter.mp hi).2).trans hsquare)
  change _ ≤ 3*m at hcomp
  exact hcomp.trans_eq (by dsimp [m,c]; ring)

theorem regular_bin_estimate {A C₂ : ℝ} (ha : G.Admissible A) (hW : 10 ≤ G.W)
    (hc : 0 < C₂) (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ)
    (hph : ∀ d q, ‖a d q‖ ≤ 1) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (htrace : G.wordMoment j ≤ (G.K*(C₂*sqrt G.W)^G.J)^(2*⌊G.L⌋₊))
    (hwt : ∀ i : Fin G.M, let N := ⌊G.T j⌋₊
      (∑ t ∈ range N, let n : ℤ := blockSite t i.val
        if (degree G.Q n : ℝ) ≤ 400 * log G.L then G.siteWeight n else 0) ≤
          2 * (N : ℝ) * G.S)
    {R : ℕ} (hR : ∀ e ∈ G.binPairs j, G.h*e.2*e.1 ≤ R) (hN : G.M ≤ ⌊G.T j⌋₊) :
    ‖G.binCorrelation j a f g true‖ ≤
      12*exp 1*G.S/G.L*G.K*(max 3 C₂ * sqrt G.W)^G.J +
      (G.K/G.L*(5:ℝ)^(400*log G.L)*(8*G.W)^G.J) *
      (R/G.M + 2*(G.M:ℝ)/⌊G.T j⌋₊ + 1/G.T j + 2*exp (-(2*⌊G.L⌋₊ : ℕ) : ℝ)) := by
  have hL := zero_lt_one.trans_le ha.1
  have hK : 0 < G.K := exp_pos _
  have hw : 0 < G.W := by linarith
  have ht : 0 < G.T j := mul_pos ((exp_pos _).trans_le ha.2.1) (exp_pos _)
  have hc' : 0 < max 3 C₂ := hc.trans_le (le_max_right ..)
  have H := G.averaged_correlation j a f g hL (Nat.ceil_pos.mpr (exp_pos _)) hN hR
    (D := G.K/G.L*(5:ℝ)^(400*log G.L)*(8*G.W)^G.J) (by positivity) (by positivity)
    (fun n hn => G.cut_prefix_row ha hw j n hn a f g hph hf hg) ht hf hg hwt
    (fun s => G.exceptional_fraction j s _ (fun e => hph e.val.1 e.val.2) (by positivity) htrace)
    (fun t _ s => G.good_compression ha hW hc j t s _ (fun e => hph e.val.1 e.val.2))
  exact H.trans_eq (by ring)

end
end AllScalesEPSElliott.Stage2Graph.Data
