import AllScalesEPSElliott.Stage2Elliott.MovingCenteringExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real
noncomputable section

variable (G : Stage2Graph.Data)

theorem quotient_prefix_floor (t : ℝ) {r : ℕ} (hr : 0 < r) (ht : 0 ≤ t) :
    ⌊t⌋₊/r = ⌊t/r⌋₊ := by
  apply Nat.le_antisymm
  · apply (Nat.le_floor (by
      apply (le_div_iff₀ (by exact_mod_cast hr)).mpr
      calc
        (↑(⌊t⌋₊/r):ℝ)*r ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊t⌋₊ r
        _ ≤ _ := Nat.floor_le ht))
  · apply (Nat.le_div_iff_mul_le hr).mpr
    apply Nat.le_floor
    have h := (le_div_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ))).mp
      (Nat.floor_le (div_nonneg ht (Nat.cast_nonneg r)))
    exact_mod_cast h

theorem binPair_scale {A : ℝ} (ha : G.Admissible A) {j d q : ℕ}
    (he : (d,q) ∈ G.binPairs j) :
    G.X * exp (-G.η) < G.T j / (d*q:ℕ) ∧ G.T j / (d*q:ℕ) ≤ G.X := by
  obtain ⟨hd,hq,_,_⟩ := G.binPair_factors ha he
  have hx : 0 < G.X := (exp_pos _).trans_le ha.2.1
  have hp : 0 < ((d*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hd.ne_zero) hq
  obtain ⟨hlo,hhi⟩ := (mem_filter.mp he).2.2
  have hupper := (le_log_iff_exp_le hp).mp hlo
  have hlower := (log_lt_iff_lt_exp hp).mp hhi
  rw [Nat.cast_add_one,add_mul,one_mul,exp_add] at hlower
  constructor
  · rw [lt_div_iff₀ hp,T,mul_assoc,mul_lt_mul_iff_right₀ hx,exp_neg,inv_mul_eq_div,
      div_lt_iff₀ (exp_pos _)]
    exact hlower
  · rw [div_le_iff₀ hp,T]
    exact mul_le_mul_of_nonneg_left hupper hx.le

theorem splitPrefix_scale {A : ℝ} (ha : G.Admissible A) {j d q d' z : ℕ}
    (he : (d,q) ∈ G.binPairs j) (hd : d'*z=d) (hz : 0 < z) :
    (G.X * exp (-G.η))*z < G.T j / (q*d':ℕ) ∧ G.T j / (q*d':ℕ) ≤ G.X*z := by
  obtain ⟨hsq,hq,_,_⟩ := G.binPair_factors ha he
  have hdpos : 0 < d' := Nat.pos_of_ne_zero (fun h => hsq.ne_zero (by simpa [h] using hd.symm))
  have heq : G.T j / (q*d':ℕ) = (G.T j / (d*q:ℕ))*z := by
    rw [← hd]
    push_cast
    field_simp
  rw [heq]
  obtain ⟨hlo,hhi⟩ := G.binPair_scale ha he
  exact ⟨mul_lt_mul_of_pos_right hlo (by exact_mod_cast hz),mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)⟩

theorem binPair_quotient_range {A : ℝ} (ha : G.Admissible A) (hA : 1000 ≤ A)
    (hlarge : 10 ≤ G.L) {j d q d' z : ℕ} (he : (d,q) ∈ G.binPairs j)
    (hd : d'*z=d) (hz : 2 ≤ z) :
    G.X/2 ≤ (↑(⌊G.T j⌋₊/(q*d')):ℝ) ∧ (↑(⌊G.T j⌋₊/(q*d')):ℝ) ≤ G.X^2 := by
  have hl : 1 ≤ G.L := ha.1
  have hx : 0 < G.X := (exp_pos _).trans_le ha.2.1
  have heta : G.η ≤ 1/2 := by
    have hj : 1 ≤ (G.J:ℝ) := by exact_mod_cast ha.2.2.2.2.2.2.2.2.2.1
    rw [η,exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hj,add_one_le_exp (G.J:ℝ)])
  have hprob : 1/2 ≤ exp (-G.η) := by linarith only [heta,add_one_le_exp (-G.η)]
  obtain ⟨hsq,hq,_,_⟩ := G.binPair_factors ha he
  have hdpos : 0 < d' := Nat.pos_of_ne_zero (fun h => hsq.ne_zero (by simpa [h] using hd.symm))
  have hT : 0 ≤ G.T j := mul_nonneg hx.le (exp_nonneg _)
  have hy := G.splitPrefix_scale ha he hd (by omega : 0 < z)
  rw [quotient_prefix_floor _ (Nat.mul_pos hq hdpos) hT]
  have hzR : 2 ≤ (z:ℝ) := by exact_mod_cast hz
  have hX2 : 2 ≤ G.X := by
    have hh := add_one_le_exp (G.L^A)
    linarith only [hh,ha.2.1,one_le_rpow hl (show 0 ≤ A by linarith)]
  constructor
  · have hbound := mul_le_mul (mul_le_mul_of_nonneg_left hprob hx.le) hzR
      (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hx.le (exp_nonneg _))
    linarith only [hbound,hy.1,Nat.lt_floor_add_one (G.T j / (q*d':ℕ)),hX2]
  · have hzle : z ≤ d := by exact Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) ⟨d',by rw [← hd,mul_comm]⟩
    obtain ⟨x,_,hprod⟩ := mem_image.mp (mem_product.mp (mem_filter.mp he).1).1
    change G.tupleProduct x=d at hprod
    have hlog := G.tuple_log_bound ha x
    rw [hprod] at hlog
    have hdX : (d:ℝ) ≤ G.X := by
      apply (exp_log (by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero : 0 < (d:ℝ))).symm.le.trans
      apply (exp_le_exp.mpr hlog.le).trans
      apply (exp_le_exp.mpr ?_).trans ha.2.1
      have hle := rpow_le_rpow_of_exponent_le hl (by linarith : (2:ℝ) ≤ A)
      rw [rpow_two] at hle
      exact (by nlinarith only [sq_nonneg (G.L-2),hlarge] : 2*G.L ≤ G.L^2).trans hle
    have h := (Nat.floor_le (div_nonneg hT (Nat.cast_nonneg _))).trans hy.2
    exact h.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left ((by exact_mod_cast hzle : (z:ℝ) ≤ d).trans hdX) hx.le)

end
end AllScalesEPSElliott.Stage2Graph.Data
