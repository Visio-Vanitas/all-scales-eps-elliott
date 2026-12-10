import AllScalesEPSElliott.Stage2Elliott.MovingCenteringTerms
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real Filter
open scoped Classical
noncomputable section

private theorem split_length_lower (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hA : 1000 ≤ A) (hL : 10 ≤ G.L) {j d q t z : ℕ} (he : (d,q) ∈ G.binPairs j) (htz : t*z=d) :
    G.L^100 ≤ (↑(⌊G.T j⌋₊/(q*t)):ℝ) := by
  obtain ⟨hd,hq,_,_⟩ := G.binPair_factors ha he
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => hd.ne_zero (by simpa [h] using htz.symm))
  have hz : 0 < z := Nat.pos_of_ne_zero (fun h => hd.ne_zero (by simpa [h] using htz.symm))
  have hx := (exp_pos _).trans_le ha.2.1
  have hL₀ := zero_lt_one.trans_le ha.1
  have hmul : 4*G.L^(100:ℕ) ≤ G.L^A := by
    have hh : 4 ≤ G.L^(900:ℝ) := (show 4 ≤ G.L by linarith).trans (self_le_rpow_of_one_le ha.1 (by norm_num))
    calc
      _ ≤ G.L^(900:ℝ)*G.L^(100:ℝ) := by rw [show G.L^(100:ℝ)=G.L^(100:ℕ) by norm_cast]; gcongr
      _ = G.L^(1000:ℝ) := by rw [← rpow_add hL₀]; norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le ha.1 hA
  have heta : G.η ≤ 1/2 := by
    have hj : 1 ≤ (G.J:ℝ) := by exact_mod_cast ha.2.2.2.2.2.2.2.2.2.1
    rw [η,exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hj,add_one_le_exp (G.J:ℝ)])
  have hh : 1/2 ≤ exp (-G.η) := by linarith only [heta,add_one_le_exp (-G.η)]
  have hy := (G.splitPrefix_scale ha he htz hz).1
  have hy' : G.X*(1/2) ≤ (G.X*exp (-G.η))*z := (mul_le_mul_of_nonneg_left hh hx.le).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hz))
  have hT : 0 ≤ G.T j := mul_nonneg hx.le (exp_nonneg (j*G.η))
  rw [quotient_prefix_floor _ (Nat.mul_pos hq ht) hT]
  linarith only [Nat.lt_floor_add_one (G.T j/(q*t:ℕ)),hy,hy',hmul,ha.2.1,
    add_one_le_exp (G.L^A),one_le_pow₀ ha.1 (n:=100)]

private theorem divisor_card (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q : ℕ} (he : (d,q) ∈ G.binPairs j) : d.divisors.card = 2^G.J := by
  have hd := (G.binPair_factors ha he).1
  have hdd := (mem_product.mp (mem_filter.mp he).1).1
  obtain ⟨x,_,hx⟩ := mem_image.mp hdd
  change G.tupleProduct x=d at hx
  have hn : d.primeFactors.card = G.J := by
    rw [← hx,G.tuple_primeFactors ha x,card_image_of_injective _ (G.tuple_entry_injective ha x)]
    simp
  rw [Nat.card_divisors hd.ne_zero,← hn,← prod_const (s:=d.primeFactors)]
  apply prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]

set_option maxRecDepth 2048 in
/-- Total noncoprime error for the signed, progression-filtered extraction over
all bins, including extraction at zero prime values. -/
theorem centering_noncoprime_transfer :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L=L → G.Admissible A →
      1000 ≤ A → 1 ≤ G.W → ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f →
      IsOneBoundedMultiplicative g →
      ‖(∑ j ∈ G.bins,G.binCorrelation j (graphPhase f g) f g false) -
        (∑ j ∈ G.bins,∑ e ∈ G.binPairs j,∑ t ∈ e.1.divisors, G.mainTerm f g j e.2 t (e.1/t))‖ ≤
          G.S*G.V*(808/L^98) := by
  filter_upwards [partial_divisor_support,eventually_ge_atTop (10:ℝ)] with L hsupport hL G A hGL ha hA hW f g hf hg
  subst L
  let E := 808*log G.L/G.L^100
  let U := G.L^100
  have hLp := zero_lt_one.trans_le ha.1
  have hE : 0 ≤ E := div_nonneg (mul_nonneg (by norm_num) (log_nonneg ha.1)) (pow_nonneg hLp.le _)
  have hterm (j : ℕ) (e : ℕ × ℕ) (he : e ∈ G.binPairs j) (t : ℕ) (ht : t ∈ e.1.divisors) :
      ‖G.rawTerm f g j e.2 t (e.1/t) - G.mainTerm f g j e.2 t (e.1/t)‖ ≤ u e.2/((e.1*e.2:ℕ):ℝ)*E := by
    obtain ⟨d,q⟩ := e
    have hd := Nat.dvd_of_mem_divisors ht
    have htpos := Nat.pos_of_mem_divisors ht
    have htz := Nat.mul_div_cancel' hd
    have hs := hsupport G rfl ha hW j (d,q) he (d/t) (Nat.div_dvd_of_dvd hd)
    have hh : d/(d/t)=t := Nat.div_eq_of_eq_mul_left
      (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ht))) htz.symm
    simp only [hh] at hs
    exact extraction_error_term G ha he htz f g hf hg (pow_pos hLp 100)
      (split_length_lower G ha hA hL he htz) (fun p hp => (hs.1 p hp).le)
      (div_le_div_of_nonneg_right (by linarith only [hs.2]) (pow_nonneg hLp.le _))
  have hJ : (G.J:ℝ) ≤ log G.L := (ha.2.2.2.2.2.2.2.2.2.2.1).trans
    (div_le_self (log_nonneg ha.1) (by linarith only [hW]))
  have hpow : (2:ℝ)^G.J ≤ G.L := by
    calc
      _ ≤ exp 1^G.J := pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (1:ℝ)]) _
      _ = exp (G.J:ℝ) := by rw [← exp_nat_mul]; simp
      _ ≤ _ := (le_log_iff_exp_le hLp).mp hJ
  have hbudget : (2:ℝ)^G.J*E ≤ 808/G.L^98 := by
    unfold E
    calc
      _ ≤ G.L*(808*G.L/G.L^100) := by gcongr; exact log_le_self hLp.le
      _ = _ := by field_simp
  simp_rw [binCorrelation_raw_terms G ha f g]
  simp only [← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ j ∈ G.bins,∑ e ∈ G.binPairs j,∑ _t ∈ e.1.divisors, u e.2/((e.1*e.2:ℕ):ℝ)*E := by
      apply sum_le_sum
      intro j _
      apply (norm_sum_le ..).trans
      exact sum_le_sum fun e he => (norm_sum_le ..).trans (sum_le_sum (hterm j e he))
    _ = (∑ j ∈ G.bins, ∑ e ∈ G.binPairs j,u e.2/((e.1*e.2:ℕ):ℝ))*((2:ℝ)^G.J*E) := by
      simp_rw [sum_mul]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro e he
      rw [sum_const,nsmul_eq_mul,G.divisor_card ha he]
      push_cast
      ring
    _ ≤ _ := mul_le_mul (G.untilted_bin_mass_upper ha) hbudget (by positivity)
      (mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity))

end
end AllScalesEPSElliott.Stage2Graph.Data
