import AllScalesEPSElliott.Stage2Elliott.MovingCenteringTerms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real
open scoped Classical
noncomputable section

private theorem bounded_prefix_move (F : ℕ → ℂ) (hF : ∀ n, 0 < n → ‖F n‖ ≤ 1)
    {X y η : ℝ} (hy : 0 < y) (hle : y ≤ X) (hlo : X*exp (-η) ≤ y) :
    ‖(∑ n ∈ Icc 1 ⌊y⌋₊, F n)/(y:ℂ) - (∑ n ∈ Icc 1 ⌊X⌋₊, F n)/(X:ℂ)‖ ≤ 2*η+1/X := by
  let P := ∑ n ∈ Icc 1 ⌊y⌋₊, F n
  let S := Ioc ⌊y⌋₊ ⌊X⌋₊
  let D := ∑ n ∈ S, F n
  have hX := hy.trans_le hle
  have hN := Nat.floor_mono hle
  have hsplit : (∑ n ∈ Icc 1 ⌊X⌋₊, F n) = P + D := by
    have hun : Icc 1 ⌊X⌋₊ = Icc 1 ⌊y⌋₊ ∪ S := by ext n; simp [S]; omega
    rw [hun,sum_union (disjoint_left.mpr (fun n hn hs => (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp hs).1))]
  have hp : ‖P‖ ≤ y := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum fun n (hn : n ∈ Icc 1 ⌊y⌋₊) => hF n (mem_Icc.mp hn).1).trans
    simpa using Nat.floor_le hy.le
  have hd : ‖D‖ ≤ X-y+1 := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum fun n (hn : n ∈ S) => hF n (by have := (mem_Ioc.mp hn).1; omega)).trans
    simp only [S,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.cast_sub hN]
    linarith only [Nat.floor_le hX.le,Nat.lt_floor_add_one y]
  have hcoef : 0 ≤ y⁻¹-X⁻¹ := sub_nonneg.mpr (inv_anti₀ hy hle)
  have he : P/(y:ℂ) - (P+D)/(X:ℂ) = P*((y⁻¹-X⁻¹:ℝ):ℂ) - D/(X:ℂ) := by push_cast; ring
  rw [hsplit,he]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_div,Complex.norm_of_nonneg hcoef,Complex.norm_of_nonneg hX.le]
  have hdelta : (X-y)/X ≤ η := by
    rw [div_le_iff₀ hX]
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-η)) hX.le
    linarith only [hh,hlo]
  calc
    _ ≤ y*(y⁻¹-X⁻¹)+(X-y+1)/X := add_le_add (mul_le_mul_of_nonneg_right hp hcoef) (div_le_div_of_nonneg_right hd hX.le)
    _ = 2*((X-y)/X)+1/X := by field_simp; ring
    _ ≤ _ := by linarith only [hdelta]

def normalizedPrefix (G : Stage2Graph.Data) (f g : ℕ → ℂ) :=
  elliottProgressionSum f g G.X G.h G.l G.b/(G.X:ℂ)

private theorem full_term_error (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    {j d q : ℕ} (he : (d,q) ∈ G.binPairs j) :
    ‖G.mainTerm f g j q d 1 -
      ((u q*‖f (d*q)*g (d*q)‖/((d*q:ℕ):ℝ):ℝ):ℂ)*G.normalizedPrefix f g‖ ≤
      u q/((d*q:ℕ):ℝ)*(2*G.η + 1/G.X) := by
  obtain ⟨hd,hq,_,_⟩ := G.binPair_factors ha he
  have hr : 0 < d*q := Nat.mul_pos (Nat.pos_of_ne_zero hd.ne_zero) hq
  have hx := (exp_pos _).trans_le ha.2.1
  have hT : 0 < G.T j := mul_pos hx (exp_pos _)
  let F (n : ℕ) := if (n:ℤ) ≡ G.b [ZMOD (G.l:ℤ)] then f n*g (n+G.h) else 0
  let y := G.T j/(d*q:ℕ)
  have hy : 0 < y := div_pos hT (by exact_mod_cast hr)
  have hm (n : ℕ) (hn : 0 < n) : ‖F n‖ ≤ 1 := by
    dsimp only [F]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 _ (by omega))).trans (hf.2.1 _ hn)
    · simp
  have hpref := bounded_prefix_move F hm hy (G.binPair_scale ha he).2 (G.binPair_scale ha he).1.le
  have hsum : G.scalarPrefix f g (⌊G.T j⌋₊/(q*d)) 1 = ∑ n ∈ Icc 1 ⌊y⌋₊, F n := by
    rw [mul_comm q d,quotient_prefix_floor _ hr hT.le]
    unfold scalarPrefix
    apply sum_congr rfl
    intro n _
    simp [F,← ZMod.intCast_eq_intCast_iff]
  let w := u q*‖f (d*q)*g (d*q)‖/((d*q:ℕ):ℝ)
  have hu : 0 ≤ u q := by unfold u; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwle : w ≤ u q/((d*q:ℕ):ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [norm_mul]
    exact mul_le_of_le_one_right hu ((mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 _ hr)).trans (hf.2.1 _ hr))
  have hs : signedPhase f g 1 = 1 := by simp [signedPhase,extractionPhase,hf.1,hg.1,sgn0]
  have hmain : G.mainTerm f g j q d 1 =
      (w:ℂ)*((∑ n ∈ Icc 1 ⌊y⌋₊, F n)/(y:ℂ)) := by
    rw [mainTerm,hs,hsum]
    dsimp only [w,y]
    push_cast
    rw [Nat.mul_comm q d]
    field_simp [hd.ne_zero,hq.ne',hT.ne']
  rw [hmain]
  change ‖(w:ℂ)*_ - (w:ℂ)*_‖ ≤ _
  rw [← mul_sub,norm_mul,Complex.norm_of_nonneg hw]
  exact mul_le_mul hwle hpref (norm_nonneg _) (div_nonneg hu (Nat.cast_nonneg _))

theorem full_divisibility_transfer (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g) :
    ‖(∑ j ∈ G.bins, ∑ e ∈ G.binPairs j, G.mainTerm f g j e.2 e.1 1) -
      (G.fullDivisibilityMass f g:ℂ)*G.normalizedPrefix f g‖ ≤
        G.S*G.V*(2*G.η+1/G.X) := by
  unfold fullDivisibilityMass
  simp only [Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
  let E (j : ℕ) (e : ℕ × ℕ) := G.mainTerm f g j e.2 e.1 1 -
    ((u e.2*‖f (e.1*e.2)*g (e.1*e.2)‖/((e.1*e.2:ℕ):ℝ):ℝ):ℂ)*G.normalizedPrefix f g
  change ‖∑ j ∈ G.bins, ∑ e ∈ G.binPairs j,E j e‖ ≤ _
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ j ∈ G.bins, ∑ e ∈ G.binPairs j, u e.2/((e.1*e.2:ℕ):ℝ)*(2*G.η+1/G.X) := by
      apply sum_le_sum
      intro j _
      apply (norm_sum_le ..).trans
      exact sum_le_sum (fun e he => full_term_error G ha f g hf hg he)
    _ ≤ _ := by
      simp_rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (G.untilted_bin_mass_upper ha)
        (by have hx := (exp_pos _).trans_le ha.2.1; have hη : 0 < G.η := exp_pos _; positivity)

end
end AllScalesEPSElliott.Stage2Graph.Data
