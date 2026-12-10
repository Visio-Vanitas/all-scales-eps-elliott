import AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionPrimeSums
import AllScalesEPSElliott.Stage2Elliott.GoodBandSelection
import AllScalesEPSElliott.HighFrequency.PrimeMassScales
import AllScalesEPSElliott.Stage2Elliott.SignZeroAndDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Filter Finset Real
open scoped Topology

noncomputable section

private theorem interval_mem {a b : ℝ} (ha : 0 ≤ a) {ones : Bool} {p : ℕ} :
    p ∈ modFiveInterval ones a b ↔
      a < p ∧ (p:ℝ) ≤ b ∧ p.Prime ∧ decide (p%5=1) = ones := by
  rw [modFiveInterval, mem_filter, mem_Ioc, Nat.floor_lt ha]
  constructor
  · rintro ⟨⟨ha,hb⟩,hp,hm⟩
    exact ⟨ha,(Nat.le_floor_iff' hp.ne_zero).mp hb,hp,hm⟩
  · rintro ⟨ha,hb,hp,hm⟩
    exact ⟨⟨ha,Nat.le_floor hb⟩,hp,hm⟩

/-- Uniform reciprocal mass for the original half-open centered bands, including any
prime at a band endpoint. All supplies use unit modulus here. -/
theorem centeredPrimeBand_mass (h : ModFiveThetaInput) {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ i < bandCount L W,
      W ≤ primeMass (centeredPrimeBand L W 1 i) ∧
      primeMass (centeredPrimeBand L W 1 i) ≤ 2*W := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp (modFive_interval_reciprocal h)
  have ht := ((tendsto_exp_atTop.comp tendsto_exp_atTop).comp
    (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      (tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ)<199/200))))
  filter_upwards [ht.eventually_ge_atTop a₀,eventually_ge_atTop (1:ℝ)] with L hL hL1 i hi
  let t := (199/200)*log L + 6*W*i
  let T := t+6*W
  have ht₀ : a₀ ≤ epsScale (t-1) := by
    apply hL.trans (epsScale_mono ?_)
    dsimp [t]; have hi0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    have hw0 : 0 ≤ 6*W := by linarith only [hW]
    linarith only [mul_nonneg hw0 hi0]
  have hu : primeBandEdge L W (i+1) = exp T := by
    unfold primeBandEdge T t
    push_cast
    congr 1
    ring
  have hl : primeBandEdge L W i = exp t := rfl
  have hlast : primeBandEdge L W (i+1) ≤ L := by
    apply le_trans _ (last_primeBandEdge_le hL1 (by linarith only [hW]))
    unfold primeBandEdge
    gcongr
    exact_mod_cast hi
  have htT : t ≤ T-1 := by dsimp [T]; linarith only [hW]
  have h₁ : modFiveInterval true (epsScale t) (epsScale (T-1)) ⊆ centeredPrimeBand L W 1 i := by
    intro p hp
    obtain ⟨hpt,hpT,hpp,hm⟩ := (interval_mem (exp_pos _).le).mp hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpp.pos
    have hpY : log p < primeBandEdge L W (i+1) := by
      rw [hu, log_lt_iff_lt_exp hp0]
      exact hpT.trans_lt (exp_lt_exp.mpr (exp_lt_exp.mpr (by linarith)))
    refine mem_filter.mpr ⟨mem_primesTo.mpr ⟨hpp, (log_le_iff_le_exp hp0).mp
      (hpY.le.trans hlast)⟩,of_decide_eq_true hm,?_,hpY,hpp.not_dvd_one⟩
    rw [hl,le_log_iff_exp_le hp0]
    exact hpt.le
  have h₂ : centeredPrimeBand L W 1 i ⊆ modFiveInterval true (epsScale (t-1)) (epsScale T) := by
    intro p hp
    obtain ⟨hpp,hm,hlo,hhi,_⟩ := mem_filter.mp hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_primesTo.mp hpp).1.pos
    apply (interval_mem (exp_pos _).le).mpr
    rw [hl,le_log_iff_exp_le hp0] at hlo
    rw [hu,log_lt_iff_lt_exp hp0] at hhi
    exact ⟨(exp_lt_exp.mpr (exp_lt_exp.mpr (by linarith : t-1<t))).trans_le hlo,
      hhi.le,(mem_primesTo.mp hpp).1,decide_eq_true hm⟩
  have H₁ := ha₀ _ (ht₀.trans (epsScale_mono (by linarith : t-1 ≤ t)))
    _ (epsScale_mono htT) true
  have H₂ := ha₀ _ ht₀ _ (epsScale_mono (by linarith only [htT] : t-1 ≤ T)) true
  simp only [epsScale,Real.log_exp,↓reduceIte] at H₁ H₂
  dsimp [T] at H₁ H₂
  exact ⟨(by dsimp only [epsScale,T]; linarith only [(abs_le.mp H₁).1,hW] : W ≤ _).trans (primeMass_mono h₁),
    (primeMass_mono h₂).trans (by dsimp only [epsScale,T]; linarith only [(abs_le.mp H₂).2,hW])⟩

theorem selected_primeBandEdge_sum {L W : ℝ} (hL : 1 ≤ L) (hW : 10 ≤ W)
    (S : Finset ℕ) (hS : S ⊆ range (bandCount L W)) :
    ∑ i ∈ S, primeBandEdge L W (i+1) < 2*L := by
  have hw : 0 < W := by linarith only [hW]
  have hn (n : ℕ) : ∑ i ∈ range n, primeBandEdge L W (i+1) < 2*primeBandEdge L W n := by
    induction n with
    | zero => simp [primeBandEdge,exp_pos]
    | succ n ih =>
      have he : primeBandEdge L W (n+1) = primeBandEdge L W n * exp (6*W) := by
        rw [primeBandEdge,primeBandEdge,← exp_add]
        push_cast
        congr 1
        ring
      have h2 : 2 ≤ exp (6*W) := by linarith only [Real.add_one_le_exp (6*W),hW]
      have hh := mul_le_mul_of_nonneg_left h2 (exp_nonneg ((199/200)*log L+6*W*n))
      change primeBandEdge L W n * 2 ≤ primeBandEdge L W n * exp (6*W) at hh
      rw [sum_range_succ,he]
      linarith only [ih,hh]
  apply (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => exp_nonneg _)).trans_lt
  exact (hn _).trans_le (mul_le_mul_of_nonneg_left (last_primeBandEdge_le hL hw) (by norm_num))

theorem actual_good_band_selection {L W X : ℝ} (hW : 10 ≤ W) (hM : 25 ≤ bandCount L W)
    (hX : exp L ≤ X) (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f)
    (hg : IsOneBoundedMultiplicative g) (hsmall : max (amplitudeDefect f X) (amplitudeDefect g X)
      ≤ (1 / (200000*W))*log L) :
    let P := centeredPrimeBand L W 1
    let E := fun i => bandDefect (P i) (fun p => ‖f p * g p‖)
    let M := bandCount L W
    8 * ((range M).filter (fun i => W/100 < E i)).card ≤ M ∧
      ∃ S ⊆ range M, S.card = M/2 ∧ ∀ i ∈ S, E i ≤ W/100 := by
  intro P E M
  have hP (i : ℕ) : P i ⊆ primesTo X := by
    intro p hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp (mem_filter.mp hp).1
    exact mem_primesTo.mpr ⟨hpp,hpe.trans hX⟩
  have hpair : ((range M : Finset ℕ) : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h | h
    · exact centeredPrimeBand_disjoint (by linarith only [hW]) _ h
    · exact (centeredPrimeBand_disjoint (by linarith only [hW]) _ h).symm
  have hf' (p : ℕ) (hp : p ∈ primesTo X) : ‖f p‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,hf.2.1 p (mem_primesTo.mp hp).1.pos⟩
  have hg' (p : ℕ) (hp : p ∈ primesTo X) : ‖g p‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,hg.2.1 p (mem_primesTo.mp hp).1.pos⟩
  apply good_band_selection hW hM
  · intro i _
    apply sum_nonneg
    intro p hp
    change 0 ≤ (1 - ‖f p * g p‖) / p
    rw [norm_mul]
    exact div_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right (norm_nonneg _)
      (hg' _ (hP i hp)).2).trans (hf' _ (hP i hp)).2)) (Nat.cast_nonneg p)
  · have hs := sum_bandDefect_le (range M) P (primesTo X) (fun i _ => hP i) hpair _ _ hf' hg'
    change ∑ i ∈ range M, bandDefect (P i) (fun p => ‖f p‖ * ‖g p‖) ≤
      amplitudeDefect f X + amplitudeDefect g X at hs
    simp only [E,norm_mul]
    linarith only [hs,(max_le_iff.mp hsmall).1,(max_le_iff.mp hsmall).2]

end
end AllScalesEPSElliott
