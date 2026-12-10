import AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassGraph
import AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph

open Filter Finset Real
open scoped Topology

noncomputable section

private theorem selected_prod (s : Finset ℕ) (F : ℕ → ℝ) :
    (∏ i : Fin s.card, F (s.orderEmbOfFin rfl i)) = ∏ i ∈ s, F i :=
  ((s.orderIsoOfFin rfl).toEquiv.prod_comp (fun j : s => F j.val)).trans (prod_coe_sort s F)

/-- Selection and full-divisibility retention for the numerical bins of the graph used in
the centered correlation. The graph itself uses the original, untilted row weights. -/
theorem exists_selected_graph_mass (hθ : ModFiveThetaInput) {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (A X : ℝ) (h l : ℕ) (b : ℤ) (f g : ℕ → ℂ),
      1 ≤ A → exp (L^A) ≤ X → 1 ≤ h → (h:ℝ) ≤ L^(1/100 : ℝ) →
      1 ≤ l → (l:ℝ) ≤ L^(1/100 : ℝ) →
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      let lam := 1/(200000*W)
      max (amplitudeDefect f X) (amplitudeDefect g X) ≤ lam*log L →
      ∃ s ⊆ range (bandCount L W), s.card = ⌊log L/(2400*W)⌋₊ ∧
        let G := selectedGraph X L W h l b s
        G.Admissible A ∧ 0 < L^(-11*lam)*(G.S*G.V)/2 ∧
          L^(-11*lam)*(G.S*G.V)/2 ≤ G.fullDivisibilityMass f g := by
  filter_upwards [selectedGraph_admissible hθ hW,Data.fullDivisibilityMass_retained hθ,
    centeredPrimeBand_mass hθ hW,eventually_ge_atTop (1:ℝ)] with L hgraph hret hmass hL
  intro A X h l b f g hA hX hh hh' hl hl' hf hg lam hsmall
  have heX : exp L ≤ X := (exp_le_exp.mpr (by simpa using rpow_le_rpow_of_exponent_le hL hA)).trans hX
  obtain ⟨_,s,hs,hcard,hgood⟩ := actual_good_band_selection hW hgraph.1 heX f g hf hg hsmall
  let G := selectedGraph X L W h l b s
  let P := centeredPrimeBand L W 1
  let r := fun p => ‖f p * g p‖
  have ha : G.Admissible A := hgraph.2 A X h l b s hX hh hh' hl hl' hs hcard
  refine ⟨s,hs,hcard.trans (selected_band_count L W),ha,?_⟩
  have hps (i : ℕ) : P i ⊆ primesTo X := by
    intro p hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp (mem_filter.mp hp).1
    exact mem_primesTo.mpr ⟨hpp,hpe.trans heX⟩
  have hqs : G.Q ⊆ primesTo X := by
    intro p hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp (mem_filter.mp hp).1
    exact mem_primesTo.mpr ⟨hpp,hpe.trans heX⟩
  have hpos (p : ℕ) (hp : p ∈ primesTo X) := (mem_primesTo.mp hp).1.pos
  have hr₁ (p : ℕ) (hp : p ∈ primesTo X) : ‖f p‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,hf.2.1 p (hpos _ hp)⟩
  have hr₂ (p : ℕ) (hp : p ∈ primesTo X) : ‖g p‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,hg.2.1 p (hpos _ hp)⟩
  have hρ (p : ℕ) (hp : p ∈ primesTo X) : r p ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨norm_nonneg _,?_⟩
    rw [show r p = ‖f p‖*‖g p‖ from norm_mul ..]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr₂ _ hp).2).trans (hr₁ _ hp).2
  have hd : (s : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact centeredPrimeBand_disjoint (by linarith only [hW]) _ hh
    · exact (centeredPrimeBand_disjoint (by linarith only [hW]) _ hh).symm
  have hbound (t : Finset ℕ) (B : ℕ → Finset ℕ) (ht : ∀ i ∈ t, B i ⊆ primesTo X)
      (hd : (t : Set ℕ).PairwiseDisjoint B) :
      ∑ i ∈ t, bandDefect (B i) r ≤ 2*lam*log L := by
    have H := sum_bandDefect_le t B _ ht hd _ _ hr₁ hr₂
    change _ ≤ amplitudeDefect f X + amplitudeDefect g X at H
    apply le_trans _ (show amplitudeDefect f X + amplitudeDefect g X ≤ 2*lam*log L by
      linarith only [(max_le_iff.mp hsmall).1,(max_le_iff.mp hsmall).2])
    simpa only [r,norm_mul] using H
  have hS := hbound s P (fun i _ => hps i) hd
  have hQ : bandDefect G.Q r ≤ 2*lam*log L := by
    simpa only [sum_singleton] using hbound {0} (fun _ => G.Q) (fun _ _ => hqs)
      (by simp : ((({0}:Finset ℕ):Set ℕ)).PairwiseDisjoint (fun _ => G.Q))
  have hw : 0 < W := by linarith only [hW]
  have hratio := effective_product_lower s P G.Q r hW hL (show 0 ≤ lam by dsimp [lam]; positivity)
    (fun i hi => (hmass _ (mem_range.mp (hs hi))).1)
    (fun i hi => ⟨sum_nonneg (fun p hp =>
      div_nonneg (sub_nonneg.mpr (hρ p (hps i hp)).2) (Nat.cast_nonneg p)), hgood i hi⟩)
    (fun p hp => hpos p (hqs hp)) (fun p hp => hρ p (hqs hp)) hS hQ
  have hV : G.V = ∏ i ∈ s, primeMass (P i) := selected_prod s (fun i => primeMass (P i))
  have hVe : (∏ i, effectiveBandMass (G.bands i) r) = ∏ i ∈ s, effectiveBandMass (P i) r :=
    selected_prod s (fun i => effectiveBandMass (P i) r)
  have hret' := hret G rfl ha f g hf hg
  change effectivePaddingMass G.Q r * _ / 2 ≤ G.fullDivisibilityMass f g at hret'
  rw [hVe] at hret'
  change 0 < L^(-11*lam)*(paddingMass G.Q*G.V)/2 ∧
    L^(-11*lam)*(paddingMass G.Q*G.V)/2 ≤ G.fullDivisibilityMass f g
  rw [hV]
  exact ⟨div_pos hratio.1 (by norm_num), (div_le_div_of_nonneg_right hratio.2 (by norm_num)).trans hret'⟩

end
end AllScalesEPSElliott.Stage2Graph
