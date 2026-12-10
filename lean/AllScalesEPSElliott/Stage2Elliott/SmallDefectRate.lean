import AllScalesEPSElliott.Stage2Elliott.SpectralCorrelation
import AllScalesEPSElliott.Stage2Elliott.MovingCenteringAndDivision
import AllScalesEPSElliott.Stage2Elliott.DivisionBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Filter Real Stage2Graph
noncomputable section

/-- Small amplitude defect yields the Elliott estimate after dividing the centered
correlation by the retained full-divisibility mass. -/
theorem small_defect_elliott_estimate (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ lam > (0:ℝ), ∃ K > (0:ℝ), lam ≤ 1/100 ∧
      ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (f g : ℕ → ℂ) (h l : ℕ) (b : ℤ),
      L = elliottScaleL A (1/40) f X → 3 ≤ X →
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) → 1 ≤ l → (l:ℝ) < L^lam →
      max (amplitudeDefect f X) (amplitudeDefect g X) < lam*log L →
      (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ K*L^(-lam) := by
  obtain ⟨A,hA,W,hW,Cspec,hSpec,hSpectral⟩ := Data.directed_graph_correlation h007
  obtain ⟨C,hC,hcent⟩ := Data.moving_centering_transfer hM hMRT
  let lam := 1/(200000*W)
  let E := C*(exp 1+4)
  have hE : 0 < E := by dsimp [E]; positivity
  have hw : 0 < W := by linarith only [hW]
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlam' : lam ≤ 1/100 := by
    dsimp [lam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hW]
  refine ⟨A,hA,lam,hlam,2*(E+Cspec),by positivity,hlam',?_⟩
  filter_upwards [hSpectral,hcent,exists_selected_graph_mass hθ hW] with L hsp hce hsup
  intro X f g h l b hscale hX hf hg hh hh' hl hl' hsmall
  have hA1 : 1 ≤ A := by linarith only [hA]
  obtain ⟨hL,hLX,hcap⟩ := elliott_scale_range hX hA1 (by norm_num : (0:ℝ)≤1/40)
    (fun p hp => hf.2.1 p hp.pos)
  rw [← hscale] at hL hLX hcap
  have hl'' := hl'.le.trans (rpow_le_rpow_of_exponent_le hL hlam')
  obtain ⟨s,_,hJ,ha,_,hm⟩ := hsup A X h l b f g hA1 hcap hh hh' hl hl'' hf hg hsmall.le
  let G := selectedGraph X L W h l b s
  have hG : G.Admissible A := ha
  have hGJ : G.J = ⌊log L/(2400*W)⌋₊ := hJ
  have hs := hsp G rfl rfl hG hGJ (Data.graphPhase f g) f g (fun d q => by
    simpa only [Data.graphPhase,Data.extractionPhase,norm_star] using norm_sgn0_le_one (f (d*q)*g (d*q)))
    hf.2.1 hg.2.1
  have hdist : L ≤ exp (elliottMStar f X/40) := hscale ▸ (by
    change min _ (exp ((1/40)*elliottMStar f X)) ≤ exp (elliottMStar f X/40)
    rw [show elliottMStar f X/40=(1/40)*elliottMStar f X by ring]
    exact
      (min_le_right ((log X)^(1/A)) (exp ((1/40)*elliottMStar f X))))
  have he := hce G rfl hG hA (by change 1 ≤ W; linarith only [hW]) f g hf hg hdist
  have hbudget := moving_centering_budget hL hW hLX hh' hl'' hGJ
  obtain ⟨hS,_,hV,_,_⟩ := G.spectral_supply_bounds hG (by change 1 ≤ W; linarith only [hW])
  have hpSV := mul_pos (zero_lt_one.trans_le hS) (zero_lt_one.trans_le hV)
  have he' : ‖(∑ j ∈ G.bins,G.binCorrelation j (Data.graphPhase f g) f g false) -
      (G.fullDivisibilityMass f g:ℂ)*G.normalizedPrefix f g‖ ≤ E*(G.S*G.V)*L^(-(1/(2400*W))) :=
    he.trans ((mul_le_mul_of_nonneg_left hbudget (show 0 ≤ C*G.S*G.V by
      have hS' := zero_le_one.trans hS; have hV' := zero_le_one.trans hV; positivity)).trans_eq (by
        dsimp only [E]; ring))
  have hs' : ‖∑ j ∈ G.bins,G.binCorrelation j (Data.graphPhase f g) f g false‖ ≤
        Cspec*(G.S*G.V)*L^(-(1/(2400*W))) := hs.trans_eq (by ring)
  have hdiv := case2_divide_mass hW hL hpSV _ _ hm he' hs'
    (add_nonneg hE.le hSpec.le)
  change ‖elliottProgressionSum f g X h l b/(X:ℂ)‖ ≤ _ at hdiv
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hX] : 0 ≤ X)] at hdiv
  rw [one_div,inv_mul_eq_div]
  exact hdiv

end
end AllScalesEPSElliott
