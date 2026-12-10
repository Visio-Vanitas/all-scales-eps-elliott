import AllScalesEPSElliott.Stage2Elliott.SpectralBin
import AllScalesEPSElliott.Stage2Elliott.SpectralSumScale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Filter Real
noncomputable section

/-- The centered correlation on all bins, for the selected-band count and arbitrary
deterministic complex edge phases, using only the unphased input. -/
theorem directed_graph_correlation (input : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ W ≥ (10:ℝ), ∃ Cspec > (0:ℝ),
      ∀ᶠ L : ℝ in atTop, ∀ G : Stage2Graph.Data, G.L = L → G.W = W → G.Admissible A →
      G.J = ⌊log L/(2400*W)⌋₊ → ∀ (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ),
        (∀ d q, ‖a d q‖ ≤ 1) → (∀ n, 0 < n → ‖f n‖ ≤ 1) → (∀ n, 0 < n → ‖g n‖ ≤ 1) →
        ‖∑ j ∈ G.bins, G.binCorrelation j a f g false‖ ≤ Cspec * G.S*G.V * L^(-(1/(2400*W))) := by
  obtain ⟨C₁,_,C₂,h₂,Ccut,hcut,hinput⟩ := input.estimate
  let A := max 1000 (C₁+21)
  have hA : 1000 ≤ A := le_max_left ..
  have hA' : C₁+20 < A := (by linarith : C₁+20<C₁+21).trans_le (le_max_right ..)
  let C := max 3 C₂
  have hC : 0 ≤ C := h₂.le.trans (le_max_right ..)
  obtain ⟨W,hW,hfit⟩ := exists_spectral_width C hC
  refine ⟨A,hA,W,hW,(101*12*exp 1+505+4*Ccut)*exp 1,by positivity,?_⟩
  filter_upwards [hinput A hA hA' W hW,block_error_scale hW,regular_cut_sum_scale hW hC hcut.le hfit]
    with L hI hE hsum G hL hGW ha hJ a f g hph hf hg
  obtain ⟨htrace,hdel,hweight⟩ := hI G hL hGW ha
  apply hsum G hL hGW ha hJ (fun j => G.binCorrelation j a f g false) (fun j => G.binCorrelation j a f g true)
  · intro j hj
    obtain ⟨_,hn,hr,herr⟩ := hE G hL hGW hA ha j hj
    have ht := htrace j hj
    rw [← hGW,← hL] at ht
    have H := G.regular_bin_estimate ha (hGW ▸ hW) h₂ j a f g hph hf hg ht (by simpa only [hL] using hweight j hj) hr hn
    rw [← hL] at herr
    refine H.trans ?_
    rw [← hGW,← hL]
    exact add_le_add le_rfl herr
  · apply (sum_le_sum (fun j _ => G.complex_deletion_le_envelope j a f g hph hf hg
      ((exp_nonneg _).trans ha.2.1))).trans
    exact hdel

end
end AllScalesEPSElliott.Stage2Graph.Data
