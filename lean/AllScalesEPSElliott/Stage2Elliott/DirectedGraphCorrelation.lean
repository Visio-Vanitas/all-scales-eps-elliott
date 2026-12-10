import AllScalesEPSElliott.LiteratureInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

private theorem centered_le_envelope (d : ℕ) (n : ℤ) : |centered d n| ≤ envelope d n := by
  rw [centered, Finset.abs_prod, envelope]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro p _
  have hi : 0 ≤ incidence p n := by unfold incidence; split <;> norm_num
  simpa only [abs_of_nonneg hi, abs_of_nonneg (show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity)]
    using abs_sub (incidence p n) (p : ℝ)⁻¹

def summand (G : Stage2Graph.Data) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) (n d q : ℕ) : ℂ :=
  if q ∣ n ∧ G.congruent n d q then
    ((u q * centered d n : ℝ) : ℂ) * a d q * f n * g (G.arrival n d q)
  else 0

def binCorrelation (G : Stage2Graph.Data) (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ)
    (cut : Bool) : ℂ :=
  ((G.T j : ℂ))⁻¹ * ∑ n ∈ Icc 1 ⌊G.T j⌋₊, ∑ e ∈ G.binPairs j,
    if cut = true ∧ ¬G.keepPair j n e.1 e.2 then 0 else G.summand a f g n e.1 e.2

/-- Both endpoints are tested in the ambient integer graph, independently of
the block origin. The progression can only decrease the deletion majorant. -/
theorem complex_deletion_le_envelope (G : Stage2Graph.Data) (j : ℕ)
    (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) (ha : ∀ d q, ‖a d q‖ ≤ 1)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (hX : 0 ≤ G.X) :
    ‖G.binCorrelation j a f g false - G.binCorrelation j a f g true‖ ≤ G.deletedEnvelope j := by
  have hT : 0 ≤ G.T j := mul_nonneg hX (exp_nonneg _)
  simp only [binCorrelation, Bool.false_eq_true, false_and, true_and,
    ↓reduceIte, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hT, deletedEnvelope]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hT)
  rw [← sum_sub_distrib]
  apply (norm_sum_le ..).trans (sum_le_sum ?_)
  intro n hn
  have hn' : 0 < n := (mem_Icc.mp hn).1
  rw [← sum_sub_distrib]
  apply (norm_sum_le ..).trans (sum_le_sum ?_)
  intro e _
  have hu : 0 ≤ u e.2 := by unfold u; positivity
  by_cases hkeep : G.keepPair j n e.1 e.2
  · simp [hkeep]
  by_cases hdiv : e.2 ∣ n
  · by_cases hcong : G.congruent n e.1 e.2
    · simp only [hkeep, not_false_eq_true, ↓reduceIte, sub_zero, hdiv,
        summand, hcong, and_self, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu]
      calc
        _ ≤ (u e.2 * |centered e.1 n|) * 1 * 1 * 1 := by
          gcongr
          · exact ha _ _
          · exact hf n hn'
          · exact hg _ (Nat.add_pos_left hn' _)
        _ ≤ _ := by simpa only [mul_one] using
                      mul_le_mul_of_nonneg_left (centered_le_envelope e.1 n) hu
    · have he := (abs_nonneg (centered e.1 n)).trans (centered_le_envelope e.1 n)
      simpa [hkeep, hdiv, hcong, summand] using mul_nonneg hu he
  · simp [hkeep, hdiv, summand]

def phasedNB (G : Stage2Graph.Data) (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) :=
  ∑ e, orientedPhase minus a e • orientedNB (G.label j) (G.forwardEdge j t) e

theorem phased_hs_le_wordMoment (G : Stage2Graph.Data) (j : ℕ) (minus : Bool)
    (a : G.binPairs j → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) :
    ∑ t ∈ range ⌊G.T j⌋₊, (⌊G.T j⌋₊ : ℝ)⁻¹ *
      hsSquared ((G.phasedNB j t minus a) ^ ⌊G.L⌋₊) ≤ G.wordMoment j :=
  nonbacktracking_hs_word_bound _ _ (fun _ _ => by positivity) _ _ minus a ha _

theorem exceptional_block_mass (G : Stage2Graph.Data) (j : ℕ) (minus : Bool)
    (a : G.binPairs j → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) {R T : ℝ} (hT : 0 < T)
    (hR : G.wordMoment j ≤ R ^ (2 * ⌊G.L⌋₊)) :
    (∑ _t ∈ (range ⌊G.T j⌋₊).filter (fun t => ∃ z : ℂ, T ≤ ‖z‖ ∧
      ∃ v, v ≠ 0 ∧ (G.phasedNB j t minus a).mulVec v = z • v), (⌊G.T j⌋₊ : ℝ)⁻¹) ≤
      (R / T) ^ (2 * ⌊G.L⌋₊) := by
  rw [div_pow]
  exact large_eigenvalue_origins _ _ (fun _ _ => by positivity) _ _ _ _ hT
    ((G.phased_hs_le_wordMoment j minus a ha).trans hR)

/-- Apply the unphased input once for all deterministic coefficients. Both
orientations share its constants and its threshold. -/
theorem phased_trace_and_deletion (input : OpenAI007WordwiseTraceAndCutInput) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ Ccut > (0 : ℝ),
    ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A → ∀ W : ℝ, 10 ≤ W →
    ∀ᶠ L : ℝ in Filter.atTop, ∀ G : Stage2Graph.Data, G.L = L → G.W = W → G.Admissible A →
      (∀ j ∈ G.bins, ∀ (minus : Bool) (a : G.binPairs j → ℂ), (∀ e, ‖a e‖ ≤ 1) →
        ∑ t ∈ range ⌊G.T j⌋₊, (⌊G.T j⌋₊ : ℝ)⁻¹ *
          hsSquared ((G.phasedNB j t minus a) ^ ⌊L⌋₊) ≤
            (G.K * (C₂ * sqrt W) ^ G.J) ^ (2 * ⌊L⌋₊)) ∧
      ∀ (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ), (∀ d q, ‖a d q‖ ≤ 1) →
        (∀ n, 0 < n → ‖f n‖ ≤ 1) → (∀ n, 0 < n → ‖g n‖ ≤ 1) →
        (∑ j ∈ G.bins, ‖G.binCorrelation j a f g false - G.binCorrelation j a f g true‖) ≤
          Ccut * G.S * G.V * (2 ^ G.J * (G.K⁻¹ + L ^ (-100 : ℝ) + exp (-2 * W * G.J)) +
            exp (-(L ^ (9/10 : ℝ)))) := by
  obtain ⟨C₁,h₁,C₂,h₂,Ccut,hcut,hinput⟩ := input.estimate
  refine ⟨C₁,h₁,C₂,h₂,Ccut,hcut,?_⟩
  intro A hA hA' W hW
  filter_upwards [hinput A hA hA' W hW] with L hL
  intro G hGL hGW hadm
  obtain ⟨htrace,hdel,_⟩ := hL G hGL hGW hadm
  constructor
  · intro j hj minus a ha
    simpa only [hGL] using (G.phased_hs_le_wordMoment j minus a ha).trans (htrace j hj)
  · intro a f g ha hf hg
    exact (sum_le_sum fun j _ =>
      G.complex_deletion_le_envelope j a f g ha hf hg ((exp_nonneg _).trans hadm.2.1)).trans hdel

end
end AllScalesEPSElliott.Stage2Graph.Data
