import AllScalesEPSElliott.Stage2Elliott.MovingCenteringPartial
import AllScalesEPSElliott.Stage2Elliott.MovingCenteringFull
import AllScalesEPSElliott.Stage2Elliott.MovingCenteringError

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real Filter
open scoped Classical
noncomputable section

private theorem separated_terms (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) :
    (∑ j ∈ G.bins,∑ e ∈ G.binPairs j,∑ t ∈ e.1.divisors, G.mainTerm f g j e.2 t (e.1/t)) =
      (∑ j ∈ G.bins,∑ e ∈ G.binPairs j,G.mainTerm f g j e.2 e.1 1) +
      ∑ j ∈ G.bins,∑ e ∈ G.binPairs j,∑ t ∈ e.1.divisors.filter (fun t => t≠e.1), G.mainTerm f g j e.2 t (e.1/t) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hd := (G.binPair_factors ha he).1.ne_zero
  have hsplit := sum_filter_add_sum_filter_not e.1.divisors (· = e.1)
    (fun t => G.mainTerm f g j e.2 t (e.1/t))
  rw [Finset.filter_eq',ite_eq_left (Nat.mem_divisors_self e.1 hd),sum_singleton,Nat.div_self (Nat.pos_of_ne_zero hd)] at hsplit
  exact hsplit.symm

/-- Moving full and partial centering for the actual graph. The first two errors are
from changing the prefix, the third from noncoprime factors, and the final term
uses the finite Fourier fourth moment and the short exponential-sum input. -/
theorem moving_centering_transfer (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L=L →
      G.Admissible A → 1000 ≤ A → 1 ≤ G.W → ∀ f g : ℕ → ℂ,
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      L ≤ exp (elliottMStar f G.X/40) →
      ‖(∑ j ∈ G.bins,G.binCorrelation j (graphPhase f g) f g false) -
        (G.fullDivisibilityMass f g:ℂ)*G.normalizedPrefix f g‖ ≤
        C*G.S*G.V*(G.η+G.X⁻¹+L^(-(98:ℝ))+
          G.l/G.η*2^G.J*(L^(-(1/20:ℝ))+G.h*L^(-(11/20:ℝ)))) := by
  obtain ⟨C,hC,hpartial⟩ := partial_centering_transfer hM hmrt
  refine ⟨C+808,by positivity,?_⟩
  filter_upwards [hpartial,centering_noncoprime_transfer] with L hpa her G A hGL ha hA hW f g hf hg hMstar
  subst L
  let B := ∑ j ∈ G.bins,G.binCorrelation j (graphPhase f g) f g false
  let F := ∑ j ∈ G.bins,∑ e ∈ G.binPairs j,G.mainTerm f g j e.2 e.1 1
  let P := ∑ j ∈ G.bins,∑ e ∈ G.binPairs j,∑ t ∈ e.1.divisors.filter (fun t => t≠e.1),
    G.mainTerm f g j e.2 t (e.1/t)
  let main := (G.fullDivisibilityMass f g:ℂ)*G.normalizedPrefix f g
  let R := G.l/G.η*2^G.J*(G.L^(-(1/20:ℝ))+G.h*G.L^(-(11/20:ℝ)))
  have hS : 0 ≤ G.S := prod_nonneg fun _ _ => by positivity
  have hV : 0 ≤ G.V := prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hη : 0 < G.η := exp_pos _
  have hx := (exp_pos _).trans_le ha.2.1
  have hLp := zero_lt_one.trans_le ha.1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have he := her G rfl ha hA hW f g hf hg
  rw [separated_terms G ha f g] at he
  change ‖B-(F+P)‖ ≤ _ at he
  have hfull := full_divisibility_transfer G ha f g hf hg
  change ‖F-main‖ ≤ _ at hfull
  have hp := hpa G rfl ha hA hW f g hf hg hMstar
  have hpart : ‖P‖ ≤ G.S*G.V*(C*R) := by
    convert hp using 1
    dsimp [R]
    ring
  change ‖B-main‖ ≤ (C+808)*G.S*G.V*(G.η+G.X⁻¹+G.L^(-(98:ℝ))+R)
  have hb : ‖B-main‖ ≤ ‖B-(F+P)‖+‖P‖+‖F-main‖ := by
    rw [show B-main=(B-(F+P)+P)+(F-main) by ring]
    exact (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
  apply (hb.trans (add_le_add (add_le_add he hpart) hfull)).trans
  rw [rpow_neg hLp.le,show G.L^(98:ℝ)=G.L^(98:ℕ) by norm_cast]
  have hz : (0:ℝ) ≤ (G.L^98)⁻¹ := by positivity
  have hb' : 808/G.L^98+C*R+(2*G.η+1/G.X) ≤
      (C+808)*(G.η+G.X⁻¹+(G.L^98)⁻¹+R) := by
    rw [div_eq_mul_inv,one_div]
    nlinarith only [mul_nonneg hC.le hz,mul_nonneg hC.le hη.le,mul_nonneg hC.le (inv_nonneg.mpr hx.le),
      hη.le,inv_nonneg.mpr hx.le,hR]
  linarith only [mul_le_mul_of_nonneg_left hb' (mul_nonneg hS hV)]

end
end AllScalesEPSElliott.Stage2Graph.Data
