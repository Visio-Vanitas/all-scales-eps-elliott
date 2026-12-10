import AllScalesEPSElliott.LowFrequency.TauArithmeticCRT
import AllScalesEPSElliott.LowFrequency.TauArithmeticSmoothedCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Filter Real MeasureTheory
open scoped Classical

noncomputable section

private theorem above_mul {a b : ℕ} (w : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmegaAbove w (a*b) = bigOmegaAbove w a + bigOmegaAbove w b := by
  have val (n : ℕ) : bigOmegaAbove w n =
      (n.factorization.filter (w < ·)).sum (fun _ k => k) := by
    rw [bigOmegaAbove_factor_sum,Finsupp.sum_filter_index]
    rfl
  rw [val,val,val,Nat.factorization_mul ha hb,Finsupp.filter_add]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

def tauRoughPhase (w : ℕ) (a : ℝ) (n : ℕ) : ℂ := additiveChar a (bigOmegaAbove w n)

theorem tauRoughPhase_multiplicative (w : ℕ) (a : ℝ) :
    IsOneBoundedMultiplicative (tauRoughPhase w a) := by
  refine ⟨?_,?_,?_⟩
  · simp [tauRoughPhase,bigOmegaAbove_factor_sum,additiveChar]
  · intro n _
    exact (Complex.norm_exp_ofReal_mul_I _).le
  · intro u v hu hv _
    simp only [tauRoughPhase, above_mul w hu.ne' hv.ne', additiveChar, Nat.cast_add,Int.cast_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem tauRoughPhase_prime {w p : ℕ} (a : ℝ) (hp : p.Prime) (hw : w < p) :
    tauRoughPhase w a p = additiveChar a 1 := by
  rw [tauRoughPhase,bigOmegaAbove_factor_sum,hp.primeFactors, Finset.filter_singleton, ite_eq_left hw]
  simp [hp.factorization_self]

private theorem char_subtract (a : ℝ) (x y : ℤ) :
    additiveChar a (x-y) = additiveChar a x * additiveChar (-a) y := by
  simp only [additiveChar, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Arithmetic high-frequency estimate in the form consumed by the tau class
reduction. The sums here are unnormalized dyadic progression sums. -/
def tauProgressionEstimate (N w : ℕ) (R E : ℝ) : Prop :=
  ∀ a : ℝ, 1/R ≤ |a| → |a| ≤ 1/2 → ∀ l : ℕ, 0 < l → (l:ℝ) ≤ exp (4*R) →
    ∀ t < l, ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      (∀ p : ℕ, p.Prime → w < p → f p = additiveChar a 1) →
      ‖∑ n ∈ Ico N (2*N), if n ≡ t [MOD l] then f n*g (n+1) else 0‖ ≤ E

theorem tau_odd_retained_card (w : ℕ) (T H : ℝ) :
    (tauOddRetained w T H).card ≤ ⌊T⌋₊^2 := by
  apply (card_le_card (t:=tauClasses T H) ?_).trans (tauClasses_card_le T H)
  intro j hj
  exact (tauRetainedPairs_class (mem_filter.mp hj).1).2 (mem_filter.mp hj).2

/-- Uniform bound on a single odd-matching class, including both smooth gates and
all Möbius coefficients. -/
theorem tau_retained_phase_correlation {N w : ℕ} {R H E a : ℝ}
    (hN : 0 < N) (hE : 0 ≤ E) (hAP : tauProgressionEstimate N w R E)
    (ha : 1/R ≤ |a|) (ha' : |a| ≤ 1/2)
    {j : ℕ × ℕ} (hj : j ∈ tauOddRetained w (exp R) H) :
    ‖∑ n ∈ Ico N (2*N), if dyadicSmoothPair w n = j then
        additiveChar a (tauRoughDifference w n) else 0‖ ≤ H^2*E := by
  obtain ⟨d,e⟩ := j
  have hr := (mem_filter.mp hj).1
  obtain ⟨hm,hsel⟩ := tauRetainedPairs_class hr
  obtain ⟨hi,_,hdH,heH⟩ := mem_filter.mp hr
  obtain ⟨hdT,heT⟩ := mem_product.mp hi
  have hdR := (Nat.le_floor_iff (exp_pos R).le).mp (mem_Icc.mp hdT).2
  have heR := (Nat.le_floor_iff (exp_pos R).le).mp (mem_Icc.mp heT).2
  have hs := tau_smooth_class_from_progressions hN hm (tauRoughPhase w (-a)) (tauRoughPhase w a) hE
  have heq (n : ℕ) : (if dyadicSmoothPair w n = (d,e) then additiveChar a (tauRoughDifference w n) else 0) =
      (if smoothPart w n = d ∧ smoothPart w (n+1) = e then
        tauRoughPhase w (-a) n * tauRoughPhase w a (n+1) else 0) := by
    simp only [dyadicSmoothPair, Prod.mk.injEq, tauRoughDifference, char_subtract, tauRoughPhase, mul_comm]
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans hdH
  simp_rw [heq]
  refine (hs ?_).trans (mul_le_mul_of_nonneg_right (by rw [pow_two]; gcongr) hE)
  intro l hl hld t ht
  have hl' : (l:ℝ) ≤ (d:ℝ)^2 * (e:ℝ)^2 := by
    exact_mod_cast Nat.le_of_dvd (mul_pos (pow_pos (Nat.pos_of_ne_zero hm.1) _)
      (pow_pos (Nat.pos_of_ne_zero hm.2.1) _)) hld
  have hbound : (l:ℝ) ≤ exp (4*R) := by
    apply hl'.trans
    calc (d:ℝ)^2 * (e:ℝ)^2 ≤ (exp R)^2 * (exp R)^2 := by gcongr
         _ = exp (4*R) := by rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  exact hAP (-a) (by simpa only [abs_neg] using ha) (by simpa only [abs_neg] using ha') l hl hbound t ht _ _
    (coprimeGate_multiplicative (tauRoughPhase_multiplicative w (-a)) _)
    (coprimeGate_multiplicative (tauRoughPhase_multiplicative w a) _) (fun p hp hwp =>
      (coprimeGate_unused_large_prime hp hwp _).trans (tauRoughPhase_prime (-a) hp hwp))

end
end AllScalesEPSElliott
