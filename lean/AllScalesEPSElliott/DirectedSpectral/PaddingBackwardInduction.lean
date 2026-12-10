import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.DirectedSpectral

open Finset

/-- Weight of a numerical word, following its successive departure sites.
The environment enters through fixed functions `step` and `edge`. -/
def paddingWord {Q X : Type*} (step : ℕ → X → Q → X) (edge : ℕ → X → Q → ℂ) :
    (m : ℕ) → ℕ → X → (Fin m → Q) → ℂ
  | 0, _, _, _ => 1
  | m+1, i, n, qs => edge i n (qs 0) * paddingWord step edge m (i+1)
      (step i n (qs 0)) (Fin.tail qs)

/-- Backward induction over all continuations, conditional on the current site. -/
theorem padding_word_sum_le {Q X : Type*} [Fintype Q] (step : ℕ → X → Q → X)
    (edge : ℕ → X → Q → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hrow : ∀ i n, ∑ q, ‖edge i n q‖ ≤ K) (m i : ℕ) (n : X) :
    ∑ qs : Fin m → Q, ‖paddingWord step edge m i n qs‖ ≤ K ^ m := by
  classical
  induction m generalizing i n with
  | zero => simp [paddingWord]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Q)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, paddingWord, Fin.cons_zero, Fin.tail_cons, Complex.norm_mul,
      ← Finset.mul_sum]
    calc
      _ ≤ ∑ q, ‖edge i n q‖ * K^m := sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_left (ih (i+1) (step i n q)) (norm_nonneg _)
      _ ≤ K^(m+1) := by
        rw [← sum_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right (hrow i n) (pow_nonneg hK m)

def paddingProduct (q : Finset ℕ) : ℕ := ∏ p ∈ q, p

/-- Relative to a fixed translated residue environment, inject padding mass only
when all its coordinates are active and its product with the tuple lies in the bin. -/
noncomputable def binWeight (Q : Finset ℕ) (origin : ℕ → ℤ) (lower upper : ℝ)
    (d : ℕ) (n : ℤ) (q : ↥Q.powerset) : ℝ :=
  let x := Real.log ((paddingProduct q * d : ℕ) : ℝ)
  if (∀ p ∈ (q : Finset ℕ), (p : ℤ) ∣ origin p + n) ∧ lower ≤ x ∧ x < upper
  then (4:ℝ) ^ (q : Finset ℕ).card / (5:ℝ) ^
      (Q.filter (fun p : ℕ => (p : ℤ) ∣ origin p + n)).card
  else 0

noncomputable def binDensity (Q : Finset ℕ) (origin : ℕ → ℤ) (lower upper : ℝ)
    (d : ℕ) (n : ℤ) : ℝ :=
  ∑ q : ↥Q.powerset, binWeight Q origin lower upper d n q

noncomputable def paddingEdge (Q : Finset ℕ) (origin : ℕ → ℤ)
    (lower upper L K : ℝ) (phase : ℕ → Finset ℕ → ℂ) (d : ℕ) (n : ℤ) (q : ↥Q.powerset) : ℂ :=
  if binDensity Q origin lower upper d n ≤ K/L ∧ ((q : Finset ℕ).card : ℝ) ≤ 100 * Real.log L
  then ((L * binWeight Q origin lower upper d n q : ℝ) : ℂ) * phase d q
  else 0

/-- Full padding sum of Lemma `q:padding-sum`. Every prime subset of the supplied
finite set is available. All steps use one fixed residue environment. Signs, phases,
initial site and tuple labels may be specified independently. -/
theorem padding_backward_induction (Q : Finset ℕ) (origin : ℕ → ℤ)
    (lower upper L K : ℝ) (hL : 0 < L) (hK : 0 ≤ K)
    (phase : ℕ → Finset ℕ → ℂ) (ha : ∀ d q, ‖phase d q‖ ≤ 1)
    (d : ℕ → ℕ) (sign : ℕ → ℤ) (h : ℤ) (m i : ℕ) (n : ℤ) :
    ∑ qs : Fin m → ↥Q.powerset, ‖paddingWord
      (fun k x (q : ↥Q.powerset) => x + sign k * h * (paddingProduct q : ℤ) * (d k : ℤ))
      (fun k => paddingEdge Q origin lower upper L K phase (d k)) m i n qs‖ ≤ K ^ m := by
  classical
  apply padding_word_sum_le _ _ K hK
  intro k x
  by_cases cut : binDensity Q origin lower upper (d k) x ≤ K/L
  · have hp (q : ↥Q.powerset) : 0 ≤ binWeight Q origin lower upper (d k) x q := by
      dsimp only [binWeight]
      split <;> positivity
    calc
      _ ≤ ∑ q : ↥Q.powerset, L * binWeight Q origin lower upper (d k) x q := by
        apply sum_le_sum
        intro q _
        unfold paddingEdge
        split
        · rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL.le (hp q))]
          exact mul_le_of_le_one_right (mul_nonneg hL.le (hp q)) (ha _ _)
        · simpa using mul_nonneg hL.le (hp q)
      _ ≤ _ := by
        rw [← mul_sum, mul_comm]
        exact (le_div_iff₀ hL).mp cut
  · simpa [paddingEdge, cut] using hK

end AllScalesEPSElliott.DirectedSpectral
