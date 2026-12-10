import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.ProductMeasure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

def omega (n : ℕ) : ℕ := n.primeFactors.card

def bigOmega (n : ℕ) : ℕ := ArithmeticFunction.cardFactors n

def tau (n : ℕ) : ℕ := n.divisors.card

/-- The part of a positive integer supported on primes at most `w`. -/
def smoothPart (w n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ w), p ^ n.factorization p

def roughPart (w n : ℕ) : ℕ := n / smoothPart w n

def bigOmegaAbove (w n : ℕ) : ℕ := bigOmega (roughPart w n)

noncomputable def additiveChar (α : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * α * n : ℝ) * Complex.I)

/-- Squared pretentious distance on primes at most the real cutoff. -/
noncomputable def squaredDistance (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - (f p * star (g p)).re) / p

/-- Count positive starting points, taking the difference in the integers. -/
noncomputable def countDiff (f : ℕ → ℕ) (x : ℝ) (m : ℤ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => (f (n+1) : ℤ) - f n = m)).card

noncomputable def countDiffOmega := countDiff omega
noncomputable def countDiffBigOmega := countDiff bigOmega
noncomputable def countEqOmega (x : ℝ) := countDiffOmega x 0
noncomputable def countEqBigOmega (x : ℝ) := countDiffBigOmega x 0
noncomputable def countEqTau (x : ℝ) := countDiff tau x 0

/-- On the interval (p^(-j-1),p^(-j)] the valuation is j, up to endpoints
of measure zero. Using u and 1-u gives the two disjoint nonzero tails. -/
noncomputable def valuationQuantile (p : ℕ) (u : ℝ) : ℕ :=
  ⌊-Real.log u / Real.log p⌋₊

def oddPart (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

noncomputable def oddDivisorProduct (w : ℕ) (u : ℕ → ↑unitInterval) (reflected : Bool) : ℕ :=
  ∏ p ∈ Nat.primesLE w,
    oddPart (valuationQuantile p (if reflected then 1 - (u p : ℝ) else (u p : ℝ)) + 1)

/-- Under independent uniform coordinates, the odd parts of the two products
agree at all sufficiently large prime cutoffs. The event is defined directly
on the infinite product space. -/
noncomputable def cTau : ℝ :=
  ((MeasureTheory.Measure.infinitePi (fun _ : ℕ => (MeasureTheory.volume :
      MeasureTheory.Measure ↑unitInterval))) {u | ∃ w₀ : ℕ, ∀ w ≥ w₀,
        oddDivisorProduct w u false = oddDivisorProduct w u true}).toReal

end AllScalesEPSElliott
