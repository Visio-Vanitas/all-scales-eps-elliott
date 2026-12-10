import AllScalesEPSElliott.Defs
import AllScalesEPSElliott.Stage2Elliott.ArithmeticGraph
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Filter Real
open scoped Topology

noncomputable section

def primeMass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (p : ℝ)⁻¹

def primesTo (x : ℝ) : Finset ℕ := Nat.primesLE ⌊x⌋₊

def thetaModFive (ones : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ (primesTo x).filter (fun p => decide (p % 5 = 1) = ones), log p

/-- Fixed-modulus prime number theorem, as in Koukoulopoulos, *The Distribution
of Prime Numbers*, Thm 12.1, DOI 10.1090/gsm/203 (specialized to modulus 5). -/
structure ModFiveThetaInput : Prop where
  estimate : ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ ones : Bool,
    |thetaModFive ones x - (if ones then 1/4 else 3/4) * x| ≤
      B * x * exp (-c * √(log x))

/-- Mertens' reciprocal-prime estimate, *Ein Beitrag zur analytischen
Zahlentheorie*, DOI 10.1515/crll.1874.78.46. -/
structure MertensInput : Prop where
  estimate : ∃ M : ℝ, ∃ B > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
    |primeMass (primesTo x) - log (log x) - M| ≤ B / log x

def archPhase (t : ℝ) (n : ℕ) : ℂ := Complex.exp ((t * log n : ℝ) * Complex.I)

def twistedChar {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * archPhase t n

def mrtQ (X H : ℝ) : ℝ := min ((log X) ^ (1 / 125 : ℝ)) ((log H) ^ 5)

def mrtDistance (f : ℕ → ℂ) (X Q : ℝ) : ℝ :=
  sInf {v | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧ ∃ χ : DirichletCharacter ℂ q,
    ∃ t : ℝ, |t| ≤ X ∧ v = squaredDistance f (twistedChar χ t) X}

def shortSum (f : ℕ → ℂ) (α H x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x+H⌋₊, f n * additiveChar α n

/-- Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*,
arXiv:1503.05121v3, Thm 1.7. One frequency is fixed throughout the integral. -/
structure MRTShortExponentialInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
    f 1 = 1 → (∀ n, 0 < n → ‖f n‖ ≤ 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b) →
    ∀ α : ℝ, (∫ x in (0 : ℝ)..X, ‖shortSum f α H x‖) ≤ B * H * X *
      (exp (-mrtDistance f X (mrtQ X H) / 20) +
        log (log H) / log H + 1 / (log X) ^ (1 / 700 : ℝ))

def vkBand (X : ℝ) : Finset ℕ :=
  (primesTo (X/2)).filter (fun p => exp ((log X) ^ (3/4 : ℝ)) ≤ (p : ℝ))

def pntBand (X : ℝ) : Finset ℕ :=
  (primesTo (X/2)).filter (fun p => exp ((log X) ^ (1/2 : ℝ)) < (p : ℝ))

/-- Prime-sum consequence of Coleman's zero-free region (Thm 2,
DOI 10.1112/S0025579300013000) with Siegel's theorem and Perron summation.
See arXiv:2512.01739v2 §4.1 for the prime-sum argument. -/
structure ColemanVKPrimeSumInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ q : ℕ,
    0 < q → (q : ℝ) ≤ (log (2 * X^2)) ^ (1/125 : ℝ) →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X^2 →
    χ ≠ 1 ∨ 2 * log (log X) ≤ |t| →
    ‖∑ p ∈ vkBand X, twistedChar χ t p / (p : ℂ)‖ ≤ B

/-- Classical prime number theorem followed by partial summation; the
intermediate-frequency estimate in arXiv:2512.01739v2 §4.1. -/
structure ClassicalPNTPrimeSumInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ t : ℝ,
    (log X) ^ (-(1/2) : ℝ) ≤ |t| → |t| < 2 * log (log X) →
    ‖∑ p ∈ pntBand X, archPhase t p / (p : ℂ)‖ ≤ B

/-- The dimension-two fundamental sieve lemma, specialized to at most two
forbidden classes per prime. This is the interval-remainder version of
Friedlander–Iwaniec, *Opera de Cribro*, Theorem 6.12, DOI 10.1090/coll/057.
The divisibility-count remainders must be supplied for the actual set. -/
structure FundamentalSieveLemmaInput : Prop where
  estimate : ∃ C > (0 : ℝ), ∀ (z D X : ℝ) (K : Finset ℤ) (bad : ℕ → Finset ℕ),
    2 ≤ z → z < D → 0 < X →
    (∀ p ∈ primesTo z, (bad p).card ≤ min 2 (p-1) ∧ ∀ a ∈ bad p, a < p) →
    (∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, (p : ℝ) ≤ z) → (d : ℝ) < D →
      let ν := ∏ p ∈ d.primeFactors, ((bad p).card : ℝ)
      |((K.filter (fun n => ∀ p ∈ d.primeFactors, (n % (p : ℤ)).toNat ∈ bad p)).card : ℝ) -
        X * ν / d| ≤ ν) →
    let V := ∏ p ∈ primesTo z, (1 - ((bad p).card : ℝ)/p)
    |((K.filter (fun n => ∀ p ∈ primesTo z, (n % (p : ℤ)).toNat ∉ bad p)).card : ℝ) -
      X * V| ≤ C * (X * V * exp (-(log D / log z)) + D * log D)

/-- One-integer Rankin bound for its smooth part. See the estimates used in
Tao–Teräväinen, arXiv:2512.01739v2, §§4.2 and 4.5, and de Bruijn,
DOI 10.1016/S1385-7258(51)50008-2, for the classical smooth-number estimate.
The threshold T and the smoothness cutoff z are separate parameters. -/
structure SmoothNumberTailInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (N z : ℕ) (T : ℝ),
    2 ≤ z → (z : ℝ) ≤ T → T ≤ N →
    (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ) ≤
      B * N * exp (-c * log T / log z)

/-- OpenAI 007, quantitative §§02–06, commit 231fff3d. The word majorant comes
from the proof of q:trace before summing the signed words. The bounds below use
the moving-parameter, skipped-band extension audited in §§5–6 of the Stage 2
report. The last inequality is the integer finite-law estimate for translated
truncated site weights used in q:testing. -/
structure OpenAI007WordwiseTraceAndCutInput : Prop where
  estimate : ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ Ccut > (0 : ℝ),
    ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A → ∀ W : ℝ, 10 ≤ W →
    ∀ᶠ L : ℝ in atTop, ∀ G : Stage2Graph.Data, G.L = L → G.W = W → G.Admissible A →
      (∀ j ∈ G.bins, G.wordMoment j ≤
        (G.K * (C₂ * sqrt W) ^ G.J) ^ (2 * ⌊L⌋₊)) ∧
      (∑ j ∈ G.bins, G.deletedEnvelope j) ≤ Ccut * G.S * G.V *
        (2 ^ G.J * (G.K⁻¹ + L ^ (-100 : ℝ) + exp (-2 * W * G.J)) +
          exp (-(L ^ (9/10 : ℝ)))) ∧
      ∀ j ∈ G.bins, ∀ i : Fin G.M,
        let N := ⌊G.T j⌋₊
        (∑ t ∈ Finset.range N,
          let n : ℤ := Stage2Graph.Data.blockSite t i.val
          if (Stage2Graph.Data.degree G.Q n : ℝ) ≤ 400 * log L then G.siteWeight n else 0) ≤
            2 * (N : ℝ) * G.S

end

end AllScalesEPSElliott
