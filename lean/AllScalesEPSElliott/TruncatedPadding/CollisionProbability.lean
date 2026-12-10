import AllScalesEPSElliott.TruncatedPadding.PrimeKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Topology

noncomputable section

private def tent (x : ℝ) := ∫ t in (0:ℝ)..2, (2-t)*cos (t*x)

private theorem tent_eq {x : ℝ} (hx : x ≠ 0) : tent x = 2*(sin x / x)^2 := by
  let F (t : ℝ) := (2-t)*sin (t*x)/x - cos (t*x)/x^2
  have hd (t : ℝ) : HasDerivAt F ((2-t)*cos (t*x)) t := by
    have hm : HasDerivAt (fun y => y*x) x t := by simpa using (hasDerivAt_id t).mul_const x
    convert (((((hasDerivAt_const t (2:ℝ)).sub (hasDerivAt_id t)).mul
      ((Real.hasDerivAt_sin (t*x)).comp t hm)).div_const x).sub
      (((Real.hasDerivAt_cos (t*x)).comp t hm).div_const (x^2))) using 1
    all_goals try rfl
    dsimp
    field_simp
    ring
  rw [tent, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [F, Real.cos_two_mul_eq_one_sub, div_pow]
  ring

private theorem tent_majorizes (x : ℝ) : (if |x| ≤ 1 then (1 : ℝ) else 0) ≤ tent x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [abs_zero, zero_le_one, ↓reduceIte, tent, mul_zero, Real.cos_zero, mul_one]
    have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 2 := continuous_id.intervalIntegrable ..
    have hc : IntervalIntegrable (fun _ : ℝ => (2:ℝ)) volume 0 2 := intervalIntegrable_const
    rw [intervalIntegral.integral_sub hc hi, intervalIntegral.integral_const, integral_id]
    norm_num
  rw [tent_eq hx]
  by_cases h : |x| ≤ 1
  · simp only [h, ↓reduceIte]
    have ha := abs_pos.mpr hx
    have hu : |x|^3 ≤ |x| := by
      calc
        _ = |x| * |x|^2 := by ring
        _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha.le h) ha.le
        _ = _ := mul_one _
    have hsin : (5/6:ℝ) ≤ sin |x| / |x| :=
      (le_div_iff₀ ha).mpr (by linarith only [Real.sin_ge_sub_cube ha.le, hu])
    have hh : sin |x| / |x| = sin x / x := by
      rcases le_or_gt 0 x with hx | hx <;> simp [abs_of_nonneg, abs_of_neg, *]
    rw [hh] at hsin
    nlinarith only [sq_nonneg (sin x / x - 5/6), hsin]
  · simp [h, sq_nonneg]

/-- A finite positive law with nonnegative cosine transform has its small-ball probability
controlled by the transform integral. Integrating the triangular kernel prevents cancellation
from points outside the ball. -/
theorem cosine_smallBall {ι : Type*} [Fintype ι] (w X : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {φ : ℝ → ℝ} (hφ : ∀ t, ∑ i, w i * cos (t * X i) = φ t)
    (hn : ∀ t, 0 ≤ φ t) :
    (∑ i, if |X i| ≤ 1 then w i else 0) ≤ ∫ t in (-2:ℝ)..2, φ t := by
  have hc : Continuous φ := by
    rw [show φ = _ from funext (fun t => (hφ t).symm)]
    fun_prop
  have he (t : ℝ) : φ (-t) = φ t := by simp [← hφ, neg_mul]
  have hsym : (∫ t in (-2:ℝ)..0, φ t) = ∫ t in (0:ℝ)..2, φ t := by
    simpa only [he, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 2) (f := φ)).symm
  have hhi : (∫ t in (0:ℝ)..2, (2-t)*φ t) ≤ ∫ t in (0:ℝ)..2, 2*φ t :=
    intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (fun t ht => mul_le_mul_of_nonneg_right (by linarith only [ht.1] : 2-t ≤ 2) (hn t))
  calc
    _ ≤ ∑ i, w i * tent (X i) := Finset.sum_le_sum fun i _ => by
      convert mul_le_mul_of_nonneg_left (tent_majorizes (X i)) (hw i) using 1
      split <;> simp
    _ = ∫ t in (0:ℝ)..2, (2-t)*φ t := by
      simp only [tent, ← intervalIntegral.integral_const_mul, ← hφ, Finset.mul_sum]
      rw [← intervalIntegral.integral_finsetSum (fun i _ => by
        apply Continuous.intervalIntegrable; fun_prop)]
      exact intervalIntegral.integral_congr fun t _ =>
        Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := hhi
    _ = _ := by rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-2) 0) (hc.intervalIntegrable 0 2),
      hsym, two_mul]

/-- Independent prime availability under the size-biased site law. -/
def siteProbability (p : ℕ) (s : Bool) : ℝ := if s then 5/((p:ℝ)+4) else (p-1 : ℝ)/(p+4)

/-- Given the site, each available prime is independently selected with probability 4/5. -/
def selectProbability (s v : Bool) : ℝ :=
  if s then (if v then 4/5 else 1/5) else (if v then 0 else 1)

private def step (p : ℕ) (u : Bool) : ℝ := if u then log p else 0

private theorem local_char (p : ℕ) (t : ℝ) :
    (∑ s : Bool, ∑ u : Bool, ∑ v : Bool,
      ((siteProbability p s * selectProbability s u * selectProbability s v : ℝ) : ℂ) *
      Complex.exp (((t*(step p u-step p v):ℝ):ℂ)*Complex.I)) =
      ((1 - 8/(5*((p:ℝ)+4))*(1-cos (t*log p)):ℝ):ℂ) := by
  have hn : ((p:ℂ)+4) ≠ 0 := by exact_mod_cast (by positivity : (p:ℝ)+4 ≠ 0)
  simp [siteProbability, selectProbability, step, Complex.exp_mul_I]
  field_simp
  ring

def sampleLog {Q : Finset ℕ} (u : Q → Bool) : ℝ := ∑ p : Q, step p (u p)

abbrev PaddingSamples (Q : Finset ℕ) := (Q → Bool) × (Q → Bool) × (Q → Bool)

def sampleWeight {Q : Finset ℕ} (x : PaddingSamples Q) : ℝ :=
  ∏ p : Q, siteProbability p (x.1 p) * selectProbability (x.1 p) (x.2.1 p) *
    selectProbability (x.1 p) (x.2.2 p)

private theorem sampleWeight_nonneg {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (x : PaddingSamples Q) :
    0 ≤ sampleWeight x := by
  apply Finset.prod_nonneg
  intro p _
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (hQ p p.2).one_le
  simp only [siteProbability, selectProbability]
  split_ifs <;> positivity [sub_nonneg.mpr hp]

private theorem sample_characteristic (Q : Finset ℕ) (t : ℝ) :
    (∑ x : PaddingSamples Q, sampleWeight x * cos (t*(sampleLog x.2.1 - sampleLog x.2.2))) =
      paddingCharacteristic Q t := by
  let H (p : Q) (s u v : Bool) : ℂ :=
    ((siteProbability p s * selectProbability s u * selectProbability s v : ℝ) : ℂ) *
      Complex.exp (((t*(step p u-step p v):ℝ):ℂ)*Complex.I)
  have hterm (s u v : Q → Bool) : (∏ p : Q, H p (s p) (u p) (v p)) =
      (sampleWeight (s,u,v) : ℂ) * Complex.exp (((t*(sampleLog u - sampleLog v):ℝ):ℂ)*Complex.I) := by
    unfold H
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · simp [sampleWeight]
    · congr 1
      unfold sampleLog
      push_cast
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have hc : (∑ x : PaddingSamples Q, (sampleWeight x : ℂ) *
      Complex.exp (((t*(sampleLog x.2.1 - sampleLog x.2.2):ℝ):ℂ)*Complex.I)) =
        (paddingCharacteristic Q t : ℂ) := by
    simp only [Fintype.sum_prod_type]
    simp_rw [← hterm, ← Fintype.prod_sum]
    have h2 (s : Q → Bool) := Fintype.prod_sum
      (fun (p : Q) (u : Bool) => ∑ v : Bool, H p (s p) u v)
    simp_rw [← h2]
    rw [← Fintype.prod_sum (fun (p : Q) (s : Bool) => ∑ u : Bool, ∑ v : Bool, H p s u v)]
    simp only [H, local_char]
    simp [paddingCharacteristic]
    exact Finset.prod_attach Q (fun x : ℕ => (1 : ℂ) - 8 / (5 * ((x:ℂ) + 4)) *
      (1 - Complex.cos ((t:ℂ) * Complex.log (x:ℂ))))
  have hh := congrArg Complex.re hc
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re] using hh

theorem padding_difference_smallBall (h : ModFiveThetaInput) (C : ℕ) (hC : C ≠ 0) :
    ∃ K > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ l : ℕ,
      (∀ p : ℕ, p.Prime → p ∣ l → (p:ℝ) ≤ L^C) → let Q := paddingPrimes L C l
      (∑ x : PaddingSamples Q, if |sampleLog x.2.1 - sampleLog x.2.2| ≤ 1 then sampleWeight x else 0)
        ≤ K/L := by
  obtain ⟨K,hK,he⟩ := paddingCharacteristic_integral h C hC
  refine ⟨K,hK,he.mono ?_⟩
  intro L hL l hl
  let Q := paddingPrimes L C l
  exact (cosine_smallBall (ι := PaddingSamples Q) sampleWeight (fun x => sampleLog x.2.1 - sampleLog x.2.2)
    (sampleWeight_nonneg (fun _ hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1))
    (sample_characteristic Q) (paddingCharacteristic_nonneg Q)).trans (hL l hl)

def tiltedSiteWeight {Q : Finset ℕ} (s : Q → Bool) : ℝ := ∏ p : Q, siteProbability p (s p)

def conditionalWeight {Q : Finset ℕ} (s u : Q → Bool) : ℝ :=
  ∏ p : Q, selectProbability (s p) (u p)

theorem conditionalWeight_sum {Q : Finset ℕ} (s : Q → Bool) :
    ∑ u, conditionalWeight s u = 1 := by
  unfold conditionalWeight
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun p _ => ?_
  cases h : s p <;> norm_num [selectProbability]

theorem tiltedSiteWeight_sum (Q : Finset ℕ) : ∑ s : Q → Bool, tiltedSiteWeight s = 1 := by
  unfold tiltedSiteWeight
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun p _ => ?_
  simp [siteProbability]
  field_simp
  ring

private def slot {Q : Finset ℕ} (d : ℕ) (η : ℝ) (u : Q → Bool) :=
  ⌊(log d + sampleLog u) / η⌋₊

/-- The conditional mass of bin j under independent selection of available primes. -/
def paddingBinProbability {Q : Finset ℕ} (d : ℕ) (η : ℝ) (s : Q → Bool) (j : ℕ) : ℝ :=
  ∑ u, if slot d η u = j then conditionalWeight s u else 0

private theorem slot_close {Q : Finset ℕ} {d : ℕ} {η : ℝ} (hη : 0 < η)
    (hle : η ≤ 1) {u v : Q → Bool} (h : slot d η u = slot d η v) :
    |sampleLog u - sampleLog v| ≤ 1 := by
  have hh (z : Q → Bool) : 0 ≤ (log d + sampleLog z) / η := by
    apply div_nonneg _ hη.le
    apply add_nonneg (Real.log_natCast_nonneg d)
    refine Finset.sum_nonneg (fun p _ => ?_)
    unfold step
    split <;> simp [Real.log_natCast_nonneg]
  have lo (z : Q → Bool) := (le_div_iff₀ hη).mp (Nat.floor_le (hh z))
  have hi (z : Q → Bool) := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one ((log d+sampleLog z)/η))
  change ⌊(log d+sampleLog u)/η⌋₊ = ⌊(log d+sampleLog v)/η⌋₊ at h
  rw [abs_le]
  constructor
  · have hu := lo u
    rw [h] at hu
    linarith only [hu, hi v, hle]
  · have hu := hi u
    rw [h] at hu
    linarith only [hu, lo v, hle]

private theorem collision_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (d : ℕ) {η : ℝ} (hη : 0 < η) (hle : η ≤ 1) (bins : Finset ℕ) :
    (∑ s : Q → Bool, tiltedSiteWeight s * ∑ j ∈ bins, (paddingBinProbability d η s j)^2) ≤
      ∑ x : PaddingSamples Q, if |sampleLog x.2.1 - sampleLog x.2.2| ≤ 1 then sampleWeight x else 0 := by
  have hw (s u v : Q → Bool) :
      sampleWeight (s,u,v) = tiltedSiteWeight s * conditionalWeight s u * conditionalWeight s v := by
    simp only [sampleWeight, tiltedSiteWeight, conditionalWeight, Finset.prod_mul_distrib]
  have he (s : Q → Bool) (j : ℕ) :
      tiltedSiteWeight s * (paddingBinProbability d η s j)^2 =
        ∑ u : Q → Bool, ∑ v : Q → Bool,
          if slot d η u = j ∧ slot d η v = j then sampleWeight (s,u,v) else 0 := by
    unfold paddingBinProbability
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases hu : slot d η u = j <;> by_cases hv : slot d η v = j <;> simp [hu,hv,hw,mul_assoc]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro s _
  rw [Finset.mul_sum]
  simp_rw [he, Finset.sum_comm (s := bins) (t := (univ : Finset (Q → Bool)))]
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  by_cases hu : slot d η u = slot d η v
  · have hnear := slot_close hη hle hu
    simp [hu,hnear,eq_comm]
    split <;> simp [sampleWeight_nonneg hQ]
  · have hh (j : ℕ) : ¬(slot d η u = j ∧ slot d η v = j) := fun h => hu (h.1.trans h.2.symm)
    simp only [hh, ↓reduceIte, Finset.sum_const_zero]
    split <;> simp [sampleWeight_nonneg hQ]

/-- Anti-concentration of the actual bin masses, with constants independent of the bin width,
the centered divisor, the retained collection of bins, and the smooth modulus. -/
theorem paddingBin_antiConcentration (h : ModFiveThetaInput) (C : ℕ) (hC : C ≠ 0) :
    ∃ K > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ l : ℕ,
      (∀ p : ℕ, p.Prime → p ∣ l → (p:ℝ) ≤ L^C) → let Q := paddingPrimes L C l
      ∀ (d : ℕ) (η : ℝ), 0 < η → η ≤ 1 → ∀ bins : Finset ℕ,
      (∑ s : Q → Bool, tiltedSiteWeight s * ∑ j ∈ bins, (paddingBinProbability d η s j)^2)
        ≤ K/L := by
  obtain ⟨K,hK,he⟩ := padding_difference_smallBall h C hC
  refine ⟨K,hK,he.mono ?_⟩
  intro L hL l hl
  dsimp only
  intro d η hη hle bins
  exact (collision_le (Q := paddingPrimes L C l)
    (fun _ hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1) d hη hle bins).trans (hL l hl)

end
end AllScalesEPSElliott
