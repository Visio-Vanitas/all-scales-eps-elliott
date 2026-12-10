import AllScalesEPSElliott.LowFrequency.TauArithmeticJointLaw
import AllScalesEPSElliott.LowFrequency.DyadicSmoothing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset MeasureTheory Filter Real
open scoped Classical SchwartzMap FourierTransform

noncomputable section

def tauRoughDifference (w n : ℕ) : ℤ := (bigOmegaAbove w (n+1):ℤ) - bigOmegaAbove w n

private theorem band_count {w z : ℕ} (n : ℕ) :
    primeBandCount .total (z.primesLE \ w.primesLE) n = bigOmegaBand w z n := by
  let S := n.primeFactors.filter (fun p => w < p ∧ p ≤ z)
  have hs : S ⊆ z.primesLE \ w.primesLE := by
    intro p hp
    obtain ⟨hp,hw,hz⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hz,Nat.prime_of_mem_primeFactors hp⟩,
      fun h => hw.not_ge (Nat.mem_primesLE.mp h).1⟩
  apply (sum_subset hs (fun p hp hnot => ?_)).symm
  apply Finsupp.notMem_support_iff.mp
  intro h
  obtain ⟨hz,hw⟩ := mem_sdiff.mp hp
  exact hnot (mem_filter.mpr ⟨h,lt_of_not_ge (fun hle =>
    hw (Nat.mem_primesLE.mpr ⟨hle,Nat.prime_of_mem_primeFactors h⟩)),(Nat.mem_primesLE.mp hz).1⟩)

private theorem rough_difference_error {w z n : ℕ} (hwz : w ≤ z) (hz : 1 < z) (hn : 0 < n) :
    |(tauRoughDifference w n : ℝ) - (primeBandDifference .total (z.primesLE \ w.primesLE) n : ℝ)| ≤
      log ((n:ℝ)+1)/log z := by
  have h₀ := bigOmegaAbove_log_bound hz hn.ne'
  have h₁ := bigOmegaAbove_log_bound hz (Nat.succ_ne_zero n)
  have hlt := log_le_log (by exact_mod_cast hn : (0:ℝ)<n) (by linarith : (n:ℝ)≤n+1)
  have h₂ := h₀.trans (div_le_div_of_nonneg_right hlt (log_nonneg (by exact_mod_cast hz.le)))
  rw [tauRoughDifference, primeBandDifference, band_count, band_count,
    bigOmegaAbove_band_add hwz (Nat.succ_ne_zero n), bigOmegaAbove_band_add hwz hn.ne']
  push_cast at h₁ ⊢
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) (bigOmegaAbove z n),
    Nat.cast_nonneg (α:=ℝ) (bigOmegaAbove z (n+1))]

/-- Evaluate the test for the smooth pair of n when that pair is retained. -/
def tauClassTest {E : Type*} [Zero E] (w : ℕ) (S : Finset (ℕ × ℕ))
    (G : ℕ × ℕ → ℤ → E) (n : ℕ) (k : ℤ) : E :=
  if dyadicSmoothPair w n ∈ S then G (dyadicSmoothPair w n) k else 0

/-- Smoothed dyadic arithmetic sum for a finite family of small-prime classes. The
large-prime perturbation is paid against the independent band envelope. -/
theorem tau_class_smoothing_reduction (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput)
    (η : 𝓢(ℝ,ℂ)) :
    ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ {N z w : ℕ} {v R : ℝ}, 1 < (N:ℝ) →
    8 ≤ v → v ≤ log N/4 → 2 ≤ z → (z:ℝ) ≤ N^(1/v^2:ℝ) → w ≤ z → 1 ≤ R →
    ∀ {ε P : ℝ}, 0 ≤ ε → ε ≤ 1 → log (2*N)/(log z*R) ≤ ε → 0 ≤ P →
    ∀ (S : Finset (ℕ × ℕ)), (∀ j ∈ S, admissibleSmoothPair w j) →
    let M := primeModelSum .total (fun p : ↥(z.primesLE \ w.primesLE) => (p:ℕ))
    (∀ k, M.real {k} ≤ P) →
    ‖(∑ n ∈ Ico N (2*N), tauClassTest w S
      (fun j k => smoothingKernel η R ((k:ℝ)-tauClassShift j)) n (tauRoughDifference w n)) -
      (N:ℂ)*(∑ j ∈ S, (smoothPairModelMass w j:ℂ)*smoothedPointMass M η R (tauClassShift j))‖ ≤
        K*N*(exp (-c*v)+ε*P) := by
  obtain ⟨A,hA,c,hc,H⟩ := tau_joint_band_test hF hT
  obtain ⟨D,hD,hpert⟩ := smoothingKernel_perturb η
  let B := SchwartzMap.seminorm ℝ 0 0 (𝓕 η)
  have hB : 0 ≤ B := by apply apply_nonneg
  let K := A*B + D*(4+A) + 1
  refine ⟨K,by dsimp [K]; positivity,c,hc,?_⟩
  intro N z w v R hN hv hvN hz hzc hwz hR ε P hε hε1 hs hP S hS M hcap
  let band := z.primesLE \ w.primesLE
  let b := primeBandDifference .total band
  let φ (j : ℕ × ℕ) (k : ℤ) := smoothingKernel η R ((k:ℝ)-tauClassShift j)
  let E (j : ℕ × ℕ) (k : ℤ) := latticeEnvelope R (k-tauClassShift j)
  let I := Ico N (2*N)
  have hprob (p : band) : IsProbabilityMeasure (jumpLaw .total ((p:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE (mem_sdiff.mp p.2).1))
  have : IsProbabilityMeasure M := by
    unfold M primeModelSum independentJumpLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hk (j k) : ‖φ j k‖ ≤ B := by
    dsimp [φ,smoothingKernel]
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hp).mpr hR)).trans
      (SchwartzMap.norm_le_seminorm ℝ _ _)
  have HT := H hN hv hvN hz hzc hwz S hS φ hB (fun j _ => hk j)
  simp only [sum_ite_eq] at HT
  change ‖(∑ n ∈ I, tauClassTest w S φ n (b n)) -
    (N:ℂ)*(∑ j ∈ S, (smoothPairModelMass w j:ℂ)*∫ k, φ j k ∂M)‖ ≤ _ at HT
  simp only [φ, integral_smoothingKernel_eq M η hR] at HT
  have HE := H hN hv hvN hz hzc hwz S hS (fun j k => (E j k:ℂ)) (by norm_num : (0:ℝ)≤1)
    (fun j _ k => by
      change ‖((latticeEnvelope R (k-tauClassShift j):ℝ):ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (latticeEnvelope_range hR _).1]
      exact (latticeEnvelope_range hR _).2)
  have hecast (n) : tauClassTest w S (fun j k => (E j k:ℂ)) n (b n) =
      (tauClassTest w S E n (b n):ℝ) := by unfold tauClassTest; split <;> simp
  simp only [one_mul, sum_ite_eq] at HE
  change ‖(∑ n ∈ I, tauClassTest w S (fun j k => (E j k:ℂ)) n (b n)) -
    (N:ℂ)*(∑ j ∈ S,(smoothPairModelMass w j:ℂ)*∫ k, (E j k:ℂ) ∂M)‖ ≤ _ at HE
  simp only [hecast, integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at HE
  have heM : (∑ j ∈ S,smoothPairModelMass w j*∫ k, E j k ∂M) ≤ 4*P := by
    calc _ ≤ ∑ j ∈ S,smoothPairModelMass w j*(4*P) := sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (integral_latticeEnvelope_le M hR hP hcap _) measureReal_nonneg
         _ = _ := (sum_mul ..).symm
         _ ≤ _ := mul_le_of_le_one_left (by positivity) (smoothPairModelMass_sum_le_one S hS)
  have henv : (∑ n ∈ I, tauClassTest w S E n (b n)) ≤ N*(4*P+A*exp (-c*v)) := by
    linarith only [(abs_le.mp HE).2,mul_le_mul_of_nonneg_left heM (Nat.cast_nonneg N)]
  have pt (n : ℕ) (hn : n ∈ I) :
      ‖tauClassTest w S φ n (tauRoughDifference w n) - tauClassTest w S φ n (b n)‖ ≤
      D*ε*tauClassTest w S E n (b n) := by
    unfold tauClassTest
    split_ifs with hkeep
    · let j := dyadicSmoothPair w n
      let t := (tauRoughDifference w n:ℝ) - b n
      have hn0 := (show 0 < N by exact_mod_cast zero_lt_one.trans hN).trans_le (mem_Ico.mp hn).1
      have hzlog : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
      have hlog := log_le_log (show 0 < (n:ℝ)+1 by positivity)
        (show (n:ℝ)+1 ≤ 2*N by exact_mod_cast (mem_Ico.mp hn).2)
      have hh : |t/R| ≤ ε := by
        rw [abs_div,abs_of_pos hp]
        apply (div_le_div_of_nonneg_right (rough_difference_error hwz (by omega) hn0) hp.le).trans
        rw [div_div]; exact (div_le_div_of_nonneg_right hlog (mul_pos hzlog hp).le).trans hs
      have hshift := hpert hp (b n-tauClassShift j) t (hh.trans hε1)
      have he : ((b n-tauClassShift j:ℤ):ℝ)+t = tauRoughDifference w n - (tauClassShift j:ℝ) := by
        dsimp [t]; push_cast; ring
      rw [he,Int.cast_sub] at hshift
      exact hshift.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hD)
        (latticeEnvelope_range hR _).1)
    · simp
  have herr := (norm_sum_le ..).trans (sum_le_sum pt)
  rw [sum_sub_distrib, ← mul_sum] at herr
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (herr.trans (mul_le_mul_of_nonneg_left henv (mul_nonneg hD hε))) HT) |>.trans
  have hsmall := mul_le_mul_of_nonneg_right hε1 (show 0 ≤ D*(N:ℝ)*A*exp (-c*v) by positivity)
  have hmain : A*B+D*A ≤ K := by dsimp [K]; linarith
  have hextra : 4*D ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hA.le hB, mul_nonneg hD hA.le]
  nlinarith only [hsmall,mul_le_mul_of_nonneg_right hmain (show 0 ≤ (N:ℝ)*exp (-c*v) by positivity),
    mul_le_mul_of_nonneg_right hextra (show 0 ≤ (N:ℝ)*ε*P by positivity)]

end
end AllScalesEPSElliott
