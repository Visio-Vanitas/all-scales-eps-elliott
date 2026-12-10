import AllScalesEPSElliott.Applications.Joint2DUnsmoothing
import AllScalesEPSElliott.Applications.ShiftedOmegaHelpers
import AllScalesEPSElliott.Stage2Elliott.IntervalPhaseDecay
import AllScalesEPSElliott.Assembly.FourierAssembly
import AllScalesEPSElliott.LowFrequency.DyadicSmoothing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Helper lemmas for the All-Scales 2D Joint Erdős–Kac Local Limit Theorem:
prefix count definition, phase multiplicativity, `z`-smooth state coordinate identification,
2D arithmetic-to-model test transfer, and Mertens prime-mass closeness `V_{≥5}(z) = U + O(U^{1/4})`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-- Prefix count of integers `1 ≤ n ≤ X` with `(f_{m₁}(n), f_{m₂}(n + 1)) = (k₁, k₂)`. -/
def countJointPrimeCount (m₁ m₂ : PrimeCountMode) (X : ℝ) (k₁ k₂ : ℤ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter fun n =>
    (primeCountVal m₁ n : ℤ) = k₁ ∧ (primeCountVal m₂ (n + 1) : ℤ) = k₂).card

theorem primeCountVal_phase_mult (m : PrimeCountMode) (a : ℝ) :
    IsOneBoundedMultiplicative (fun n => additiveChar a (primeCountVal m n)) := by
  cases m
  · refine ⟨by simp [primeCountVal, bigOmega, additiveChar],
      fun n _ => (Complex.norm_exp_ofReal_mul_I _).le, fun x y hx hy _ => ?_⟩
    simp only [primeCountVal, bigOmega, ArithmeticFunction.cardFactors_mul hx.ne' hy.ne',
      additiveChar, Nat.cast_add, Int.cast_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  · refine ⟨by simp [primeCountVal, omega, additiveChar],
      fun n _ => (Complex.norm_exp_ofReal_mul_I _).le, fun x y hx hy hco => ?_⟩
    simp only [primeCountVal, omega, Nat.primeFactors_mul hx.ne' hy.ne',
      Finset.card_union_of_disjoint hco.disjoint_primeFactors,
      additiveChar, Nat.cast_add, Int.cast_add, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem primeCountVal_phase_prime (m : PrimeCountMode) (a : ℝ) {p : ℕ} (hp : p.Prime) :
    additiveChar a (primeCountVal m p) = additiveChar a 1 := by
  cases m
  · simp [primeCountVal, bigOmega, ArithmeticFunction.cardFactors_apply_prime hp]
  · simp [primeCountVal, omega, hp.primeFactors]

theorem smoothPart_factorization_eq {p z : ℕ} (hp : p ≤ z) (n : ℕ) :
    (smoothPart z n).factorization p = n.factorization p := by
  have heq : smoothPart z n = (n.factorization.filter (· ≤ z)).prod (· ^ ·) := by
    rw [Finsupp.prod_filter_index]; rfl
  have H (q) (h : q ∈ (n.factorization.filter (· ≤ z)).support) :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  rw [heq, Nat.factorization_prod_pow_eq_self H]; simp [hp]

theorem smoothState_pairCoords {z n : ℕ} (m₁ m₂ : PrimeCountMode) :
    (∑ p : z.primesLE, (pairCoord m₁ (-(smoothState z (dyadicSmoothPair z n) p)).toNat : ℤ)) =
      (primeBandCount m₁ z.primesLE n : ℤ) ∧
    (∑ p : z.primesLE, (pairCoord m₂ ((smoothState z (dyadicSmoothPair z n) p)).toNat : ℤ)) =
      (primeBandCount m₂ z.primesLE (n + 1) : ℤ) := by
  have hcop : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcoord (p : z.primesLE) :
      (-(smoothState z (dyadicSmoothPair z n) p)).toNat = n.factorization p ∧
      (smoothState z (dyadicSmoothPair z n) p).toNat = (n + 1).factorization p := by
    have hpr : (p : ℕ).Prime := Nat.prime_of_mem_primesLE p.2
    have hle : (p : ℕ) ≤ z := (Nat.mem_primesLE.mp p.2).1
    have hst : smoothState z (dyadicSmoothPair z n) p =
        ((n + 1).factorization p : ℤ) - (n.factorization p : ℤ) := by
      change ((smoothPart z (n + 1)).factorization p : ℤ) - (smoothPart z n).factorization p = _
      rw [smoothPart_factorization_eq hle, smoothPart_factorization_eq hle]
    have hzero : n.factorization p = 0 ∨ (n + 1).factorization p = 0 := by
      by_cases hpn : (p : ℕ) ∣ n
      · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd fun h =>
          Nat.not_coprime_of_dvd_of_dvd hpr.one_lt hpn h hcop)
      · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hpn)
    rw [hst]; rcases hzero with h0 | h0 <;> rw [h0] <;> constructor <;> omega
  have hpc (m : PrimeCountMode) (v : ℕ) : pairCoord m v = modeMultiplicity m v := by cases m <;> rfl
  constructor
  · rw [primeBandCount, Nat.cast_sum, ← Finset.sum_coe_sort z.primesLE]
    exact Finset.sum_congr rfl fun p _ => by rw [(hcoord p).1, hpc]
  · rw [primeBandCount, Nat.cast_sum, ← Finset.sum_coe_sort z.primesLE]
    exact Finset.sum_congr rfl fun p _ => by rw [(hcoord p).2, hpc]

theorem joint2D_arithmetic_test (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput) :
    ∃ K > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {N z : ℕ} {v : ℝ},
      1 < (N : ℝ) → 8 ≤ v → v ≤ log N / 4 → 2 ≤ z → (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) →
      ∀ (m₁ m₂ : PrimeCountMode) (G : ℤ × ℤ → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖G x‖ ≤ B) →
        ‖(∑ n ∈ Ico N (2 * N), G ((primeBandCount m₁ z.primesLE n : ℤ), (primeBandCount m₂ z.primesLE (n + 1) : ℤ))) -
          (N : ℂ) * ∫ x, G x ∂primeModel2D m₁ m₂ z.primesLE‖ ≤ B * K * N * exp (-c * v) := by
  obtain ⟨K, hK, c, hc, H⟩ := smoothPair_dyadic_test_transfer hF hT
  refine ⟨K, hK, c, hc, ?_⟩
  intro N z v hN hv hvN hz hzN m₁ m₂ G B hB hG
  let φ (x : z.primesLE → ℤ) : ℤ × ℤ :=
    (∑ p : z.primesLE, (pairCoord m₁ (-x p).toNat : ℤ), ∑ p : z.primesLE, (pairCoord m₂ (x p).toNat : ℤ))
  have h := H hN hv hvN hz hzN (fun x => G (φ x)) hB (fun _ => hG _)
  have hst (n : ℕ) : G (φ (smoothState z (dyadicSmoothPair z n))) =
      G ((primeBandCount m₁ z.primesLE n : ℤ), (primeBandCount m₂ z.primesLE (n + 1) : ℤ)) := by
    have hp := smoothState_pairCoords (z := z) (n := n) m₁ m₂
    dsimp only [φ]; rw [hp.1, hp.2]
  simp only [hst] at h
  have hpush : (∫ x, G (φ x) ∂independentJumpLaw .total (fun p : z.primesLE => (p : ℕ))) =
      ∫ y, G y ∂primeModel2D m₁ m₂ z.primesLE := by
    unfold primeModel2D
    rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  rwa [hpush] at h

theorem ge5_primeMass_close_to_U (hM : MertensInput) :
    ∀ᶠ N : ℕ in atTop, let U := log (log N); let z := ⌊lowPrimeCutoff N U⌋₊
      let V := ∑ p ∈ z.primesLE.filter (5 ≤ ·), ((p : ℝ))⁻¹
      U / 2 ≤ V ∧ |V - U| ≤ U ^ (1 / 4 : ℝ) := by
  obtain ⟨M, B, hB, hMert⟩ := hM.estimate
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hMert
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hlogU : ∀ᶠ U : ℝ in atTop, (1 / 8 : ℝ) * log U + log 2 + 1 + |M| + primeMass (primesTo 3) ≤ U ^ (1 / 4 : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1 / 4)
    have hrp := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [hlo, eventually_ge_atTop (1 : ℝ),
      hrp.eventually_ge_atTop (2 * (log 2 + 1 + |M| + primeMass (primesTo 3)))] with U h1 hU1 hU2
    have hlog_nn : 0 ≤ log U := log_nonneg hU1
    have hU4_nn : 0 ≤ U ^ (1 / 4 : ℝ) := rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, abs_of_nonneg hlog_nn, Real.norm_eq_abs, abs_of_nonneg hU4_nn] at h1
    linarith only [h1, hU2, hlog_nn, hU4_nn]
  have hexp_half : ∀ᶠ U : ℝ in atTop, 2 * max 8 (max X₀ (exp (max B 1))) ≤ exp (exp (U / 2)) :=
    (tendsto_exp_atTop.comp (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))).eventually_ge_atTop _
  have hlogZ_big : ∀ᶠ U : ℝ in atTop, exp (U / 2) ≤ U ^ (-(1 / 8 : ℝ)) * exp U := by
    have ht := tendsto_exp_mul_div_rpow_atTop (1 / 8 : ℝ) (1 / 2 : ℝ) (by norm_num)
    filter_upwards [ht.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)] with U h1 hU1
    have hU0 : 0 < U := by linarith
    have hpow : 0 < U ^ (1 / 8 : ℝ) := rpow_pos_of_pos hU0 _
    rw [le_div_iff₀ hpow, one_mul] at h1
    rw [rpow_neg hU0.le, inv_mul_eq_div, le_div_iff₀ hpow]
    have hsplit : exp U = exp (U / 2) * exp (U / 2) := by rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    rw [show (1 / 2 : ℝ) * U = U / 2 by ring] at h1
    nlinarith [exp_pos (U / 2)]
  filter_upwards [hut.eventually hlogU, hut.eventually hexp_half, hut.eventually hlogZ_big,
    hut.eventually_ge_atTop 16, eventually_ge_atTop (3 : ℕ)] with N hUlog hbig hZbig hU16 hN3
  intro U z V
  change 16 ≤ U at hU16
  change (1 / 8 : ℝ) * log U + log 2 + 1 + |M| + primeMass (primesTo 3) ≤ U ^ (1 / 4 : ℝ) at hUlog
  change 2 * max 8 (max X₀ (exp (max B 1))) ≤ exp (exp (U / 2)) at hbig
  change exp (U / 2) ≤ U ^ (-(1 / 8 : ℝ)) * exp U at hZbig
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hlogN_pos : 0 < log N := log_pos hN1
  have hU0 : 0 < U := by linarith only [hU16]
  let Z : ℝ := lowPrimeCutoff N U
  have hlogZ : log Z = U ^ (-(1 / 8 : ℝ)) * log N := by
    dsimp only [Z, lowPrimeCutoff]; rw [log_rpow hN0]
  have hexpU : exp U = log N := exp_log hlogN_pos
  have hlogZ_ge : exp (U / 2) ≤ log Z := by rw [hlogZ, ← hexpU]; exact hZbig
  have hZpos : 0 < Z := rpow_pos_of_pos hN0 _
  have hZ_ge : exp (exp (U / 2)) ≤ Z := by rw [← exp_log hZpos]; exact exp_le_exp.mpr hlogZ_ge
  have hZ2 : 2 * max 8 (max X₀ (exp (max B 1))) ≤ Z := hbig.trans hZ_ge
  have hZ8 : 8 ≤ Z := by linarith only [hZ2, le_max_left (8 : ℝ) (max X₀ (exp (max B 1)))]
  have hz_ge_half : Z / 2 ≤ (z : ℝ) := by have hlt := Nat.lt_floor_add_one Z; linarith only [hlt, hZ8]
  have hz_le : (z : ℝ) ≤ Z := Nat.floor_le hZpos.le
  have hz_ge_max : max 8 (max X₀ (exp (max B 1))) ≤ (z : ℝ) := by linarith only [hZ2, hz_ge_half]
  have hz_ge_4 : (4 : ℝ) ≤ z := by linarith only [hz_ge_max, le_max_left (8 : ℝ) (max X₀ (exp (max B 1)))]
  have hz_ge_X0 : X₀ ≤ (z : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hz_ge_max
  have hz_ge_expB : exp (max B 1) ≤ (z : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hz_ge_max
  have hlogz_geB : max B 1 ≤ log (z : ℝ) := by
    have := log_le_log (exp_pos _) hz_ge_expB; rwa [log_exp] at this
  have hMert_z : |primeMass (primesTo (z : ℝ)) - log (log (z : ℝ)) - M| ≤ 1 := by
    have h1 := hX₀ (z : ℝ) hz_ge_X0
    exact h1.trans ((div_le_one (by linarith [le_max_right B 1, hlogz_geB])).mpr ((le_max_left B 1).trans hlogz_geB))
  have hset_eq : z.primesLE.filter (5 ≤ ·) = primesTo (z : ℝ) \ primesTo 3 := by
    ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_sdiff, mem_primesTo]
    constructor
    · rintro ⟨⟨hle, hp⟩, h5⟩
      refine ⟨⟨hp, by exact_mod_cast hle⟩, fun ⟨_, h3⟩ => ?_⟩
      have : p ≤ 3 := by exact_mod_cast h3
      omega
    · rintro ⟨⟨hp, hle⟩, hnot⟩
      have hgt3 : 3 < p := by
        by_contra! hle3; exact hnot ⟨hp, by exact_mod_cast hle3⟩
      have hne4 : p ≠ 4 := fun h4 => by subst h4; exact (by decide : ¬ Nat.Prime 4) hp
      exact ⟨⟨by exact_mod_cast hle, hp⟩, by omega⟩
  have hsub3 : primesTo 3 ⊆ primesTo (z : ℝ) := fun p hp =>
    mem_primesTo.mpr ⟨(mem_primesTo.mp hp).1, (mem_primesTo.mp hp).2.trans (by linarith only [hz_ge_4])⟩
  have hV_eq : V = primeMass (primesTo (z : ℝ)) - primeMass (primesTo 3) := by
    have hV_pm : V = primeMass (primesTo (z : ℝ) \ primesTo 3) := by
      dsimp only [V]; rw [hset_eq]; simp only [primeMass]
    have hsum : primeMass (primesTo (z : ℝ) \ primesTo 3) + primeMass (primesTo 3) = primeMass (primesTo (z : ℝ)) :=
      Finset.sum_sdiff hsub3
    linarith only [hV_pm, hsum]
  have hlogZ_pos : 0 < log Z := lt_of_lt_of_le (exp_pos _) hlogZ_ge
  have hlogz_pos : 0 < log (z : ℝ) := log_pos (by linarith only [hz_ge_4])
  have hll_le : log (log (z : ℝ)) ≤ U := by
    have h1 : log (z : ℝ) ≤ log Z := log_le_log (by linarith only [hz_ge_4]) hz_le
    have h2 : log (log (z : ℝ)) ≤ log (log Z) := log_le_log hlogz_pos h1
    rw [hlogZ, log_mul (rpow_pos_of_pos hU0 _).ne' hlogN_pos.ne', log_rpow hU0] at h2
    have hlogU_nn : 0 ≤ log U := log_nonneg (by linarith only [hU16])
    linarith only [h2, hlogU_nn]
  have hll_ge : U - (1 / 8 : ℝ) * log U - log 2 ≤ log (log (z : ℝ)) := by
    have hlogZ_ge_2log2 : 2 * log 2 ≤ log Z := by
      have h1 : log (4 : ℝ) ≤ log Z := log_le_log (by norm_num) (by linarith only [hZ8])
      have h4 : log (4 : ℝ) = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]; ring
      linarith only [h1, h4]
    have hlogz_ge : log Z / 2 ≤ log (z : ℝ) := by
      have h1 : log (Z / 2) ≤ log (z : ℝ) := log_le_log (by linarith only [hZ8]) hz_ge_half
      rw [log_div hZpos.ne' (by norm_num)] at h1; linarith only [h1, hlogZ_ge_2log2]
    have h2 : log (log Z / 2) ≤ log (log (z : ℝ)) := log_le_log (by positivity) hlogz_ge
    rw [log_div hlogZ_pos.ne' (by norm_num), hlogZ, log_mul (rpow_pos_of_pos hU0 _).ne' hlogN_pos.ne', log_rpow hU0] at h2
    linarith only [h2]
  have hll_abs : |log (log (z : ℝ)) - U| ≤ (1 / 8 : ℝ) * log U + log 2 :=
    abs_le.mpr ⟨by linarith only [hll_ge], by linarith only [hll_le, log_nonneg (by linarith only [hU16] : (1 : ℝ) ≤ U), log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]⟩
  have hM3_nn : 0 ≤ primeMass (primesTo 3) := Finset.sum_nonneg fun _ _ => by positivity
  have hVU : |V - U| ≤ U ^ (1 / 4 : ℝ) := by
    rw [hV_eq, abs_le]; rw [abs_le] at hMert_z hll_abs
    have hMa := abs_le.mp (le_refl |M|)
    constructor <;> linarith only [hMert_z.1, hMert_z.2, hll_abs.1, hll_abs.2, hMa.1, hMa.2, hM3_nn, hUlog]
  have hU4_half : U ^ (1 / 4 : ℝ) ≤ U / 2 := by
    have hsq : U ^ (1 / 4 : ℝ) ≤ sqrt U := by
      rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le (by linarith only [hU16]) (by norm_num)
    have hs4 : 4 ≤ sqrt U := by rw [Real.le_sqrt (by norm_num) hU0.le]; norm_num; exact hU16
    have hss : sqrt U * sqrt U = U := mul_self_sqrt hU0.le
    nlinarith only [hsq, hs4, hss]
  exact ⟨by linarith only [(abs_le.mp hVU).1, hU4_half], hVU⟩

end
end AllScalesEPSElliott
