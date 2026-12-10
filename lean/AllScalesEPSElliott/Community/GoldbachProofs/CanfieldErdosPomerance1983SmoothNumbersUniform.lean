import Mathlib

set_option Elab.async false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.tacticAnalysis.introMerge false
set_option linter.style.haveILetI false

/-!
Vendored from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0 License)
Upstream path: `lean/Conjectures/Goldbach/CanfieldErdosPomerance1983SmoothNumbersUniform.lean`
Upstream commit: `b8f12b89085a8e17c41dca5b8c5e281e3284838a`
-/

-- Smooth integers and prime multiplicities
noncomputable section
namespace CEP

open Finset

def S (Y : ℕ) (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ Y)

def F (Y : ℕ) (x : ℝ) : ℝ := ((S Y x).card : ℝ)

def L (Y : ℕ) (x : ℝ) : ℝ := ∑ n ∈ S Y x, Real.log n

def A (Y p : ℕ) (x : ℝ) : ℝ := ∑ n ∈ S Y x, (n.factorization p : ℝ)

def P (Y : ℕ) : Finset ℕ := (Icc 1 Y).filter Nat.Prime

end CEP

end

-- Removing a prime from the smooth set
noncomputable section
namespace CEP
open Finset

theorem log_sum (Y : ℕ) (x : ℝ) :
    L Y x = ∑ p ∈ P Y, Real.log p * A Y p x := by
  unfold L A
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  rw [Finset.sum_subset]
  · apply Finset.sum_congr rfl
    intro p hp
    ring
  · intro p hp
    have hp' : p ∈ n.primeFactors := by
      simpa only [Nat.support_factorization] using hp
    have hprime := (Nat.mem_primeFactors.mp hp').1
    have hbound := (Finset.mem_filter.mp hn).2 p hp'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, hbound⟩, hprime⟩
  · intro p hp hpn
    have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpn
    simp [this]

lemma mem_S_iff {Y n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    n ∈ S Y x ↔ 1 ≤ n ∧ (n : ℝ) ≤ x ∧ ∀ q ∈ n.primeFactors, q ≤ Y := by
  simp only [S, mem_filter, mem_Icc, Nat.le_floor_iff hx]
  tauto

lemma mul_mem_S_iff {Y p n : ℕ} {x : ℝ} (hp : p ∈ P Y) (hx : 0 ≤ x) :
    p * n ∈ S Y x ↔ n ∈ S Y (x / p) := by
  obtain ⟨hpI, hpprime⟩ := mem_filter.mp hp
  have hpY := (mem_Icc.mp hpI).2
  have hpp : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
  rw [mem_S_iff hx, mem_S_iff (div_nonneg hx hpp.le)]
  constructor
  · rintro ⟨hn, hnx, hs⟩
    have hn0 : n ≠ 0 := by intro h; simp [h] at hn
    refine ⟨Nat.one_le_iff_ne_zero.mpr hn0, ?_, ?_⟩
    · apply (le_div_iff₀ hpp).mpr
      simpa [Nat.cast_mul, mul_comm] using hnx
    · intro q hq
      apply hs q
      rw [Nat.primeFactors_mul hpprime.ne_zero hn0]
      exact mem_union_right _ hq
  · rintro ⟨hn, hnx, hs⟩
    refine ⟨Nat.mul_pos hpprime.pos hn, ?_, ?_⟩
    · have := (le_div_iff₀ hpp).mp hnx
      simpa [Nat.cast_mul, mul_comm] using this
    · intro q hq
      rw [Nat.primeFactors_mul hpprime.ne_zero (by omega), hpprime.primeFactors] at hq
      rcases mem_union.mp hq with h | h
      · simpa using (mem_singleton.mp h ▸ hpY)
      · exact hs q h

 theorem recur {Y p : ℕ} (hp : p ∈ P Y) {x : ℝ} (hx : 0 ≤ x) :
    A Y p x = F Y (x/p) + A Y p (x/p) := by
  have hprime := (mem_filter.mp hp).2
  have heq : (S Y x).filter (fun n => p ∣ n) = (S Y (x/p)).image (p * ·) := by
    ext n
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hn, ⟨m, rfl⟩⟩
      exact ⟨m, (mul_mem_S_iff hp hx).mp hn, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨(mul_mem_S_iff hp hx).mpr hm, dvd_mul_right p m⟩
  unfold A
  rw [← Finset.sum_filter_of_ne (p := fun n => p ∣ n)]
  · rw [heq, Finset.sum_image]
    · have hterm : ∀ n ∈ S Y (x / p),
          ((p*n).factorization p : ℝ) = 1 + (n.factorization p : ℝ) := by
        intro n hn
        have hn0 : n ≠ 0 := by
          have := (mem_Icc.mp (mem_filter.mp hn).1).1
          omega
        simp [Nat.factorization_mul hprime.ne_zero hn0, hprime.factorization]
      rw [sum_congr rfl hterm, sum_add_distrib]
      simp [F]
    · intro a ha b hb hab
      exact Nat.eq_of_mul_eq_mul_left hprime.pos hab
  · intro n hn hne
    by_contra hnd
    exact hne (by simp [Nat.factorization_eq_zero_of_not_dvd hnd])

theorem F_small {Y : ℕ} {x : ℝ} (hx : 1 ≤ x) (hxy : x ≤ Y) : x/2 ≤ F Y x := by
  have hx0 : 0 ≤ x := by linarith
  have hS : S Y x = Icc 1 ⌊x⌋₊ := by
    apply filter_eq_self.mpr
    intro n hn
    intro q hq
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (mem_Icc.mp hn).2
    have hqn : q ≤ n := Nat.le_of_mem_primeFactors hq
    exact_mod_cast (show (q : ℝ) ≤ Y from (by exact_mod_cast hqn : (q : ℝ) ≤ n).trans (hnx.trans hxy))
  unfold F
  rw [hS]
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  have hf : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff x).mpr hx
  have hlt := Nat.lt_floor_add_one x
  linarith

end CEP

end

-- Partial summation for the prime weights
noncomputable section
namespace CEP
open Finset MeasureTheory

theorem mass_real {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ P ⌊x⌋₊, Real.log p / (p:ℝ)) =
      Chebyshev.theta x / x + ∫ t in (2:ℝ)..x, Chebyshev.theta t / t^2 := by
  let a : ℕ → ℝ := Set.indicator (Set.ofPred Nat.Prime) (fun n ↦ Real.log n)
  have hs : P ⌊x⌋₊ = (Icc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [P, mem_filter, mem_Icc]
    constructor <;> intro h
    · exact ⟨⟨Nat.zero_le _, h.1.2⟩, h.2⟩
    · exact ⟨⟨h.2.one_lt.le, h.1.2⟩, h.2⟩
  rw [hs, sum_filter]
  trans ∑ p ∈ Icc 0 ⌊x⌋₊, (p:ℝ)⁻¹ * a p
  · apply sum_congr rfl
    intro p hp
    by_cases h : p.Prime <;> simp [a, h, div_eq_mul_inv, mul_comm]
  have he := sum_mul_eq_sub_integral_mul₁ a (f := fun t : ℝ => t⁻¹)
    (by simp [a]) (by simp [a]) x
    (fun z hz => by fun_prop (disch := linarith [hz.1]))
    (by
      rw [deriv_inv']
      apply ContinuousOn.integrableOn_Icc
      intro z hz
      have hz0 : z ≠ 0 := by linarith [hz.1]
      fun_prop (disch := positivity))
  rw [← intervalIntegral.integral_of_le hx] at he
  have hi : (∫ t in (2:ℝ)..x, deriv (fun t : ℝ => t⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, a k) =
      -(∫ t in (2:ℝ)..x, Chebyshev.theta t / t^2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    simp [a, Set.indicator_apply, ← sum_filter, ← Chebyshev.theta_eq_sum_Icc,
      deriv_inv, div_eq_mul_inv, mul_comm]
  rw [hi] at he
  simpa [a, Set.indicator_apply, ← sum_filter, ← Chebyshev.theta_eq_sum_Icc,
    Chebyshev.theta_eq_sum_Icc, div_eq_mul_inv, mul_comm] using he

theorem theta_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => Chebyshev.theta t / t^2) volume a b := by
  have h : ∀ {a b : ℝ}, 0 < a → IntegrableOn (fun t => Chebyshev.theta t / t^2) (Set.Icc a b) := by
    intro a b ha
    simp only [Chebyshev.theta_eq_sum_Icc, sum_filter, div_eq_mul_inv]
    simp_rw [mul_comm (∑ p ∈ Icc 0 ⌊_⌋₊, _) ]
    apply integrableOn_mul_sum_Icc _ ha.le
    apply ContinuousOn.integrableOn_Icc
    intro z hz
    have hz0 : z ≠ 0 := ne_of_gt (ha.trans_le hz.1)
    fun_prop (disch := positivity)
  exact ⟨(h ha).mono_set Set.Ioc_subset_Icc_self, by simp [Set.Ioc_eq_empty_of_le hab]⟩

theorem upper_mass {Y : ℕ} (hY : 2 ≤ Y) :
    (∑ p ∈ P Y, Real.log p / (p:ℝ)) ≤ 10*Real.log Y := by
  have hy : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hy0 : (0:ℝ) < Y := by linarith
  have ht := Chebyshev.theta_le_log4_mul_x hy0.le
  have hi : (∫ t in (2:ℝ)..Y, Chebyshev.theta t / t^2) ≤
      ∫ t in (2:ℝ)..Y, Real.log 4 / t := by
    apply intervalIntegral.integral_mono_on hy (theta_integrable (by norm_num) hy)
    · apply ContinuousOn.intervalIntegrable
      intro z hz
      have hz0 : z ≠ 0 := by rcases Set.mem_uIcc.mp hz with h | h <;> linarith
      fun_prop (disch := positivity)
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      calc
        Chebyshev.theta t / t^2 ≤ (Real.log 4 * t) / t^2 :=
          div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x ht0.le) (sq_nonneg _)
        _ = Real.log 4 / t := by field_simp
  have hie : (∫ t in (2:ℝ)..Y, Real.log 4 / t) =
      Real.log 4 * (Real.log Y - Real.log 2) := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) hy0,
      Real.log_div hy0.ne' (by norm_num)]
  rw [show (∑ p ∈ P Y, Real.log p / (p:ℝ)) = Chebyshev.theta Y / Y + ∫ t in (2:ℝ)..Y, Chebyshev.theta t / t^2 by simpa using mass_real hy]
  have hdiv : Chebyshev.theta Y / Y ≤ Real.log 4 :=
    (div_le_iff₀ hy0).mpr ht
  have hl : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hy
  have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [hie] at hi
  nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

end CEP

end

-- An eventual lower bound for Chebyshev’s theta function
noncomputable section
namespace CEP
open Filter

theorem theta_eventually : ∃ B : ℝ, 2 ≤ B ∧ ∀ x : ℝ, B ≤ x → x/4 ≤ Chebyshev.theta x := by
  have hlog := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound (show (0:ℝ) < 1/32 by norm_num)
  have hlog' := Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/32 by norm_num)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hlog.and hlog')
  refine ⟨max 16 B, by exact le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hxB : B ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hlogx := (hB x hxB).1
  have hlogx2 := (hB (x+2) (by linarith)).2
  simp only [Real.norm_eq_abs] at hlogx hlogx2
  have hrpow : x ^ (1/2:ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  rw [hrpow, abs_of_nonneg (Real.sqrt_nonneg x)] at hlogx
  have hxlog : Real.log x ≤ (1/32:ℝ) * Real.sqrt x := (le_abs_self _).trans hlogx
  have hxlog2 : Real.log (x+2) ≤ x/16 := by
    have := (le_abs_self (Real.log (x+2))).trans hlogx2
    simp only [id_eq, abs_of_nonneg (show 0 ≤ x+2 by linarith)] at this
    linarith
  have hprod : 2 * Real.sqrt x * Real.log x ≤ x/16 := by
    have := mul_le_mul_of_nonneg_left hxlog (Real.sqrt_nonneg x)
    nlinarith [Real.sq_sqrt hx0]
  have htwo : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmain := Chebyshev.theta_ge' (show 1 ≤ x by linarith)
  have hmul := mul_le_mul_of_nonneg_left htwo (show 0 ≤ x-1 by linarith)
  nlinarith

end CEP

end

-- The contribution above the moving threshold
section
open Finset
namespace CEP

open MeasureTheory Filter

private theorem band_sum {Y : ℕ} {a : ℝ} (ha : 2 ≤ a) (hay : a ≤ Y) :
    (∑ p ∈ P Y, Real.log p / (p:ℝ)) - (∑ p ∈ P ⌊a⌋₊, Real.log p / (p:ℝ)) ≤
    ∑ p ∈ (P Y).filter (fun p : ℕ => a ≤ p), Real.log p / (p:ℝ) := by
  have ha0 : 0 ≤ a := by linarith
  have hs : P ⌊a⌋₊ ⊆ P Y := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (mem_Icc.mp hm).2.trans (Nat.floor_le_of_le hay)⟩,hp⟩
  rw [← sum_sdiff_eq_sub hs]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    refine mem_filter.mpr ⟨hm,le_of_not_gt fun h => hn ?_⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,
      Nat.le_floor h.le⟩,(mem_filter.mp hm).2⟩
  · intro p hp _
    have hpr := (mem_filter.mp (mem_filter.mp hp).1).2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (by positivity)

private theorem theta_interval {B a y : ℝ} (ha : 2 ≤ a) (hay : a ≤ y) (hb : B ≤ a)
    (ht : ∀ t : ℝ, B ≤ t → t/4 ≤ Chebyshev.theta t)
    (hi : IntervalIntegrable (fun t => Chebyshev.theta t / t^2) volume a y) :
    1/4*(Real.log y - Real.log a) ≤ ∫ t in a..y, Chebyshev.theta t / t^2 := by
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < y := by linarith
  calc
    _ = ∫ t in a..y, (1/4:ℝ)*t⁻¹ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hy0,
        Real.log_div hy0.ne' ha0.ne']
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hay _ hi
      · intro t h
        have htp : 0 < t := ha0.trans_le h.1
        exact (show 1/4*t⁻¹ = (t/4)/t^2 by field_simp).trans_le
          (div_le_div_of_nonneg_right (ht t (hb.trans h.1)) (sq_nonneg t))
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hay]
        intro t h
        have htp : 0 < t := ha0.trans_le h.1
        fun_prop (disch := positivity)

set_option maxHeartbeats 800000 in
theorem lower_mass {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1 / 2)
    (htheta : ∃ B : ℝ, 2 ≤ B ∧ ∀ x : ℝ, B ≤ x → x/4 ≤ Chebyshev.theta x)
    (hm : ∀ x : ℝ, 2 ≤ x → (∑ p ∈ P ⌊x⌋₊, Real.log p / (p:ℝ)) =
      Chebyshev.theta x / x + ∫ t in (2:ℝ)..x, Chebyshev.theta t / t^2)
    (hi : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun t => Chebyshev.theta t / t^2) volume a b) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ Y : ℕ, B ≤ (Y:ℝ) →
      δ/8*Real.log Y ≤ ∑ p ∈ (P Y).filter (fun p : ℕ => (Y:ℝ)^(1-δ) ≤ (p:ℝ)),
        Real.log p / (p:ℝ) := by
  obtain ⟨b,hb,ht⟩ := htheta
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (show 0 < 1-δ by linarith)).eventually (eventually_ge_atTop b))
  refine ⟨max 2 (max B (Real.exp (16/δ))), le_max_left _ _, ?_⟩
  intro Y hY
  obtain ⟨hy,hmax⟩ := max_le_iff.mp hY
  obtain ⟨hB',hexp⟩ := max_le_iff.mp hmax
  have hy0 : (0:ℝ) < Y := by linarith
  have hlog := (Real.le_log_iff_exp_le hy0).mpr hexp
  have hbig := (div_le_iff₀' hd).mp hlog
  let a := (Y:ℝ)^(1-δ)
  have hba : b ≤ a := hB Y hB'
  have ha := hb.trans hba
  have ha0 : 0 < a := by linarith
  have hay : a ≤ Y := (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ Y by linarith)
    (show 1-δ ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have he := hm Y hy
  rw [Nat.floor_natCast] at he
  refine le_trans ?_ (band_sum ha hay)
  rw [he,hm a ha]
  have hi₁ := hi 2 a (by norm_num) ha
  have hi₂ := hi a Y ha0 hay
  have hi₃ := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have hlow := theta_interval ha hay hba ht hi₂
  have haL : Real.log a = (1-δ)*Real.log Y := Real.log_rpow hy0 _
  rw [haL] at hlow
  have ho : Chebyshev.theta a / a ≤ 2 := by
    apply (div_le_iff₀ ha0).2
    refine (Chebyshev.theta_le_log4_mul_x ha0.le).trans (mul_le_mul_of_nonneg_right ?_ ha0.le)
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he0 : 0 ≤ Chebyshev.theta Y / (Y:ℝ) := div_nonneg (Chebyshev.theta_nonneg _) hy0.le
  linarith only [hi₃,hlow,ho,he0,hbig]

end CEP

end

-- Counting from below and splitting the logarithmic sum
section
open Finset
namespace CEP

theorem split_log {Y : ℕ} {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    c*Real.log x * (F Y x - x^c) ≤ L Y x := by
  let U := (S Y x).filter (fun n : ℕ => (n:ℝ) ≤ x^c)
  have hu : (U.card : ℝ) ≤ x^c := by
    have hs : U ⊆ Icc 1 ⌊x^c⌋₊ := by
      intro n hn
      obtain ⟨hn',hle⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn').1).1, Nat.le_floor hle⟩
    have hcard := card_le_card hs
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
  have hl := mul_nonneg hc.le (Real.log_nonneg hx)
  calc
    _ ≤ c*Real.log x * (F Y x - (U.card:ℝ)) := by gcongr
    _ = ∑ n ∈ S Y x, (c*Real.log x - if (n:ℝ) ≤ x^c then c*Real.log x else 0) := by
      rw [sum_sub_distrib, ← sum_filter]
      simp only [U,F,sum_const,nsmul_eq_mul]
      ring
    _ ≤ L Y x := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).1
      split_ifs with h
      · simpa only [sub_self] using Real.log_nonneg hn1
      · rw [sub_zero, ← Real.log_rpow (by linarith : 0 < x)]
        exact Real.log_le_log (by positivity) (le_of_not_ge h)

private theorem log_le_count {Y : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    L Y x ≤ Real.log x * F Y x := by
  calc
    _ ≤ ∑ _n ∈ S Y x, Real.log x := by
      apply sum_le_sum
      intro n hn
      have hn' := mem_Icc.mp (mem_filter.mp hn).1
      exact Real.log_le_log (by exact_mod_cast hn'.1) ((Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hn'.2)
    _ = _ := by simp [F, mul_comm]

private theorem lower_step {Y : ℕ} {b x W : ℝ} (hx : (Y:ℝ) < x) (_hY : 2 ≤ Y)
    (hrec : ∀ p ∈ P Y, ∀ t : ℝ, 0 ≤ t → A Y p t = F Y (t/p) + A Y p (t/p))
    (ih : ∀ t : ℝ, 1 ≤ t → t ≤ x → ⌊t⌋₊ < ⌊x⌋₊ → t^(1-b)/2 ≤ F Y t)
    {p : ℕ} (hmem : p ∈ P Y) (hw : W ≤ (p:ℝ)^b) :
    x^(1-b)/2*W*(Real.log p / (p:ℝ)) ≤ Real.log p*A Y p x := by
  obtain ⟨hpy,hpr⟩ := mem_filter.mp hmem
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hpx : (p:ℝ) ≤ x := le_trans (Nat.cast_le.mpr (mem_Icc.mp hpy).2) hx.le
  have hp : (0:ℝ) < p := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x/p := (one_le_div hp).mpr hpx
  have h2 : x/p ≤ x/2 := by gcongr
  have hfl : ⌊x/(p:ℝ)⌋₊ < ⌊x⌋₊ := by
    have hlt := Nat.lt_floor_add_one x
    have hle := Nat.floor_le (show 0 ≤ x/p by positivity)
    have h' : (⌊x/(p:ℝ)⌋₊:ℝ) < ⌊x⌋₊ := by linarith
    exact_mod_cast h'
  have hf := ih (x/p) h1 (by linarith) hfl
  have ha : 0 ≤ A Y p (x/p) := by unfold A; positivity
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ p by linarith)
  calc
    _ ≤ x^(1-b)/2*(p:ℝ)^b*(Real.log p/(p:ℝ)) := by gcongr
    _ = Real.log p * ((x/(p:ℝ))^(1-b)/2) := by
      rw [Real.div_rpow hx0.le hp.le, Real.rpow_sub hp, Real.rpow_one]
      field_simp
    _ ≤ _ := by
      rw [hrec p hmem x hx0.le]
      exact mul_le_mul_of_nonneg_left (by linarith) hlog

set_option maxHeartbeats 800000 in
theorem lower {Y : ℕ} {b N δ W : ℝ} (hY : 2 ≤ Y) (hb : 0 ≤ b) (hw : 0 ≤ W)
    (hbudget : Real.log N ≤ W * (δ/8 * Real.log Y))
    (hmass : δ/8 * Real.log Y ≤ ∑ p ∈ (P Y).filter (fun p : ℕ => (Y:ℝ)^(1-δ) ≤ (p:ℝ)),
      Real.log p / (p:ℝ))
    (hpow : W ≤ ((Y:ℝ)^(1-δ))^b)
    (hL : ∀ x : ℝ, L Y x = ∑ p ∈ P Y, Real.log p * A Y p x)
    (hrec : ∀ p ∈ P Y, ∀ t : ℝ, 0 ≤ t → A Y p t = F Y (t/p) + A Y p (t/p))
    (hsmall : ∀ t : ℝ, 1 ≤ t → t ≤ Y → t/2 ≤ F Y t) :
    ∀ x : ℝ, 1 ≤ x → x ≤ N → x^(1-b)/2 ≤ F Y x := by
  intro x hx hxn
  induction hxfl : ⌊x⌋₊ using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hxy : x ≤ Y
    · refine le_trans ?_ (hsmall x hx hxy)
      exact div_le_div_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hx
        (show 1-b ≤ 1 by linarith)).trans_eq (Real.rpow_one x)) (by norm_num)
    have hy : (2:ℝ) ≤ Y := by exact_mod_cast hY
    have hx1 : 1 < x := by linarith
    let B := (P Y).filter (fun p : ℕ => (Y:ℝ)^(1-δ) ≤ (p:ℝ))
    apply le_of_mul_le_mul_left _ (Real.log_pos hx1)
    calc
      _ ≤ W*(δ/8*Real.log Y)*(x^(1-b)/2) :=
        mul_le_mul_of_nonneg_right ((Real.log_le_log (by linarith) hxn).trans hbudget) (by positivity)
      _ ≤ W*(∑ p ∈ B, Real.log p / (p:ℝ))*(x^(1-b)/2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hw) (by positivity)
      _ = ∑ p ∈ B, x^(1-b)/2*W*(Real.log p / (p:ℝ)) := by rw [← mul_sum]; ring
      _ ≤ ∑ p ∈ B, Real.log p*A Y p x := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hmem,hcut⟩ := mem_filter.mp hp
        refine lower_step (lt_of_not_ge hxy) hY hrec ?_ hmem
          (hpow.trans (Real.rpow_le_rpow (by positivity) hcut hb))
        intro t ht htx hfl
        exact ih ⌊t⌋₊ (by omega) t ht (htx.trans hxn) rfl
      _ ≤ ∑ p ∈ P Y, Real.log p*A Y p x := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p hp _
        have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
        exact mul_nonneg (Real.log_nonneg hp1) (by unfold A; positivity)
      _ = L Y x := (hL x).symm
      _ ≤ _ := log_le_count hx

end CEP

end

-- Absorbing the logarithmic weight
section
open Finset
namespace CEP

theorem finish_upper {Y : ℕ} {a c D T x f l : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hac : c ≤ 1-a) (hT : 1 < T) (hx : T ≤ x)
    (hbudget : 20*D*(Y:ℝ)^a*Real.log Y ≤ c*Real.log T)
    (h₁ : c*Real.log x*(f-x^c) ≤ l)
    (h₂ : l ≤ D*2*T^a*x^(1-a)*(Y:ℝ)^a*(10*Real.log Y)) :
    f ≤ 2*T^a*x^(1-a) := by
  have hx1 := hT.trans_le hx
  have ht0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hp := mul_pos hc (Real.log_pos hx1)
  have he : x^c ≤ T^a * x^(1-a) :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le hac).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hT.le ha))
  have hm := hbudget.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ht0 hx) hc.le)
  have hh : f - x^c ≤ T^a*x^(1-a) := by
    apply le_of_mul_le_mul_left _ hp
    refine (h₁.trans h₂).trans ?_
    exact le_trans (le_of_eq (by ring :
      D*2*T^a*x^(1-a)*(Y:ℝ)^a*(10*Real.log Y) =
      (20*D*(Y:ℝ)^a*Real.log Y)*(T^a*x^(1-a))))
        (mul_le_mul_of_nonneg_right hm (by positivity))
  linarith only [hh,he]

end CEP

end

-- Counting from above with multiplicities
noncomputable section
namespace CEP
open Finset

theorem F_le_self {Y : ℕ} {x : ℝ} (hx : 0 ≤ x) : F Y x ≤ x := by
  calc
    F Y x ≤ ((Icc 1 ⌊x⌋₊).card : ℝ) := by
      unfold F S
      exact_mod_cast Finset.card_filter_le _ _
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

theorem S_eq_empty_of_lt_one {Y : ℕ} {x : ℝ} (hx : x < 1) : S Y x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have hn' := (Finset.mem_filter.mp hn).1
  have hn1 := (Finset.mem_Icc.mp hn').1
  have hn2 := (Finset.mem_Icc.mp hn').2
  have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  omega

theorem F_eq_zero_of_lt_one {Y : ℕ} {x : ℝ} (hx : x < 1) : F Y x = 0 := by
  simp [F, S_eq_empty_of_lt_one hx]

theorem A_eq_zero_of_lt_one {Y p : ℕ} {x : ℝ} (hx : x < 1) : A Y p x = 0 := by
  simp [A, S_eq_empty_of_lt_one hx]

theorem prime_ge_two {Y p : ℕ} (hp : p ∈ P Y) : (2 : ℝ) ≤ p := by
  exact_mod_cast (Finset.mem_filter.mp hp).2.two_le

theorem quotient_floor_lt {x : ℝ} {p : ℕ} (hx : 1 ≤ x) (hp : (2 : ℝ) ≤ p) :
    ⌊x / p⌋₊ < ⌊x⌋₊ := by
  have hp0 : (0 : ℝ) < p := by linarith
  apply (Nat.floor_lt (div_nonneg (by linarith) hp0.le)).mpr
  have hn : (1 : ℝ) ≤ ⌊x⌋₊ := by
    exact_mod_cast (Nat.le_floor hx)
  have hx' := Nat.lt_floor_add_one x
  apply (div_lt_iff₀ hp0).mpr
  nlinarith

theorem upper_induction {Y : ℕ} {K D b T : ℝ}
    (hK : 0 ≤ K) (hD : 1 ≤ D)
    (hrec : ∀ p ∈ P Y, ∀ x : ℝ, 0 ≤ x →
      A Y p x = F Y (x / p) + A Y p (x / p))
    (hbase : ∀ x : ℝ, 0 < x → x < T → F Y x ≤ K * x ^ b)
    (hshrink : ∀ p ∈ P Y, ∀ t : ℝ, 0 < t →
      K * t ^ b + D * K * (t / p) ^ b ≤ D * K * t ^ b)
    (hclose : ∀ x : ℝ, 0 < x → T ≤ x →
      (∀ p ∈ P Y, A Y p x ≤ D * K * (x / p) ^ b) → F Y x ≤ K * x ^ b) :
    ∀ x : ℝ, 0 < x → F Y x ≤ K * x ^ b := by
  have hboth : ∀ n : ℕ, ∀ x : ℝ, ⌊x⌋₊ = n → 0 < x →
      F Y x ≤ K * x ^ b ∧ ∀ p ∈ P Y, A Y p x ≤ D * K * (x / p) ^ b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hfloor hx
      by_cases hx1 : x < 1
      · constructor
        · rw [F_eq_zero_of_lt_one hx1]
          exact mul_nonneg hK (Real.rpow_nonneg hx.le _)
        · intro p hp
          rw [A_eq_zero_of_lt_one hx1]
          exact mul_nonneg (mul_nonneg (by linarith) hK) (Real.rpow_nonneg (by positivity) _)
      · have hx1' : 1 ≤ x := le_of_not_gt hx1
        have hAbound : ∀ p ∈ P Y, A Y p x ≤ D * K * (x / p) ^ b := by
          intro p hp
          have hp2 := prime_ge_two hp
          have hp0 : (0 : ℝ) < p := by linarith
          have ht : 0 < x / p := div_pos hx hp0
          have hn : ⌊x / p⌋₊ < n := by
            rw [← hfloor]
            exact quotient_floor_lt hx1' hp2
          obtain ⟨hF, hA⟩ := ih _ hn (x / p) rfl ht
          rw [hrec p hp x hx.le]
          exact (add_le_add hF (hA p hp)).trans (hshrink p hp (x / p) ht)
        constructor
        · by_cases hxt : x < T
          · exact hbase x hx hxt
          · exact hclose x hx (le_of_not_gt hxt) hAbound
        · exact hAbound
  intro x hx
  exact (hboth ⌊x⌋₊ x rfl hx).1

theorem power_shrink {a c D K : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hac : c ≤ 1-a) (hD : 1 ≤ D) (hK : 0 ≤ K)
    (hD' : 1 + D * (2:ℝ)^(-c) ≤ D) :
    ∀ p : ℕ, (2:ℝ) ≤ p → ∀ t : ℝ, 0 < t →
      K*t^(1-a) + D*K*(t/p)^(1-a) ≤ D*K*t^(1-a) := by
  intro p hp t ht
  have hp0 : (0:ℝ) < p := by linarith
  have hb : 0 < 1-a := lt_of_lt_of_le hc hac
  have hpow : (2:ℝ)^c ≤ (p:ℝ)^(1-a) :=
    (Real.rpow_le_rpow (by norm_num) hp hc.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hac)
  have hquot : (t/p)^(1-a) ≤ t^(1-a) * (2:ℝ)^(-c) := by
    rw [Real.div_rpow ht.le hp0.le, Real.rpow_neg (by norm_num)]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht.le _) (Real.rpow_pos_of_pos (by norm_num) _) hpow
  have hmul := mul_le_mul_of_nonneg_left hquot (show 0 ≤ D*K by positivity)
  have hfinal := mul_le_mul_of_nonneg_right hD' (show 0 ≤ K*t^(1-a) by positivity)
  nlinarith

theorem small_upper {Y : ℕ} {a T x : ℝ} (ha : 0 ≤ a)
    (hT : 1 < T) (hx : 0 < x) (hxt : x < T) :
    F Y x ≤ (2*T^a)*x^(1-a) := by
  by_cases hx1 : x < 1
  · rw [F_eq_zero_of_lt_one hx1]
    positivity
  · have hxa : x^a ≤ T^a := Real.rpow_le_rpow hx.le hxt.le ha
    have heq : x = x^a*x^(1-a) := by
      rw [← Real.rpow_add hx]
      simp
    have hpos : 0 ≤ T^a*x^(1-a) := by positivity
    have hle : x ≤ T^a*x^(1-a) := by
      calc
        x = x^a*x^(1-a) := heq
        _ ≤ T^a*x^(1-a) := mul_le_mul_of_nonneg_right hxa (by positivity)
    have := F_le_self (Y := Y) hx.le
    nlinarith

theorem weighted_upper {Y : ℕ} {a D K x : ℝ} (ha : 0 ≤ a)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hx : 0 < x)
    (hmass : (∑ p ∈ P Y, Real.log p / (p:ℝ)) ≤ 10*Real.log Y)
    (hL : L Y x = ∑ p ∈ P Y, Real.log p * A Y p x)
    (hA : ∀ p ∈ P Y, A Y p x ≤ D*K*(x/p)^(1-a)) :
    L Y x ≤ D*K*x^(1-a)*(Y:ℝ)^a*(10*Real.log Y) := by
  have hterm : ∀ p ∈ P Y,
      Real.log p*A Y p x ≤ (D*K*x^(1-a)*(Y:ℝ)^a)*(Real.log p/(p:ℝ)) := by
    intro p hp
    have hp2 := prime_ge_two hp
    have hp0 : (0:ℝ) < p := by linarith
    have hpY : (p:ℝ) ≤ Y := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hpowa : (p:ℝ)^a ≤ (Y:ℝ)^a := Real.rpow_le_rpow hp0.le hpY ha
    have heq : (x/p)^(1-a) = x^(1-a)*(p:ℝ)^a/p := by
      rw [Real.div_rpow hx.le hp0.le, Real.rpow_sub hp0, Real.rpow_one]
      field_simp
    have hpow : (x/p)^(1-a) ≤ x^(1-a)*(Y:ℝ)^a/p := by
      rw [heq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpowa (Real.rpow_nonneg hx.le _)) hp0.le
    have h1 := mul_le_mul_of_nonneg_left (hA p hp) hlog
    have h2 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ Real.log p*(D*K) by positivity)
    calc
      Real.log p*A Y p x ≤ Real.log p*(D*K*(x/p)^(1-a)) := h1
      _ ≤ Real.log p*(D*K*(x^(1-a)*(Y:ℝ)^a/p)) := by nlinarith [h2]
      _ = (D*K*x^(1-a)*(Y:ℝ)^a)*(Real.log p/p) := by ring
  calc
    L Y x = ∑ p ∈ P Y, Real.log p*A Y p x := hL
    _ ≤ ∑ p ∈ P Y, (D*K*x^(1-a)*(Y:ℝ)^a)*(Real.log p/(p:ℝ)) :=
      Finset.sum_le_sum (fun p hp => hterm p hp)
    _ = (D*K*x^(1-a)*(Y:ℝ)^a)*(∑ p ∈ P Y, Real.log p/(p:ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ D*K*x^(1-a)*(Y:ℝ)^a*(10*Real.log Y) := by
      exact mul_le_mul_of_nonneg_left hmass (by positivity)

theorem upper {Y : ℕ} {a c D T : ℝ} (hY : 2 ≤ Y) (ha : 0 ≤ a)
    (hc : 0 < c) (hac : c ≤ 1-a) (hD : 1 ≤ D)
    (hD' : 1 + D*(2:ℝ)^(-c) ≤ D) (hT : 1 < T)
    (hbudget : 20*D*(Y:ℝ)^a*Real.log Y ≤ c*Real.log T)
    (hmass : (∑ p ∈ P Y, Real.log p / (p:ℝ)) ≤ 10*Real.log Y)
    (hL : ∀ x : ℝ, L Y x = ∑ p ∈ P Y, Real.log p * A Y p x)
    (hrec : ∀ p ∈ P Y, ∀ x : ℝ, 0 ≤ x → A Y p x = F Y (x/p) + A Y p (x/p))
    (hsplit : ∀ x : ℝ, T ≤ x → c*Real.log x * (F Y x - x^c) ≤ L Y x) :
    ∀ x : ℝ, 0 < x → F Y x ≤ 2*T^a*x^(1-a) := by
  apply upper_induction (K := 2*T^a) (D := D) (b := 1-a) (T := T)
    (by positivity) hD hrec
  · intro x hx hxt
    exact small_upper ha hT hx hxt
  · intro p hp t ht
    exact power_shrink ha hc hac hD (by positivity) hD' p (prime_ge_two hp) t ht
  · intro x hx hxt hA
    apply finish_upper ha hc hac hT hxt hbudget (hsplit x hxt)
    have hb := weighted_upper ha (show 0 ≤ D by linarith)
      (show 0 ≤ 2*T^a by positivity) hx hmass (hL x) hA
    nlinarith [hb]

end CEP

end

-- Uniform thresholds and the geometric estimate
noncomputable section
namespace CEP

theorem threshold {ε B : ℝ} (he : 0 < ε) (hb : 2 ≤ B) :
    ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ N Y : ℕ, X0 ≤ N →
      (Real.log (N:ℝ))^(1+ε) ≤ (Y:ℝ) → B ≤ (Y:ℝ) ∧ 1 ≤ Real.log (N:ℝ) := by
  refine ⟨max 16 ⌈Real.exp B⌉₊, le_max_left _ _, ?_⟩
  intro N Y hN hY
  have heN : Real.exp B ≤ (N : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 16 ⌈Real.exp B⌉₊).trans hN)
  have hNP : (0 : ℝ) < N := (Real.exp_pos B).trans_le heN
  have hlog : B ≤ Real.log (N : ℝ) := by
    calc
      B = Real.log (Real.exp B) := (Real.log_exp B).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos B) heN
  have hone : 1 ≤ Real.log (N : ℝ) := by linarith
  refine ⟨hlog.trans ((show Real.log (N : ℝ) ≤ (Real.log (N:ℝ))^(1+ε) from ?_).trans hY), hone⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hone (show (1:ℝ) ≤ 1 + ε by linarith)

theorem geometric {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 1 ≤ D ∧ 1 + D*(2:ℝ)^(-c) ≤ D := by
  have ht : (2:ℝ)^(-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht0 : 0 ≤ (2:ℝ)^(-c) := Real.rpow_nonneg (by norm_num) _
  have hd : 0 < 1 - (2:ℝ)^(-c) := by linarith
  refine ⟨1 / (1 - (2:ℝ)^(-c)), ?_, ?_⟩
  · apply (le_div_iff₀ hd).mpr
    linarith
  · apply le_of_eq
    field_simp
    <;> ring

end CEP

end

-- Choice of the exponents and the final comparisons
section
namespace CEP
open Real Filter

theorem U_exists {δ D : ℝ} (hd : 0 < δ) :
    ∃ U : ℝ, 3 ≤ U ∧ ∀ u : ℝ, U ≤ u →
      2 ≤ u^δ ∧ 8 ≤ δ*u^δ ∧ 20*D ≤ δ^2*u^δ := by
  obtain ⟨U,hU⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (max 2 (max (8/δ) (20*D/δ^2)))))
  refine ⟨max 3 U, le_max_left _ _, ?_⟩
  intro u hu
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hU u ((le_max_right _ _).trans hu))
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  exact ⟨h₁, (div_le_iff₀' hd).mp h₃, (div_le_iff₀' (by positivity)).mp h₄⟩

private theorem scale {x y u : ℝ} (hx : 0 < x) (hu : 0 < u) (hy : 0 < log y)
    (he : log x = u * log y) (r : ℝ) :
    x^(r*log u/log y) = u^(r*u) := by
  rw [rpow_def_of_pos hx,rpow_def_of_pos hu,he]
  congr 1
  field_simp

theorem lower_data {x y u δ : ℝ} (hx : 0 < x) (hy : 1 < y)
    (he : log x = u * log y) (hu : 3 ≤ u) (hd : 0 < δ) (hd' : δ < 1/16)
    (h₂ : 2 ≤ u^δ) (h₈ : 8 ≤ δ*u^δ) :
    let b := (1+4*δ)*log u/log y
    0 ≤ b ∧ log x ≤ u^(1+δ)*(δ/8*log y) ∧ u^(1+δ) ≤ (y^(1-δ))^b ∧
    x*u^(-(1+8*δ)*u) ≤ x^(1-b)/2 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hy0 : 0 < y := by linarith
  have hly := log_pos hy
  have hlu := log_nonneg hu1
  dsimp only
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [he, rpow_add hu0, rpow_one]
    linarith only [mul_le_mul_of_nonneg_right h₈ (mul_pos hu0 hly).le]
  · have hh : (y^(1-δ))^((1+4*δ)*log u/log y) = u^((1-δ)*(1+4*δ)) := by
      rw [← rpow_mul hy0.le, rpow_def_of_pos hy0, rpow_def_of_pos hu0]
      congr 1
      field_simp
    rw [hh]
    exact rpow_le_rpow_of_exponent_le hu1 (by nlinarith)
  · rw [rpow_sub hx, rpow_one, scale hx hu0 hly he]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    apply (le_div_iff₀ (by positivity : 0 < u^((1+4*δ)*u))).2
    calc
      _ ≤ x*u^(-(1+8*δ)*u)*u^δ*u^((1+4*δ)*u) := by gcongr
      _ = x * u^((-(1+8*δ)*u+δ)+(1+4*δ)*u) := by
        rw [rpow_add hu0, rpow_add hu0]; ring
      _ ≤ x := mul_le_of_le_one_right hx.le (rpow_le_one_of_one_le_of_nonpos hu1 (by nlinarith))

theorem upper_data {x y u δ D : ℝ} (hx : 1 < x) (hy : 1 < y)
    (he : log x = u * log y) (hu : 3 ≤ u) (hd : 0 < δ) (hd' : δ < 1/16)
    (huy : u ≤ y) (h₂ : 2 ≤ u^δ) (hD : 20*D ≤ δ^2*u^δ) :
    let a := (1-4*δ)*log u/log y
    0 ≤ a ∧ δ ≤ 1-a ∧ 1 < x^δ ∧ 20*D*y^a*log y ≤ δ*log (x^δ) ∧
    2*(x^δ)^a*x^(1-a) ≤ x*u^(-(1-8*δ)*u) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hly := log_pos hy
  have hlu := log_nonneg hu1
  have hd4 : 0 < 1-4*δ := by linarith
  dsimp only
  refine ⟨by positivity, ?_, one_lt_rpow hx hd, ?_, ?_⟩
  · have h : (1-4*δ)*log u/log y ≤ 1-4*δ := by
      exact (div_le_iff₀ hly).2 (mul_le_mul_of_nonneg_left (log_le_log hu0 huy) hd4.le)
    linarith
  · have hya : y^((1-4*δ)*log u/log y) = u^(1-4*δ) := by
      rw [rpow_def_of_pos hy0, rpow_def_of_pos hu0]
      congr 1
      field_simp
    rw [hya, log_rpow hx0, he]
    calc
      _ ≤ δ^2*u^δ*u^(1-4*δ)*log y := by gcongr
      _ = δ^2*u^(δ+(1-4*δ))*log y := by rw [rpow_add hu0]; ring
      _ ≤ δ^2*u^((1:ℝ))*log y := by gcongr; linarith
      _ = _ := by rw [rpow_one]; ring
  · let a := (1-4*δ)*log u/log y
    have ha : x^a = u^((1-4*δ)*u) := scale hx0 hu0 hly he _
    change 2*(x^δ)^a*x^(1-a) ≤ _
    rw [rpow_sub hx0, rpow_one, ← rpow_mul hx0.le, mul_comm δ a, rpow_mul hx0.le,
      ha, ← rpow_mul hu0.le]
    calc
      _ ≤ u^δ*u^((1-4*δ)*u*δ)*(x/u^((1-4*δ)*u)) := by gcongr
      _ = x*u^(δ+(1-4*δ)*u*δ-(1-4*δ)*u) := by rw [rpow_sub hu0, rpow_add hu0]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hx0.le
        exact rpow_le_rpow_of_exponent_le hu1 (by nlinarith [mul_nonneg (sq_nonneg δ) hu0.le])

end CEP

end

/- Count each prime with its multiplicity in the sum of logarithms.
   On the lower side keep just the primes above the moving threshold.
   On the upper side a geometric estimate accounts for all repeated factors.
   The exponents in both inductions are fixed at the final scale. -/
open CEP

theorem Conjectures.Goldbach.CanfieldErdosPomerance1983SmoothNumbersUniform : (letI := Classical.propDecidable;
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ X0 : ℕ, 16 ≤ X0 ∧ ∃ U0 : ℝ, 3 ≤ U0 ∧
        ∀ N Y : ℕ, X0 ≤ N → 2 ≤ Y →
          (Real.log (N : ℝ)) ^ (1 + ε) ≤ (Y : ℝ) →
          U0 ≤ Real.log (N : ℝ) / Real.log (Y : ℝ) →
            let u : ℝ := Real.log (N : ℝ) / Real.log (Y : ℝ)
            let psi : ℝ :=
              (((Finset.Icc 1 N).filter (fun n : ℕ =>
                ∀ p ∈ Nat.primeFactors n, p ≤ Y)).card : ℝ)
            (N : ℝ) * u ^ (-(1 + ε) * u) ≤ psi ∧ psi ≤ (N : ℝ) * u ^ (-(1 - ε) * u)) := by
  classical
  dsimp only
  intro ε he he'
  let δ := ε/8
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ < 1/16 := by dsimp [δ]; linarith
  obtain ⟨B,hB,hband⟩ := lower_mass hd (by linarith) theta_eventually
    (fun _ hx => mass_real hx) (fun _ _ ha hab => theta_integrable ha hab)
  obtain ⟨D,hD,hD'⟩ := geometric hd
  obtain ⟨X,hX,hcut⟩ := threshold he (show 2 ≤ max B 4 by exact hB.trans (le_max_left _ _))
  obtain ⟨U,hU,hU'⟩ := U_exists (D := D) hd
  refine ⟨X,hX,U,hU,?_⟩
  intro N Y hN hY hscale hu
  let u := Real.log (N:ℝ) / Real.log (Y:ℝ)
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 : (0:ℝ) < N := by linarith
  have hy : (1:ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have hly := Real.log_pos hy
  obtain ⟨hbig,hlx⟩ := hcut N Y hN hscale
  obtain ⟨hby,h4⟩ := max_le_iff.mp hbig
  have hly1 : 1 ≤ Real.log (Y:ℝ) := (Real.le_log_iff_exp_le (by linarith)).2
    (Real.exp_one_lt_three.le.trans (by linarith))
  have huy : u ≤ Y := by
    calc
      _ ≤ Real.log (N:ℝ) := div_le_self (by linarith) hly1
      _ ≤ (Real.log (N:ℝ))^(1+ε) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hlx (show (1:ℝ) ≤ 1+ε by linarith)
      _ ≤ _ := hscale
  have hu3 : 3 ≤ u := hU.trans hu
  have hur : Real.log (N:ℝ) = u*Real.log (Y:ℝ) := (div_mul_cancel₀ _ hly.ne').symm
  obtain ⟨h₂,h₈,h₂₀⟩ := hU' u hu
  have hr : ∀ p ∈ P Y, ∀ t : ℝ, 0 ≤ t → A Y p t = F Y (t/p) + A Y p (t/p) :=
    fun _ hp _ ht => recur hp ht
  letI := Classical.propDecidable
  have hf : F Y (N:ℝ) =
      (((Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ≤ Y)).card : ℝ) := by
    unfold F S
    rw [Nat.floor_natCast]
    congr 2
    ext n
    simp
  change (N:ℝ)*u^(-(1+ε)*u) ≤ _ ∧ _ ≤ (N:ℝ)*u^(-(1-ε)*u)
  rw [← hf, show ε = 8*δ by unfold δ; ring]
  constructor
  · obtain ⟨hb,hbudget,hpow,hfin⟩ := lower_data hn0 hy hur hu3 hd hd' h₂ h₈
    exact hfin.trans (lower hY hb (by positivity) hbudget (hband Y hby) hpow
      (log_sum Y) hr (fun _ hx hxy => F_small hx hxy) N hn.le le_rfl)
  · obtain ⟨ha,hac,hT,hbudget,hfin⟩ := upper_data hn hy hur hu3 hd hd' huy h₂ h₂₀
    exact (upper hY ha hd hac hD hD' hT hbudget (upper_mass hY)
      (log_sum Y) hr (fun _ hx => split_log hd (hT.le.trans hx)) N hn0).trans hfin
