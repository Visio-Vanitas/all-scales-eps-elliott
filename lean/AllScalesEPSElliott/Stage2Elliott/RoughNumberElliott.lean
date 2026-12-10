import AllScalesEPSElliott.Stage2Elliott.MainTheorem
import AllScalesEPSElliott.Stage2Elliott.MixedLiouvilleMobius
import AllScalesEPSElliott.Community.ClassicalPNTPrimeSumProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Super-polynomial twin-rough binary Elliott and Liouville/Möbius cancellation theorems
derived directly from Stage 2 by multiplying by the 1-bounded multiplicative indicator
`1_{P^-(n) > z}` at roughness `z = exp ((log X)^c)`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- Indicator of positive `z`-rough integers (`P^-(n) > z`, with `1` being `z`-rough). -/
def roughIndicator (z : ℝ) (n : ℕ) : ℂ :=
  if 0 < n ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0

/-- Restriction of an arithmetic function `f` to `z`-rough integers. -/
def roughRestrict (z : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  f n * roughIndicator z n

/-- Shifted progression correlation restricted to twin `z`-rough pairs
`P^-(n) > z` and `P^-(n + h) > z`. -/
def roughElliottProgressionSum (z : ℝ) (f g : ℕ → ℂ) (X : ℝ) (h l : ℕ) (b : ℤ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ =>
      (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
      (∀ p ∈ n.primeFactors, z < (p : ℝ)) ∧
      (∀ p ∈ (n + h).primeFactors, z < (p : ℝ))),
    f n * g (n + h)

theorem roughIndicator_oneBoundedMultiplicative (z : ℝ) :
    IsOneBoundedMultiplicative (roughIndicator z) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [roughIndicator]
  · intro n _
    unfold roughIndicator
    split_ifs <;> simp
  · intro a b ha hb _
    unfold roughIndicator
    have hab : 0 < a * b := Nat.mul_pos ha hb
    have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
      Nat.primeFactors_mul ha.ne' hb.ne'
    have hiff : (0 < a * b ∧ ∀ p ∈ (a * b).primeFactors, z < (p : ℝ)) ↔
        (0 < a ∧ ∀ p ∈ a.primeFactors, z < (p : ℝ)) ∧ (0 < b ∧ ∀ p ∈ b.primeFactors, z < (p : ℝ)) := by
      simp only [ha, hb, hab, true_and, hpf, Finset.mem_union]
      exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
        fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
    simp only [hiff]; split_ifs <;> first | (exfalso; tauto) | norm_num

theorem roughRestrict_oneBoundedMultiplicative {z : ℝ} {f : ℕ → ℂ}
    (hf : IsOneBoundedMultiplicative f) :
    IsOneBoundedMultiplicative (roughRestrict z f) := by
  have hr := roughIndicator_oneBoundedMultiplicative z
  refine ⟨by simp [roughRestrict, hf.1, hr.1], ?_, ?_⟩
  · intro n hn
    rw [roughRestrict, norm_mul]
    exact (mul_le_mul (hf.2.1 n hn) (hr.2.1 n hn) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro a b ha hb hcop
    simp only [roughRestrict, hf.2.2 a b ha hb hcop, hr.2.2 a b ha hb hcop]
    ring

theorem roughRestrict_elliottMultiplicative {z : ℝ} {f : ℕ → ℂ}
    (hf : ElliottMultiplicative f) : ElliottMultiplicative (roughRestrict z f) := by
  rcases hf with hf | hf
  · exact Or.inl (roughRestrict_oneBoundedMultiplicative hf)
  · exact Or.inr fun n hn => by simp [roughRestrict, hf n hn]

theorem roughElliottProgressionSum_eq (z : ℝ) (f g : ℕ → ℂ) (X : ℝ) (h l : ℕ) (b : ℤ) :
    roughElliottProgressionSum z f g X h l b =
      elliottProgressionSum (roughRestrict z f) (roughRestrict z g) X h l b := by
  unfold roughElliottProgressionSum elliottProgressionSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnh0 : 0 < n + h := Nat.add_pos_left hn0 h
  unfold roughRestrict roughIndicator
  split_ifs <;> simp_all

/-- Deleting primes `p ≤ z` reduces the minimal pretentious distance `elliottMStar f X`
by at most `primeMass (primesTo z)`. -/
theorem elliottMStar_roughRestrict_ge {f : ℕ → ℂ} {X z : ℝ} (hX : 3 ≤ X)
    (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1) :
    elliottMStar f X - primeMass (primesTo z) ≤ elliottMStar (roughRestrict z f) X := by
  have h1Q : (1 : ℝ) ≤ (log (2 * X ^ 2)) ^ (1 / 125 : ℝ) := by
    apply one_le_rpow _ (by norm_num)
    exact (le_log_iff_exp_le (by positivity)).mpr
      (exp_one_lt_three.le.trans (by nlinarith only [hX, sq_nonneg (X - 2)]))
  apply le_csInf
  · exact ⟨_, 1, by decide, by simpa using h1Q, 1, 0, by simpa only [abs_zero] using sq_nonneg X, rfl⟩
  · rintro v ⟨q, hq, hQ, χ, t, ht, rfl⟩
    let : NeZero q := ⟨hq.ne'⟩
    have hbase := elliottMStar_le_distance hf hq hQ χ t ht
    have hdiff : squaredDistance f (twistedChar χ t) (X / 2) -
        squaredDistance (roughRestrict z f) (twistedChar χ t) (X / 2) ≤
        primeMass (primesTo z) := by
      unfold squaredDistance primeMass
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ p ∈ Nat.primesLE ⌊X / 2⌋₊,
          (1 - (f p * star (twistedChar χ t p)).re) / (p : ℝ) -
            (1 - (roughRestrict z f p * star (twistedChar χ t p)).re) / (p : ℝ) ≤
          if p ∈ primesTo z then (p : ℝ)⁻¹ else 0 := by
        intro p hp
        have hprime := Nat.prime_of_mem_primesLE hp
        have hpf : p.primeFactors = {p} := hprime.primeFactors
        by_cases hgt : z < (p : ℝ)
        · have hrr : roughRestrict z f p = f p := by
            simp [roughRestrict, roughIndicator, hprime.pos, hpf, hgt]
          rw [hrr, sub_self]
          split_ifs <;> positivity
        · have hle : (p : ℝ) ≤ z := not_lt.mp hgt
          have hmem : p ∈ primesTo z := Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hprime⟩
          have hrr : roughRestrict z f p = 0 := by
            simp [roughRestrict, roughIndicator, hprime.pos, hpf, hgt]
          rw [hrr, zero_mul, Complex.zero_re, sub_zero]
          simp only [hmem, ↓reduceIte]
          have hnorm : ‖f p * star (twistedChar χ t p)‖ ≤ 1 := by
            rw [norm_mul, norm_star]
            exact (mul_le_mul (hf p hprime) (norm_twistedChar_le χ t p)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          have hre : -1 ≤ (f p * star (twistedChar χ t p)).re :=
            (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
          have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
          rw [← sub_div, div_eq_mul_inv]
          have hnum : 1 - (f p * star (twistedChar χ t p)).re - 1 ≤ 1 := by linarith
          exact (mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hppos.le)).trans_eq (one_mul _)
      calc _ ≤ ∑ p ∈ Nat.primesLE ⌊X / 2⌋₊, (if p ∈ primesTo z then (p : ℝ)⁻¹ else 0) :=
            Finset.sum_le_sum hterm
        _ = ∑ p ∈ (Nat.primesLE ⌊X / 2⌋₊).filter (· ∈ primesTo z), (p : ℝ)⁻¹ := by
            rw [Finset.sum_filter]
        _ ≤ ∑ p ∈ primesTo z, (p : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
              (fun p _ _ => by positivity)
    linarith

/-- Quantitative binary Elliott theorem normalized by the twin `z`-rough density `l (log z)^2 / X`. -/
theorem superpolynomial_rough_binary_elliott (hθ : ModFiveThetaInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ X : ℝ, 3 ≤ X → ∀ z : ℝ, 2 ≤ z →
      ∀ f g : ℕ → ℂ, ElliottMultiplicative f → ElliottMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), let L := elliottScaleL A (1 / 40) (roughRestrict z f) X
      1 ≤ h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → 1 ≤ l → (l : ℝ) ≤ L ^ ε₀ →
        (l * (log z) ^ 2 / X) * ‖roughElliottProgressionSum z f g X h l b‖ ≤
          C * (log z) ^ 2 * elliottError A (1 / 40) β (roughRestrict z f) X := by
  obtain ⟨A, hA, ε₀, hε₀, β, hβ, C, hC, H⟩ :=
    uniform_quantitative_binary_elliott_normalized hθ hMRT h007
  refine ⟨A, hA, ε₀, hε₀, β, hβ, C, hC, ?_⟩
  intro X hX z hz f g hf hg h l b L hh hh' hl hl'
  have hmain := H X hX (roughRestrict z f) (roughRestrict z g)
    (roughRestrict_elliottMultiplicative hf) (roughRestrict_elliottMultiplicative hg)
    h l b hh hh' hl hl'
  rw [roughElliottProgressionSum_eq]
  have hmul := mul_le_mul_of_nonneg_left hmain (sq_nonneg (log z))
  calc (l * (log z) ^ 2 / X) * ‖elliottProgressionSum (roughRestrict z f) (roughRestrict z g) X h l b‖
      = (log z) ^ 2 * ((l / X) * ‖elliottProgressionSum (roughRestrict z f) (roughRestrict z g) X h l b‖) := by
        ring
    _ ≤ (log z) ^ 2 * (C * elliottError A (1 / 40) β (roughRestrict z f) X) := hmul
    _ = C * (log z) ^ 2 * elliottError A (1 / 40) β (roughRestrict z f) X := by ring

/-- Unconditional all-scales shifted twin-`z`-rough Liouville and Möbius cancellation against
arbitrary 1-bounded multiplicative functions at super-polynomial roughness `z ≤ exp ((log X)^cz)`. -/
theorem superpolynomial_rough_liouville_mobius_vs_arbitrary_multiplicative (hθ : ModFiveThetaInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput)
    (hV : ColemanVKPrimeSumInput) :
    ∃ cz > (0 : ℝ), ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ X : ℝ in atTop, ∀ z : ℝ, 2 ≤ z → z ≤ exp ((log X) ^ cz) →
      ∀ g : ℕ → ℂ, IsOneBoundedMultiplicative g → ∀ (h l : ℕ) (b : ℤ),
        1 ≤ h → (h : ℝ) ≤ (log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (log X) ^ θl →
        (l * (log z) ^ 2 / X) *
          (‖roughElliottProgressionSum z (fun n => (liouville n : ℂ)) g X h l b‖ +
           ‖roughElliottProgressionSum z (fun n => (μ n : ℂ)) g X h l b‖) ≤
          B * (log X) ^ (-c) := by
  have hM := proved_mertens_input
  have hP := classical_pnt_prime_sum_of_mod_five hθ
  obtain ⟨A, hA, lam, hlam, C, hC, _, rate⟩ := stage2_unnormalized_rate hθ hMRT h007
  obtain ⟨M₀, B_M, hBM, hMev⟩ := hM.estimate
  obtain ⟨x_M, hxM⟩ := eventually_atTop.mp hMev
  let σ : ℝ := min (1 / A) (1 / 5120 : ℝ)
  have hσ : 0 < σ := lt_min (by positivity) (by norm_num)
  let cz : ℝ := min (1 / 256 : ℝ) (σ * lam / 8)
  have hcz : 0 < cz := lt_min (by norm_num) (by positivity)
  have hcz_le : cz ≤ 1 / 256 := min_le_left _ _
  have hcz_lam : cz ≤ σ * lam / 8 := min_le_right _ _
  let K_M : ℝ := max 1 (max (primeMass (primesTo (max 2 x_M)) + 1) (|M₀| + B_M / log 2 + 1))
  have hKM_pos : 0 < K_M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpm_le : ∀ z : ℝ, 2 ≤ z → primeMass (primesTo z) ≤ log (log z) + K_M := by
    intro z hz
    have hlog2 : 0 < log 2 := log_pos one_lt_two
    have hlogz : log 2 ≤ log z := log_le_log (by norm_num) hz
    by_cases hzx : x_M ≤ z
    · have h1 := (abs_le.mp (hxM z hzx)).2
      have hB : B_M / log z ≤ B_M / log 2 := div_le_div_of_nonneg_left hBM.le hlog2 hlogz
      have hMle : M₀ + B_M / log 2 ≤ K_M :=
        (by linarith [le_abs_self M₀] : M₀ + B_M / log 2 ≤ |M₀| + B_M / log 2 + 1).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      linarith
    · have hle : z ≤ max 2 x_M := (le_of_not_ge hzx).trans (le_max_right _ _)
      have hsub : primesTo z ⊆ primesTo (max 2 x_M) :=
        Nat.primesLE_mono (Nat.floor_mono hle)
      have hpm := primeMass_mono hsub
      have hpmK : primeMass (primesTo (max 2 x_M)) + 1 ≤ K_M :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hloglog : -1 ≤ log (log z) := by
        have h2 : exp (-1 : ℝ) ≤ log 2 := by
          have he : (2 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
          have h1 : exp (-1 : ℝ) < 1 / 2 := by
            rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
            linarith [exp_one_gt_d9]
          linarith [log_two_gt_d9]
        exact (le_log_iff_exp_le (by linarith)).mpr (h2.trans hlogz)
      have h1K : 1 ≤ K_M := le_max_left _ _
      linarith
  refine ⟨cz, hcz, σ / 100, by positivity, σ * lam / 4, by positivity, σ * lam / 2, by positivity,
    2 * C, by positivity, ?_⟩
  filter_upwards [elliott_high_frequency_distance hM hV hP, eventually_ge_atTop (3 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (max 16 (256 * K_M))]
    with X hdist hX hu z hz hz_hi g hg h l b hh hhb hl hlb
  let U := log (log X)
  have hXpos : 0 < X := by linarith
  have hlogX1 : 1 ≤ log X := (le_log_iff_exp_le hXpos).mpr (exp_one_lt_three.le.trans hX)
  have hlogX : 0 < log X := zero_lt_one.trans_le hlogX1
  have hu16 : 16 ≤ U := (le_max_left _ _).trans hu
  have huK : 256 * K_M ≤ U := (le_max_right _ _).trans hu
  have hlogz_pos : 0 < log z := log_pos (by linarith)
  have hlogz_le : log z ≤ (log X) ^ cz := by
    have := log_le_log (by linarith) hz_hi
    rwa [log_exp] at this
  have hloglogz : log (log z) ≤ cz * U := by
    calc log (log z) ≤ log ((log X) ^ cz) := log_le_log hlogz_pos hlogz_le
      _ = cz * U := by rw [log_rpow hlogX]
  have hpmz : primeMass (primesTo z) ≤ U / 128 := by
    have h1 := hpm_le z hz
    have h2 : cz * U ≤ U / 256 := by nlinarith
    linarith
  have hstep : ∀ f : ℕ → ℂ, IsOneBoundedMultiplicative f → (∀ p, p.Prime → f p = -1) →
      (l * (log z) ^ 2 / X) * ‖roughElliottProgressionSum z f g X h l b‖ ≤
        C * (log X) ^ (-(σ * lam / 2)) := by
    intro f hf hfp
    have hα : U ^ (-(1 / 4) : ℝ) ≤ |(1 / 2 : ℝ)| := by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), rpow_neg (by linarith : 0 ≤ U), ← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have hpow : (2 : ℝ) = ((2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← rpow_natCast_mul (by norm_num)]; norm_num
      rw [hpow]
      exact rpow_le_rpow (by norm_num) (by norm_num; exact hu16) (by norm_num)
    have he : additiveChar (1 / 2) 1 = -1 := by
      dsimp [additiveChar]
      rw [show (2 * π * (1 / 2) * (1 : ℤ) : ℝ) = π by norm_num; ring]
      exact Complex.exp_pi_mul_I
    have hMf : U / 64 ≤ elliottMStar f X := by
      have hd := hdist 0 (1 / 2) f (by linarith) hα (by norm_num) (fun p hp => hf.2.1 p hp.pos)
        (fun p hp _ => (hfp p hp).trans he.symm)
      have h1 := (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num : (0 : ℝ) ≤ 16)).trans hd
      linarith
    have hMr : U / 128 ≤ elliottMStar (roughRestrict z f) X := by
      have hge := elliottMStar_roughRestrict_ge (z := z) hX (fun p hp => hf.2.1 p hp.pos)
      linarith
    let L := elliottScaleL A (1 / 40) (roughRestrict z f) X
    have hL : (log X) ^ σ ≤ L := by
      apply le_min (rpow_le_rpow_of_exponent_le hlogX1 (min_le_left _ _))
      rw [rpow_def_of_pos hlogX, exp_le_exp]
      have hsd : σ ≤ 1 / 5120 := min_le_right _ _
      change U * σ ≤ 1 / 40 * elliottMStar (roughRestrict z f) X
      nlinarith
    have hH : (h : ℝ) ≤ L ^ (1 / 100 : ℝ) := by
      apply hhb.trans
      rw [show σ / 100 = σ * (1 / 100) by ring, rpow_mul hlogX.le]
      exact rpow_le_rpow (rpow_nonneg hlogX.le _) hL (by norm_num)
    have hr := rate X hX (roughRestrict z f) (roughRestrict z g)
      (roughRestrict_oneBoundedMultiplicative hf) (roughRestrict_oneBoundedMultiplicative hg)
      h l b hh hH hl
    have hdcy := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hlogX _) hL (neg_nonpos.mpr hlam.le)
    rw [← rpow_mul hlogX.le] at hdcy
    have hlogz2 : (log z) ^ 2 ≤ (log X) ^ (2 * cz) := by
      have h1 : (log z) ^ 2 ≤ ((log X) ^ cz) ^ 2 :=
        pow_le_pow_left₀ hlogz_pos.le hlogz_le 2
      rw [← rpow_natCast ((log X) ^ cz) 2, ← rpow_mul hlogX.le] at h1
      simpa [mul_comm] using h1
    rw [roughElliottProgressionSum_eq]
    have hbase : (1 / X) * ‖elliottProgressionSum (roughRestrict z f) (roughRestrict z g) X h l b‖ ≤
        C * (log X) ^ (-(σ * lam)) := by
      have h1 := hr.trans (mul_le_mul_of_nonneg_left hdcy hC.le)
      simpa [mul_neg] using h1
    have hprod : (l : ℝ) * (log z) ^ 2 ≤ (log X) ^ (σ * lam / 2) := by
      have h1 : (l : ℝ) * (log z) ^ 2 ≤ (log X) ^ (σ * lam / 4) * (log X) ^ (2 * cz) :=
        mul_le_mul hlb hlogz2 (sq_nonneg _) (rpow_nonneg hlogX.le _)
      rw [← rpow_add hlogX] at h1
      exact h1.trans (rpow_le_rpow_of_exponent_le hlogX1 (by linarith))
    calc (l * (log z) ^ 2 / X) * ‖elliottProgressionSum (roughRestrict z f) (roughRestrict z g) X h l b‖
        = ((l : ℝ) * (log z) ^ 2) * ((1 / X) *
            ‖elliottProgressionSum (roughRestrict z f) (roughRestrict z g) X h l b‖) := by ring
      _ ≤ (log X) ^ (σ * lam / 2) * (C * (log X) ^ (-(σ * lam))) :=
          mul_le_mul hprod hbase (by positivity) (rpow_nonneg hlogX.le _)
      _ = C * ((log X) ^ (σ * lam / 2) * (log X) ^ (-(σ * lam))) := by ring
      _ = C * (log X) ^ (-(σ * lam / 2)) := by
          rw [← rpow_add hlogX]; congr 2; ring
  have hliou : IsOneBoundedMultiplicative (fun n => (liouville n : ℂ)) :=
    ⟨by simp [liouville_apply_one], fun n hn => by simp [liouville_apply hn.ne'],
     fun m n _ _ _ => by simp [liouville_apply_mul]⟩
  have hmoeb : IsOneBoundedMultiplicative (fun n => (μ n : ℂ)) :=
    ⟨by simp [isMultiplicative_moebius.map_one],
     fun n _ => by rcases moebius_eq_or n with h | h | h <;> simp [h],
     fun m n _ _ hc => by simp [isMultiplicative_moebius.map_mul_of_coprime hc]⟩
  have H₁ := hstep _ hliou (fun p hp => by simp [liouville_apply hp.ne_zero, cardFactors_apply_prime hp])
  have H₂ := hstep _ hmoeb (fun p hp => by simp [moebius_apply_prime hp])
  rw [mul_add]
  linarith

end
end AllScalesEPSElliott
