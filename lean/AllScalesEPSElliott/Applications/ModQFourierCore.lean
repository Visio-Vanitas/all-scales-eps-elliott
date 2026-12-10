import AllScalesEPSElliott.Stage2Elliott.IntervalPhaseDecay
import AllScalesEPSElliott.LowFrequency.ArithmeticBandTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Discrete Fourier orthogonality on `ℤ / qℤ`, centered prime-phase frequencies, and
the 2D discrete Fourier triangle-inequality assembler used by `SignPatternsAndModQ`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real ArithmeticFunction
open scoped Classical

noncomputable section

/-- An integer-valued additive arithmetic function (`F(1) = 0` and `F(ab) = F(a) + F(b)`
for coprime positive integers `a, b`). Both `bigOmega` and `omega` satisfy this. -/
def IsAdditiveInt (F : ℕ → ℤ) : Prop :=
  F 1 = 0 ∧ ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → F (a * b) = F a + F b

theorem isAdditiveInt_modeCount (mode : PrimeCountMode) :
    IsAdditiveInt (fun n => (modeCount mode n : ℤ)) := by
  refine ⟨?_, ?_⟩
  · cases mode <;> simp [modeCount, bigOmega, omega]
  · intro a b ha hb hcop
    cases mode
    · simp only [modeCount, bigOmega, cardFactors_mul ha.ne' hb.ne', Nat.cast_add]
    · simp only [modeCount, omega, Nat.primeFactors_mul ha.ne' hb.ne',
        card_union_of_disjoint hcop.disjoint_primeFactors, Nat.cast_add]

/-- Multiplicative phase `n ↦ e((r / q) * F(n))` attached to an additive function `F`. -/
def additiveModPhase (q r : ℕ) (F : ℕ → ℤ) (n : ℕ) : ℂ :=
  additiveChar ((r : ℝ) / (q : ℝ)) (F n)

theorem additiveModPhase_multiplicative {q r : ℕ} {F : ℕ → ℤ} (hF : IsAdditiveInt F) :
    IsOneBoundedMultiplicative (additiveModPhase q r F) := by
  refine ⟨?_, fun n _ => (Complex.norm_exp_ofReal_mul_I _).le, ?_⟩
  · simp [additiveModPhase, hF.1, additiveChar]
  · intro a b ha hb hcop
    simp only [additiveModPhase, hF.2 a b ha hb hcop, additiveChar, Int.cast_add, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- Discrete Fourier orthogonality on `ℤ / qℤ`. -/
theorem modEq_fourier_indicator {q : ℕ} (hq : 0 < q) (x a : ℤ) :
    ((if x ≡ a [ZMOD (q : ℤ)] then (1 : ℂ) else 0)) =
      ((q : ℂ)⁻¹) * ∑ r ∈ range q, additiveChar ((r : ℝ) / (q : ℝ)) (x - a) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let ζ : ℂ := additiveChar ((1 : ℝ) / (q : ℝ)) (x - a)
  have hpow (r : ℕ) : additiveChar ((r : ℝ) / (q : ℝ)) (x - a) = ζ ^ r := by
    dsimp only [ζ, additiveChar]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hmod : x ≡ a [ZMOD (q : ℤ)]
  · rw [ite_eq_left hmod]
    obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp hmod.symm)
    have hζ : ζ = 1 := by
      dsimp only [ζ, additiveChar]
      rw [show (x - a : ℤ) = (q : ℤ) * k from hk]
      rw [show ((2 * π * (1 / (q : ℝ)) * (((q : ℤ) * k : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
        (k : ℤ) * (2 * π * Complex.I) by push_cast; field_simp [hqr.ne']]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hζ, hqc]
  · rw [ite_eq_right hmod]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ, additiveChar] at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hre := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_im, zero_mul, Complex.intCast_re,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at hre
      have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero pi_ne_zero
      have heq : (1 / (q : ℝ)) * ((x - a : ℤ) : ℝ) = (k : ℝ) := by
        have : (2 * π) * ((1 / (q : ℝ)) * ((x - a : ℤ) : ℝ)) = (2 * π) * (k : ℝ) := by linarith
        exact mul_left_cancel₀ hpi this
      have hint : ((x - a : ℤ) : ℝ) = ((q : ℤ) * k : ℤ) := by
        have hqmul := congrArg (fun t => (q : ℝ) * t) heq
        rw [← mul_assoc, mul_one_div_cancel hqr.ne', one_mul] at hqmul
        push_cast at hqmul ⊢
        exact hqmul
      have hdvd : (q : ℤ) ∣ x - a := ⟨k, by exact_mod_cast hint⟩
      exact hmod (Int.modEq_iff_dvd.mpr hdvd).symm
    have hζq : ζ ^ q = 1 := by
      dsimp only [ζ, additiveChar]
      rw [← Complex.exp_nat_mul]
      rw [show (q : ℂ) * (((2 * π * (1 / (q : ℝ)) * ((x - a : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((x - a : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; field_simp [hqr.ne']]
      exact Complex.exp_int_mul_two_pi_mul_I (x - a)
    rw [geom_sum_eq hζ1, hζq, sub_self, zero_div, mul_zero]

/-- Centered fractional representative `α ∈ [-1/2, 1/2]` of `r * c / q` with `1 / q ≤ |α|`. -/
theorem centered_freq_of_coprime {q r : ℕ} (hq : 2 ≤ q) (hr0 : 0 < r) (hrq : r < q)
    {c : ℤ} (hc : c.natAbs.Coprime q) :
    ∃ α : ℝ, (1 : ℝ) / (q : ℝ) ≤ |α| ∧ |α| ≤ 1 / 2 ∧
      ∀ n : ℤ, n ≡ c [ZMOD (q : ℤ)] → additiveChar ((r : ℝ) / (q : ℝ)) n = additiveChar α 1 := by
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  let m : ℤ := ((r : ℤ) * c) % (q : ℤ)
  have hm0 : 0 ≤ m := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
  have hmq : m < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq0)
  have hmne : m ≠ 0 := by
    intro hz
    have hdvd : (q : ℤ) ∣ (r : ℤ) * c := Int.dvd_of_emod_eq_zero hz
    have hdvd' : q ∣ r * c.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa [Int.natAbs_mul] using this
    have hqr' : q ∣ r := (hc.symm.dvd_of_dvd_mul_right hdvd')
    exact absurd (Nat.le_of_dvd hr0 hqr') (not_le.mpr hrq)
  have hm1 : 1 ≤ m := by omega
  let m' : ℤ := if 2 * m ≤ (q : ℤ) then m else m - (q : ℤ)
  let α : ℝ := (m' : ℝ) / (q : ℝ)
  have hm'abs : 1 ≤ |m'| ∧ 2 * |m'| ≤ (q : ℤ) := by
    dsimp only [m']
    split_ifs with hle
    · rw [abs_of_nonneg (by omega)]; exact ⟨by omega, by omega⟩
    · rw [abs_of_nonpos (by omega)]; exact ⟨by omega, by omega⟩
  have hα_lo : (1 : ℝ) / (q : ℝ) ≤ |α| := by
    dsimp only [α]
    rw [abs_div, abs_of_pos hqr]
    apply div_le_div_of_nonneg_right _ hqr.le
    exact_mod_cast hm'abs.1
  have hα_hi : |α| ≤ 1 / 2 := by
    dsimp only [α]
    rw [abs_div, abs_of_pos hqr, div_le_div_iff₀ hqr (by norm_num)]
    have h2 : (2 : ℝ) * |(m' : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hm'abs.2
    linarith
  refine ⟨α, hα_lo, hα_hi, ?_⟩
  intro n hn
  have hmod : (r : ℤ) * n ≡ m' [ZMOD (q : ℤ)] := by
    have h1 : (r : ℤ) * n ≡ (r : ℤ) * c [ZMOD (q : ℤ)] := hn.mul_left (r : ℤ)
    have h2 : (r : ℤ) * c ≡ m [ZMOD (q : ℤ)] := (Int.mod_modEq ((r : ℤ) * c) (q : ℤ)).symm
    have h3 : m ≡ m' [ZMOD (q : ℤ)] := by
      dsimp only [m']
      split_ifs
      · rfl
      · exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    exact h1.trans (h2.trans h3)
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hdiff : ((r : ℝ) / (q : ℝ)) * (n : ℝ) - α * (1 : ℤ) = (k : ℝ) := by
    dsimp only [α]; push_cast
    rw [div_mul_eq_mul_div, mul_one, ← sub_div, div_eq_iff hqr.ne']
    exact_mod_cast (hk.trans (mul_comm _ _))
  dsimp only [additiveChar]
  rw [show ((2 * π * ((r : ℝ) / (q : ℝ)) * (n : ℝ) : ℝ) : ℂ) * Complex.I =
      ((2 * π * α * ((1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I + (k : ℤ) * (2 * π * Complex.I) by
        have : (2 * π * ((r : ℝ) / (q : ℝ)) * (n : ℝ) : ℝ) =
            (2 * π * α * ((1 : ℤ) : ℝ) : ℝ) + (k : ℝ) * (2 * π) := by
          have := congrArg (fun t => 2 * π * t) hdiff; push_cast at this ⊢; linarith
        rw [this]; push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Count of `n ∈ [⌈X⌉, ⌊X + H⌋]` with `n ≡ b [ZMOD l]`, `F₁(n) ≡ a₁ [ZMOD q₁]`,
and `F₂(n + h) ≡ a₂ [ZMOD q₂]`. -/
def jointModClosedCount (F₁ F₂ : ℕ → ℤ) (q₁ q₂ : ℕ) (a₁ a₂ : ℤ)
    (X H : ℝ) (h l : ℕ) (b : ℤ) : ℕ :=
  ((Icc ⌈X⌉₊ ⌊X + H⌋₊).filter fun n : ℕ =>
    (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
    F₁ n ≡ a₁ [ZMOD (q₁ : ℤ)] ∧
    F₂ (n + h) ≡ a₂ [ZMOD (q₂ : ℤ)]).card

/-- Prefix count of `1 ≤ n ≤ ⌊X⌋` with `n ≡ b [ZMOD l]`, `F₁(n) ≡ a₁ [ZMOD q₁]`,
and `F₂(n + h) ≡ a₂ [ZMOD q₂]`. -/
def jointModPrefixCount (F₁ F₂ : ℕ → ℤ) (q₁ q₂ : ℕ) (a₁ a₂ : ℤ)
    (X : ℝ) (h l : ℕ) (b : ℤ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter fun n : ℕ =>
    (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
    F₁ n ≡ a₁ [ZMOD (q₁ : ℤ)] ∧
    F₂ (n + h) ≡ a₂ [ZMOD (q₂ : ℤ)]).card

/-- Exact 2D discrete Fourier decomposition of `jointModClosedCount` into `elliottClosedIntervalSum`s. -/
theorem jointModClosedCount_fourier (F₁ F₂ : ℕ → ℤ) {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (a₁ a₂ : ℤ) (X H : ℝ) (h l : ℕ) (b : ℤ) :
    (jointModClosedCount F₁ F₂ q₁ q₂ a₁ a₂ X H h l b : ℂ) =
      (((q₁ : ℂ) * (q₂ : ℂ))⁻¹) * ∑ r₁ ∈ range q₁, ∑ r₂ ∈ range q₂,
        additiveChar ((r₁ : ℝ) / (q₁ : ℝ)) (-a₁) * additiveChar ((r₂ : ℝ) / (q₂ : ℝ)) (-a₂) *
          elliottClosedIntervalSum (additiveModPhase q₁ r₁ F₁) (additiveModPhase q₂ r₂ F₂) X H h l b := by
  have heq : (jointModClosedCount F₁ F₂ q₁ q₂ a₁ a₂ X H h l b : ℂ) =
      ∑ n ∈ Icc ⌈X⌉₊ ⌊X + H⌋₊,
        if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then
          (if F₁ n ≡ a₁ [ZMOD (q₁ : ℤ)] then (1 : ℂ) else 0) *
          (if F₂ (n + h) ≡ a₂ [ZMOD (q₂ : ℤ)] then (1 : ℂ) else 0)
        else 0 := by
    unfold jointModClosedCount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    apply sum_congr rfl; intro n _
    by_cases h1 : (n : ℤ) ≡ b [ZMOD (l : ℤ)] <;>
    by_cases h2 : F₁ n ≡ a₁ [ZMOD (q₁ : ℤ)] <;>
    by_cases h3 : F₂ (n + h) ≡ a₂ [ZMOD (q₂ : ℤ)] <;> simp [h1, h2, h3]
  rw [heq]
  have hchar (q r : ℕ) (x a : ℤ) :
      additiveChar ((r : ℝ) / (q : ℝ)) (x - a) =
        additiveChar ((r : ℝ) / (q : ℝ)) (-a) * additiveChar ((r : ℝ) / (q : ℝ)) x := by
    simp only [additiveChar, ← Complex.exp_add]; congr 1; push_cast; ring
  have hpt (n : ℕ) :
      (if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then
        (if F₁ n ≡ a₁ [ZMOD (q₁ : ℤ)] then (1 : ℂ) else 0) *
        (if F₂ (n + h) ≡ a₂ [ZMOD (q₂ : ℤ)] then (1 : ℂ) else 0) else 0) =
      (((q₁ : ℂ) * (q₂ : ℂ))⁻¹) * ∑ r₁ ∈ range q₁, ∑ r₂ ∈ range q₂,
        additiveChar ((r₁ : ℝ) / (q₁ : ℝ)) (-a₁) * additiveChar ((r₂ : ℝ) / (q₂ : ℝ)) (-a₂) *
          (if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then
            additiveModPhase q₁ r₁ F₁ n * additiveModPhase q₂ r₂ F₂ (n + h) else 0) := by
    by_cases h1 : (n : ℤ) ≡ b [ZMOD (l : ℤ)]
    · simp only [h1, ↓reduceIte, modEq_fourier_indicator hq₁, modEq_fourier_indicator hq₂,
        additiveModPhase]
      rw [mul_mul_mul_comm, ← mul_inv]
      congr 1
      rw [sum_mul]
      apply sum_congr rfl; intro r₁ _
      rw [mul_sum]
      apply sum_congr rfl; intro r₂ _
      rw [hchar, hchar]; ring
    · simp [h1]
  simp_rw [hpt, ← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl; intro r₁ _
  rw [sum_comm]
  apply sum_congr rfl; intro r₂ _
  rw [← mul_sum]; rfl

/-- Exact 2D discrete Fourier decomposition of `jointModPrefixCount` into `elliottProgressionSum`s. -/
theorem jointModPrefixCount_fourier (F₁ F₂ : ℕ → ℤ) {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (a₁ a₂ : ℤ) (X : ℝ) (h l : ℕ) (b : ℤ) :
    (jointModPrefixCount F₁ F₂ q₁ q₂ a₁ a₂ X h l b : ℂ) =
      (((q₁ : ℂ) * (q₂ : ℂ))⁻¹) * ∑ r₁ ∈ range q₁, ∑ r₂ ∈ range q₂,
        additiveChar ((r₁ : ℝ) / (q₁ : ℝ)) (-a₁) * additiveChar ((r₂ : ℝ) / (q₂ : ℝ)) (-a₂) *
          elliottProgressionSum (additiveModPhase q₁ r₁ F₁) (additiveModPhase q₂ r₂ F₂) X h l b := by
  have h1 : ⌈(1 : ℝ)⌉₊ = 1 := by norm_num
  have hc : jointModPrefixCount F₁ F₂ q₁ q₂ a₁ a₂ X h l b =
      jointModClosedCount F₁ F₂ q₁ q₂ a₁ a₂ 1 (X - 1) h l b := by
    simp only [jointModPrefixCount, jointModClosedCount, h1, show (1 : ℝ) + (X - 1) = X by ring]
  have hs (r₁ r₂ : ℕ) :
      elliottProgressionSum (additiveModPhase q₁ r₁ F₁) (additiveModPhase q₂ r₂ F₂) X h l b =
        elliottClosedIntervalSum (additiveModPhase q₁ r₁ F₁) (additiveModPhase q₂ r₂ F₂) 1 (X - 1) h l b := by
    simp only [elliottProgressionSum, elliottClosedIntervalSum, h1, show (1 : ℝ) + (X - 1) = X by ring]
  rw [hc, jointModClosedCount_fourier F₁ F₂ hq₁ hq₂ a₁ a₂ 1 (X - 1) h l b]
  simp_rw [hs]

/-- Standalone 2D discrete Fourier triangle-inequality assembler. -/
theorem fourier_2d_assemble {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (a₁ a₂ : ℤ) (l : ℕ) {Y err M : ℝ} (hYpos : 0 < Y) (herr : 0 ≤ err) (hM : 0 ≤ M)
    (S : ℕ → ℕ → ℂ) (cnt : ℕ)
    (hfourier : (cnt : ℂ) = (((q₁ : ℂ) * (q₂ : ℂ))⁻¹) * ∑ r₁ ∈ range q₁, ∑ r₂ ∈ range q₂,
      additiveChar ((r₁ : ℝ) / (q₁ : ℝ)) (-a₁) * additiveChar ((r₂ : ℝ) / (q₂ : ℝ)) (-a₂) * S r₁ r₂)
    (h00 : |(l / Y) * (S 0 0).re - 1| ≤ 3 * err ∧ (S 0 0).im = 0)
    (hnt : ∀ r₁ ∈ range q₁, ∀ r₂ ∈ range q₂, ¬(r₁ = 0 ∧ r₂ = 0) →
      (l / Y) * ‖S r₁ r₂‖ ≤ M * err) :
    |(l / Y) * (cnt : ℝ) - 1 / ((q₁ : ℝ) * q₂)| ≤ (M + 3) * err := by
  have hqprod : (0 : ℝ) < (q₁ : ℝ) * q₂ := by positivity
  set s0 : ℝ := (S 0 0).re
  have h00c : S 0 0 = (s0 : ℂ) := (Complex.re_add_im (S 0 0)).symm.trans (by simp [s0, h00.2])
  let rest : ℂ := ∑ r₁ ∈ range q₁, ∑ r₂ ∈ range q₂,
    if r₁ = 0 ∧ r₂ = 0 then (0 : ℂ)
    else additiveChar ((r₁ : ℝ) / (q₁ : ℝ)) (-a₁) * additiveChar ((r₂ : ℝ) / (q₂ : ℝ)) (-a₂) * S r₁ r₂
  have hsplit : (∑ r₁ ∈ range q₁, ∑ r₂ ∈ range q₂,
      additiveChar ((r₁ : ℝ) / (q₁ : ℝ)) (-a₁) * additiveChar ((r₂ : ℝ) / (q₂ : ℝ)) (-a₂) * S r₁ r₂) =
      (s0 : ℂ) + rest := by
    dsimp only [rest]
    have h0_mem1 : 0 ∈ range q₁ := mem_range.mpr hq₁
    have h0_mem2 : 0 ∈ range q₂ := mem_range.mpr hq₂
    rw [← add_sum_erase _ _ h0_mem1, ← add_sum_erase _ _ h0_mem2]
    have h0c : additiveChar ((0 : ℕ) / (q₁ : ℝ)) (-a₁) * additiveChar ((0 : ℕ) / (q₂ : ℝ)) (-a₂) * S 0 0 = (s0 : ℂ) := by
      simp [additiveChar, h00c]
    rw [h0c]
    have hrest : (∑ r₁ ∈ range q₁, ∑ r₂ ∈ range q₂,
        if r₁ = 0 ∧ r₂ = 0 then (0 : ℂ)
        else additiveChar ((r₁ : ℝ) / (q₁ : ℝ)) (-a₁) * additiveChar ((r₂ : ℝ) / (q₂ : ℝ)) (-a₂) * S r₁ r₂) =
        (∑ r₂ ∈ (range q₂).erase 0, additiveChar ((0 : ℕ) / (q₁ : ℝ)) (-a₁) *
          additiveChar ((r₂ : ℝ) / (q₂ : ℝ)) (-a₂) * S 0 r₂) +
        (∑ r₁ ∈ (range q₁).erase 0, ∑ r₂ ∈ range q₂,
          additiveChar ((r₁ : ℝ) / (q₁ : ℝ)) (-a₁) * additiveChar ((r₂ : ℝ) / (q₂ : ℝ)) (-a₂) * S r₁ r₂) := by
      rw [← add_sum_erase _ _ h0_mem1, ← add_sum_erase _ _ h0_mem2]
      simp only [and_self, ↓reduceIte, zero_add]
      congr 1
      · exact sum_congr rfl fun r₂ hr₂ => ite_eq_right (fun h => (mem_erase.mp hr₂).1 h.2)
      · exact sum_congr rfl fun r₁ hr₁ => sum_congr rfl fun r₂ _ => ite_eq_right (fun h => (mem_erase.mp hr₁).1 h.1)
    rw [hrest]; abel
  have hdiff_c : (((l / Y) * (cnt : ℝ) - 1 / ((q₁ : ℝ) * q₂) : ℝ) : ℂ) =
      (((q₁ : ℂ) * (q₂ : ℂ))⁻¹) * ((((l / Y) * s0 - 1 : ℝ) : ℂ) + ((l / Y : ℝ) : ℂ) * rest) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, hfourier, hsplit]
    push_cast; ring
  have hnorm := congrArg norm hdiff_c
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast] at hnorm
  rw [hnorm]
  have hsum_le : ‖((l / Y : ℝ) : ℂ) * rest‖ ≤ ((q₁ : ℝ) * q₂) * (M * err) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ l / Y by positivity)]
    dsimp only [rest]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
    rw [mul_sum]
    calc _ ≤ ∑ r₁ ∈ range q₁, ∑ r₂ ∈ range q₂, M * err := by
            apply sum_le_sum; intro r₁ hr₁
            refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
            rw [mul_sum]; apply sum_le_sum; intro r₂ hr₂
            split_ifs with h0
            · rw [norm_zero, mul_zero]; positivity
            · rw [norm_mul, norm_mul]
              unfold additiveChar
              rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
              exact hnt r₁ hr₁ r₂ hr₂ h0
         _ = ((q₁ : ℝ) * q₂) * (M * err) := by simp [mul_assoc]
  have hinner : ‖((((l / Y) * s0 - 1 : ℝ) : ℂ) + ((l / Y : ℝ) : ℂ) * rest)‖ ≤
      ((q₁ : ℝ) * q₂) * ((M + 3) * err) := by
    apply (norm_add_le ..).trans
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1le : (1 : ℝ) ≤ (q₁ : ℝ) * q₂ := by
      have h1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
      have h2 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
      nlinarith
    have h3le : 3 * err ≤ ((q₁ : ℝ) * q₂) * (3 * err) := le_mul_of_one_le_left (by positivity) h1le
    linarith only [h00.1, h3le, hsum_le]
  calc ((q₁ : ℝ) * q₂)⁻¹ * _ ≤ ((q₁ : ℝ) * q₂)⁻¹ * (((q₁ : ℝ) * q₂) * ((M + 3) * err)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
       _ = (M + 3) * err := by field_simp [hqprod.ne']

end
end AllScalesEPSElliott
