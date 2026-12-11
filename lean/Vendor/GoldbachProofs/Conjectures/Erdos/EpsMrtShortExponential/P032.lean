import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.SumCoeff
import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P007
import Conjectures.Erdos.EpsMrtShortExponential.P009
import Conjectures.Erdos.EpsMrtShortExponential.P012
import Conjectures.Erdos.EpsMrtShortExponential.P013
import Conjectures.Erdos.EpsMrtShortExponential.P020
import Conjectures.Erdos.EpsMrtShortExponential.P021
import Conjectures.Erdos.EpsMrtShortExponential.P025
import Conjectures.Erdos.EpsMrtShortExponential.P026
import Conjectures.Erdos.EpsMrtShortExponential.P030
import Conjectures.Erdos.EpsMrtShortExponential.P031

section U32_0
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical BigOperators

theorem mrt_prime_avoidance_probability (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (A N : ℕ) [NeZero N] (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hmax : ∀ p ∈ P, (p : ℝ) ≤ Y) :
    (uniformFiniteLaw (Fin N)).probability (fun j => mrtPrimeAvoids P (A + j.val)) ≤
      Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) +
        Real.exp (2 * ∑ p ∈ P, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
  have hh := finite_interval_sieve (fun p : P => (p : ℕ)) (primeSet_pairwise_coprime P hP)
    A N (fun _ x => x = 0) r Y hY (fun p => hmax p p.property)
  have he : avoidsEvents univ (fun p : P => fun j : Fin N =>
      ((A + j.val : ℕ) : ZMod (p : ℕ)) = 0) =
      (fun j => mrtPrimeAvoids P (A + j.val)) := by
    funext j
    simp only [avoidsEvents, mem_univ, forall_true_left, mrtPrimeAvoids,
      Subtype.forall, ZMod.natCast_eq_zero_iff]
  simp only [he, oneFormBadDensity, Fintype.card_coe] at hh
  have ht := elementarySymmetric_exp_bound (univ : Finset P)
    (fun p => 1 / (p : ℝ)) (fun p _ => by positivity) (2 * r + 1) 2 (by norm_num)
  have hp := oneForm_product_bound P (fun p hp => (hP p hp).two_le)
  rw [prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)] at hp
  have hsum : (∑ p : P, 1 / (p : ℝ)) = ∑ p ∈ P, 1 / (p : ℝ) :=
    (sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => (1 : ℝ) / p)).symm
  rw [hsum] at ht
  exact hh.trans (add_le_add (add_le_add hp ht) le_rfl)

theorem mrt_missing_band_probability : ∃ C : ℝ, 0 < C ∧
    ∀ (P Q : ℝ), 2 ≤ P → P ≤ Q → ∀ (A N : ℕ) [NeZero N] (r : ℕ),
    (uniformFiniteLaw (Fin N)).probability
      (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A + j.val)) ≤
      C * Real.log P / Real.log Q +
        Real.exp (2 * ∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) *
          (((mrtPrimeBand P Q).card : ℝ) * Q + 1) ^ (2 * r) := by
  obtain ⟨C, hC, hprod⟩ := mrt_prime_band_product
  refine ⟨C, hC, ?_⟩
  intro P Q hP hPQ A N _ r
  have hQ : 0 ≤ Q := (by linarith : (0 : ℝ) ≤ P).trans hPQ
  have hh := mrt_prime_avoidance_probability (mrtPrimeBand P Q)
    (fun _ hp => mrtPrimeBand_prime hp) A N r Q hQ
    (fun _ hp => (mrtPrimeBand_bounds (by linarith) hQ hp).2)
  exact hh.trans (add_le_add (add_le_add (hprod P Q hP hPQ) le_rfl) le_rfl)

theorem mrtTypical_missing_union {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → Finset ℕ) (μ : FiniteLaw α) (n : α → ℕ) :
    μ.probability (fun x => ¬mrtTypical univ P (n x)) ≤
      ∑ i, μ.probability (fun x => mrtPrimeAvoids (P i) (n x)) := by
  have he : (fun x => ¬mrtTypical univ P (n x)) =
      (fun x => ∃ i, mrtPrimeAvoids (P i) (n x)) := by
    funext x
    simp only [mrtTypical, mem_univ, forall_true_left, mrtPrimeAvoids]
    push Not
    rfl
  rw [he]
  exact μ.probability_exists_le _

end TwoPointCorrelations

end OAI
end U32_0

section U32_1
namespace OAI

namespace TwoPointCorrelations

open Finset

noncomputable def mrtPrimePowerTail (a : ℝ) (X : ℕ) : Finset ℕ :=
  mrtPrimeBand (Real.exp ((Real.log (X:ℝ))^a)) X

theorem mrt_prime_power_tail_mass :
    ∃ C : ℝ, 0≤C ∧ ∀ a : ℝ, 0≤a → a≤1 → ∀ X : ℕ,
      1≤Real.log (X:ℝ) →
      (1-a)*Real.log (Real.log (X:ℝ))-C ≤
        ∑ p ∈ mrtPrimePowerTail a X, 1/(p:ℝ) := by
  obtain ⟨C,hC,hm⟩ := mrt_prime_band_mertens
  refine ⟨C,hC,?_⟩
  intro a ha ha1 X hL
  have hL0 : 0<Real.log (X:ℝ) := by linarith
  have hX0 : (0:ℝ)<X :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp hL0)
  have hpow : 1≤(Real.log (X:ℝ))^a := Real.one_le_rpow hL ha
  have hP : 2≤Real.exp ((Real.log (X:ℝ))^a) := by
    linarith [Real.add_one_le_exp ((Real.log (X:ℝ))^a)]
  have hPX : Real.exp ((Real.log (X:ℝ))^a) ≤ (X:ℝ) := by
    calc
      _ ≤ Real.exp (Real.log (X:ℝ)) := Real.exp_le_exp.mpr
        (Real.rpow_le_self_of_one_le hL ha1)
      _ = _ := Real.exp_log hX0
  have hh := (abs_le.mp (hm _ _ hP hPX)).1
  rw [Real.log_exp,Real.log_rpow hL0] at hh
  change (1-a)*Real.log (Real.log (X:ℝ))-C ≤
    ∑ p ∈ mrtPrimeBand (Real.exp ((Real.log (X:ℝ))^a)) X, 1/(p:ℝ)
  linarith

end TwoPointCorrelations

end OAI
end U32_1

section U32_2
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical ComplexConjugate

lemma mrt_line_one_euler_term (F : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    LSeries.term F (1 + (t : ℂ) * Complex.I) n = mrtPrimeEulerTerm F t n := by
  have he : conj (mrtArchimedeanTwist t n) =
      Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
    rw [mrtArchimedeanTwist, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [mrt_line_one_term F hn t, mrtPrimeEulerTerm, he]
  ring

lemma mrt_LSeries_term_pow (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (s : ℂ) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    LSeries.term F s (p ^ k) = (LSeries.term F s p) ^ k := by
  induction k with
  | zero => simp [LSeries.term, hF1]
  | succ k ih =>
    calc
      _ = LSeries.term F s (p ^ k * p) := by rw [pow_succ]
      _ = LSeries.term F s (p ^ k) * LSeries.term F s p :=
        mrt_LSeries_term_mul F hF s (pow_pos hp k) hp
      _ = _ := by rw [ih, pow_succ]

lemma mrt_LSeries_term_coprime_mul (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (s : ℂ) {m n : ℕ} (_h : m.Coprime n) :
    LSeries.term F s (m * n) = LSeries.term F s m * LSeries.term F s n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  exact mrt_LSeries_term_mul F hF s (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)

lemma mrt_prime_euler_norm_lt_one (F : ℕ → ℂ) (hF : OneBounded F)
    (t : ℝ) {p : ℕ} (hp : p.Prime) : ‖mrtPrimeEulerTerm F t p‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    _ ≤ (1 : ℝ) / p := mrtPrimeEulerTerm_norm_le F t hp.pos (hF p hp.pos)
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    _ < 1 := by norm_num

theorem mrt_smooth_euler_product (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) :
    Summable (fun n : Nat.smoothNumbers (N + 1) =>
      ‖LSeries.term F (1 + (t : ℂ) * Complex.I) n‖) ∧
    HasSum (fun n : Nat.smoothNumbers (N + 1) =>
      LSeries.term F (1 + (t : ℂ) * Complex.I) n)
      (∏ p ∈ primesUpTo N, (1 - mrtPrimeEulerTerm F t p)⁻¹) := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have h1 : LSeries.term F s 1 = 1 := by simp [LSeries.term, hF1]
  have hlocal (p : ℕ) (hp : p.Prime) (k : ℕ) :
      LSeries.term F s (p ^ k) = (mrtPrimeEulerTerm F t p) ^ k := by
    rw [mrt_LSeries_term_pow F hF1 hF s hp.pos k,
      mrt_line_one_euler_term F hp.ne_zero t]
  have hnorm : ∀ {p : ℕ}, p.Prime →
      Summable (fun k : ℕ => ‖LSeries.term F s (p ^ k)‖) := by
    intro p hp
    simpa only [hlocal p hp, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg _)
        (mrt_prime_euler_norm_lt_one F hFb t hp))
  obtain ⟨hs, he⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    h1 (fun {_ _} h => mrt_LSeries_term_coprime_mul F hF s h) hnorm (N + 1)
  have hprod : (∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, LSeries.term F s (p ^ k)) =
      ∏ p ∈ primesUpTo N, (1 - mrtPrimeEulerTerm F t p)⁻¹ := by
    change (∏ p ∈ primesUpTo N, ∑' k : ℕ, LSeries.term F s (p ^ k)) = _
    apply prod_congr rfl
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    calc
      _ = ∑' k : ℕ, (mrtPrimeEulerTerm F t p) ^ k := tsum_congr (hlocal p hprime)
      _ = _ := (hasSum_geometric_of_norm_lt_one
        (mrt_prime_euler_norm_lt_one F hFb t hprime)).tsum_eq
  rw [hprod] at he
  exact ⟨hs, he⟩

theorem mrt_smooth_euler_distance_bound (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) :
    ‖∑' n : Nat.smoothNumbers (N + 1), LSeries.term F (1 + (t : ℂ) * Complex.I) n‖ ≤
      Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance F (mrtArchimedeanTwist t) N +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) := by
  rw [(mrt_smooth_euler_product F hF1 hF hFb N t).2.tsum_eq]
  exact mrt_finite_euler_distance_bound F hFb t N

end TwoPointCorrelations

end OAI
end U32_2

section U32_3
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_correction_finite_sum (F : ℕ → ℂ) (hF : Multiplicative F) (hF1 : F 1=1)
    {n B : ℕ} (hn : 0 < n) (hnB : n ≤ B) :
    F n = ∑ d ∈ Icc 1 B,
      mrtCorrection F d*dilationSequence d (mrtCompletePart F) n := by
  rw [mrt_multiplicative_divisor_sum F hF hF1 hn]
  have hsub : n.divisors ⊆ Icc 1 B := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hn,(Nat.le_of_dvd hn hdvd).trans hnB⟩
  calc
    _ = ∑ d ∈ n.divisors, mrtCorrection F d*dilationSequence d (mrtCompletePart F) n := by
      apply sum_congr rfl
      intro d hd
      simp only [dilationSequence,(Nat.mem_divisors.mp hd).1,ite_true]
    _ = _ := sum_subset hsub (by
      intro d _ hd
      have hnot : ¬d ∣ n := fun h => hd (Nat.mem_divisors.mpr ⟨h,hn.ne'⟩)
      simp only [dilationSequence,hnot,ite_false,mul_zero])

lemma mrt_correction_short_sum_fixed (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1=1) (H v B : ℕ) (hv : v+H ≤ B) (α : ℝ) :
    shortExponentialSum F H α (v:ℕ) =
      ∑ d ∈ Icc 1 B, mrtCorrection F d*
        shortExponentialSum (dilationSequence d (mrtCompletePart F)) H α (v:ℕ) := by
  simp only [shortExponentialSum_at_nat]
  calc
    _ = ∑ n ∈ Icc (v+1) (v+H),
        (∑ d ∈ Icc 1 B, mrtCorrection F d*dilationSequence d (mrtCompletePart F) n)*
          additiveCharacter α n := by
      apply sum_congr rfl
      intro n hn
      rw [mrt_correction_finite_sum F hF hF1
        (by have hh := (mem_Icc.mp hn).1; omega) ((mem_Icc.mp hn).2.trans hv)]
    _ = _ := by
      simp only [sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]

theorem mrt_correction_short_sum (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1=1) (H v : ℕ) (α : ℝ) :
    shortExponentialSum F H α (v:ℕ) =
      ∑ d ∈ Icc 1 (v+H), mrtCorrection F d*
        shortExponentialSum (mrtCompletePart F) ((v+H)/d-v/d) (d*α) (v/d:ℕ) := by
  rw [mrt_correction_short_sum_fixed F hF hF1 H v (v+H) le_rfl α]
  apply sum_congr rfl
  intro d hd
  rw [shortExponentialSum_dilation _ d H v (mem_Icc.mp hd).1 α]

lemma mrt_dilation_prefix_count (d B : ℕ) (hd : 0 < d) :
    (∑ n ∈ range B, if d ∣ n+1 then (1:ℝ) else 0) = (B/d:ℕ) := by
  have he : (∑ n ∈ range B, if d ∣ n+1 then (1:ℝ) else 0) =
      ∑ n ∈ Icc 1 B, if d ∣ n then (1:ℝ) else 0 := by
    apply sum_bij (fun n _ => n+1)
    · intro n hn
      exact mem_Icc.mpr ⟨by omega,by have hh := mem_range.mp hn; omega⟩
    · intro n _ m _ hnm
      omega
    · intro n hn
      obtain ⟨hn1,hnB⟩ := mem_Icc.mp hn
      exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
    · intro n _
      rfl
  rw [he,← sum_filter]
  calc
    _ = ∑ _m ∈ Icc 1 (B/d), (1:ℝ) := by
      symm
      apply sum_bij (fun m _ => d*m)
      · intro m hm
        obtain ⟨hm1,hmB⟩ := mem_Icc.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hm1,
          by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hmB⟩,
          dvd_mul_right d m⟩
      · intro m _ n _ hmn
        exact Nat.eq_of_mul_eq_mul_left hd hmn
      · intro n hn
        obtain ⟨hnI,hdiv⟩ := mem_filter.mp hn
        obtain ⟨hn1,hnB⟩ := mem_Icc.mp hnI
        exact ⟨n/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdiv) hd,
          Nat.div_le_div_right hnB⟩,Nat.mul_div_cancel' hdiv⟩
      · intro _ _
        rfl
    _ = _ := by simp

lemma mrt_dilation_short_integral (G : ℕ → ℂ) (hG : OneBounded G)
    (d X H : ℕ) (hd : 0 < d) (α : ℝ) :
    shortExponentialIntegral (dilationSequence d G) X H α ≤ (H:ℝ)*( (X+H)/d:ℕ) := by
  have hpoint (n : ℕ) (hn : 0 < n) :
      ‖dilationSequence d G n-(0:ℂ)‖ ≤ if d ∣ n then (1:ℝ) else 0 := by
    by_cases hdn : d ∣ n
    · simpa only [dilationSequence,hdn,ite_true,sub_zero] using
        hG (n/d) (Nat.div_pos (Nat.le_of_dvd hn hdn) hd)
    · simp only [dilationSequence,hdn,ite_false,sub_self,norm_zero,le_refl]
  have hz (v : ℕ) : shortWindowSum (fun _ => (0:ℂ)) H α v = 0 := by
    simp only [shortWindowSum,zero_mul,sum_const_zero]
  have he := window_error_from_density (dilationSequence d G) (fun _ => (0:ℂ))
    (fun n => if d ∣ n then (1:ℝ) else 0) (fun _ => by split_ifs <;> positivity)
    hpoint H X α
  rw [mrt_dilation_prefix_count d (X+H) hd] at he
  simpa only [shortExponentialIntegral_eq_sum,norm_shortExponentialSum_eq_window,hz,sub_zero] using he

lemma mrt_correction_integral_sum (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1=1) (X H : ℕ) (α : ℝ) :
    shortExponentialIntegral F X H α ≤
      ∑ d ∈ Icc 1 (X+H), ‖mrtCorrection F d‖*
        shortExponentialIntegral (dilationSequence d (mrtCompletePart F)) X H α := by
  simp only [shortExponentialIntegral_eq_sum]
  calc
    _ ≤ ∑ v ∈ range X, ∑ d ∈ Icc 1 (X+H), ‖mrtCorrection F d‖*
        ‖shortExponentialSum (dilationSequence d (mrtCompletePart F)) H α (v:ℕ)‖ := by
      apply sum_le_sum
      intro v hv
      rw [mrt_correction_short_sum_fixed F hF hF1 H v (X+H)
        (by have hh := mem_range.mp hv; omega) α]
      simpa only [norm_mul] using norm_sum_le (Icc 1 (X+H))
        (fun d => mrtCorrection F d*
          shortExponentialSum (dilationSequence d (mrtCompletePart F)) H α (v:ℕ))
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

theorem mrt_correction_short_integral_tail (F : ℕ → ℂ) (hF : Multiplicative F)
    (hFb : OneBounded F) (hF1 : F 1=1) (X H W : ℕ) (hW : 0 < W)
    (hHX : H ≤ X) (α : ℝ) :
    shortExponentialIntegral F X H α ≤
      (∑ d ∈ (Icc 1 (X+H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖*
        shortExponentialIntegral (dilationSequence d (mrtCompletePart F)) X H α) +
      2*mrtCorrectionBound*X*H*(W:ℝ)^(-(1/4:ℝ)) := by
  let U := (Icc 1 (X+H)).filter (fun d => ¬d ≤ W)
  have htail : (∑ d ∈ U, ‖mrtCorrection F d‖*
      shortExponentialIntegral (dilationSequence d (mrtCompletePart F)) X H α) ≤
      2*mrtCorrectionBound*X*H*(W:ℝ)^(-(1/4:ℝ)) := by
    have hm := mrt_correction_tail_bound F hFb hF1 hW U
      (fun d hd => by have hh := (mem_filter.mp hd).2; omega)
    calc
      _ ≤ (H:ℝ)*(X+H)*(∑ d ∈ U, ‖mrtCorrection F d‖/(d:ℝ)) := by
        rw [mul_sum]
        apply sum_le_sum
        intro d hd
        have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hi := mrt_dilation_short_integral (mrtCompletePart F)
          (mrtCompletePart_oneBounded F hFb) d X H hd0 α
        calc
          _ ≤ ‖mrtCorrection F d‖*((H:ℝ)*((X+H)/d:ℕ)) :=
            mul_le_mul_of_nonneg_left hi (norm_nonneg _)
          _ ≤ ‖mrtCorrection F d‖*((H:ℝ)*((X+H:ℕ):ℝ)/(d:ℝ)) := by
            have hh₀ : (((X+H)/d:ℕ):ℝ) ≤ ((X+H:ℕ):ℝ)/(d:ℝ) := Nat.cast_div_le
            have hh : (H:ℝ)*((X+H)/d:ℕ) ≤ (H:ℝ)*(((X+H:ℕ):ℝ)/(d:ℝ)) :=
              mul_le_mul_of_nonneg_left hh₀ (Nat.cast_nonneg H)
            simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hh (norm_nonneg (mrtCorrection F d))
          _ = _ := by push_cast; ring
      _ ≤ (H:ℝ)*(X+H)*(mrtCorrectionBound*(W:ℝ)^(-(1/4:ℝ))) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
        have hHXr : (H:ℝ) ≤ X := by exact_mod_cast hHX
        have hC : 0 ≤ mrtCorrectionBound*(W:ℝ)^(-(1/4:ℝ)) := by
          unfold mrtCorrectionBound
          positivity
        have hh := mul_le_mul_of_nonneg_right hHXr
          (mul_nonneg (Nat.cast_nonneg H) hC)
        nlinarith
  calc
    _ ≤ ∑ d ∈ Icc 1 (X+H), ‖mrtCorrection F d‖*
        shortExponentialIntegral (dilationSequence d (mrtCompletePart F)) X H α :=
      mrt_correction_integral_sum F hF hF1 X H α
    _ = _ + ∑ d ∈ U, ‖mrtCorrection F d‖*
        shortExponentialIntegral (dilationSequence d (mrtCompletePart F)) X H α :=
      (sum_filter_add_sum_filter_not _ (fun d => d ≤ W) _).symm
    _ ≤ _ := add_le_add le_rfl htail

end TwoPointCorrelations

end OAI
end U32_3

section U32_4
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem minor_arc_packing_sum {ι : Type*} (S : Finset ι) (x w : ι → ℝ)
    (δ V R : ℝ) (hδ : 0 < δ) (hV : 0 ≤ V)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|)
    (hx : ∀ i ∈ S, |x i| ≤ R) (hw : ∀ i ∈ S, w i ≤ V)
    (hwinv : ∀ i ∈ S, 0 < |x i| → w i ≤ 1 / |x i|) :
    (∑ i ∈ S, w i) ≤ 2 * V + (2 / δ) * (1 + Real.log (⌈R / δ⌉₊ : ℝ)) := by
  let L := ⌈R / δ⌉₊
  let b := fun i => ⌊|x i| / δ⌋₊
  let F := fun j : ℕ => S.filter (fun i => b i = j)
  have hindex (i : ι) (hi : i ∈ S) : b i ≤ L := by
    apply Nat.floor_le_of_le
    exact (div_le_div_of_nonneg_right (hx i hi) hδ.le).trans (Nat.le_ceil _)
  have hband (j : ℕ) (i : ι) (hi : i ∈ F j) :
      (j : ℝ) * δ ≤ |x i| ∧ |x i| < (j : ℝ) * δ + δ := by
    have he : b i = j := (mem_filter.mp hi).2
    have hl := Nat.floor_le (div_nonneg (abs_nonneg (x i)) hδ.le)
    have hu := Nat.lt_floor_add_one (|x i| / δ)
    change ((b i : ℕ) : ℝ) ≤ |x i| / δ at hl
    change |x i| / δ < (b i : ℝ) + 1 at hu
    rw [he] at hl hu
    constructor
    · exact (le_div_iff₀ hδ).mp hl
    · have hh := (div_lt_iff₀ hδ).mp hu
      nlinarith
  have hcard (j : ℕ) : (F j).card ≤ 2 := by
    refine (card_le_card (s := F j) (t := S.filter (fun i =>
      (j : ℝ) * δ ≤ |x i| ∧ |x i| < (j : ℝ) * δ + δ)) ?_).trans
      (minor_arc_absolute_band_packing S x δ ((j : ℝ) * δ) hsep)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hband j i hi⟩
  have hzero : (∑ i ∈ F 0, w i) ≤ 2 * V := by
    calc
      _ ≤ ∑ _i ∈ F 0, V := sum_le_sum (fun i hi => hw i (mem_filter.mp hi).1)
      _ = ((F 0).card : ℝ) * V := by simp
      _ ≤ 2 * V := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard 0) hV
  have hpiece (j : ℕ) (hj : j ∈ Icc 1 L) : (∑ i ∈ F j, w i) ≤ 2 / (δ * j) := by
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
    have hbound (i : ι) (hi : i ∈ F j) : w i ≤ 1 / (δ * j) := by
      have hlo := (hband j i hi).1
      have hpos : 0 < |x i| := (mul_pos hj0 hδ).trans_le hlo
      apply (hwinv i (mem_filter.mp hi).1 hpos).trans
      exact one_div_le_one_div_of_le (mul_pos hδ hj0) (by nlinarith)
    calc
      _ ≤ ∑ _i ∈ F j, 1 / (δ * j) := sum_le_sum hbound
      _ = ((F j).card : ℝ) * (1 / (δ * j)) := by simp
      _ ≤ 2 * (1 / (δ * j)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard j) (by positivity)
      _ = _ := by ring
  have hpartition : (∑ i ∈ S, w i) = ∑ j ∈ Icc 0 L, ∑ i ∈ F j, w i := by
    symm
    exact sum_fiberwise_of_maps_to (fun i hi => mem_Icc.mpr ⟨Nat.zero_le _, hindex i hi⟩) _
  have hsplit : (∑ j ∈ Icc 0 L, ∑ i ∈ F j, w i) =
      (∑ i ∈ F 0, w i) + ∑ j ∈ Icc 1 L, ∑ i ∈ F j, w i := by
    have he : Icc 0 L = insert 0 (Icc 1 L) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp)]
  have hharm : (∑ j ∈ Icc 1 L, 2 / (δ * j)) ≤
      (2 / δ) * (1 + Real.log (L : ℝ)) := by
    calc
      _ = (2 / δ) * (harmonic L : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log L) (by positivity)
  rw [hpartition, hsplit]
  exact add_le_add hzero ((sum_le_sum hpiece).trans hharm)

end TwoPointCorrelations

end OAI
end U32_4

section U32_5
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_separated_cauchy_sum {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |x i-x j|) :
    (∑ i ∈ S, 1/(1+(x i)^2)) ≤ 8 := by
  let b := fun i => ⌊|x i|⌋₊
  let L := S.sup b
  let F := fun j => S.filter (fun i => b i = j)
  have hindex (i : ι) (hi : i ∈ S) : b i ≤ L := le_sup hi
  have hband (j : ℕ) (i : ι) (hi : i ∈ F j) :
      (j:ℝ) ≤ |x i| ∧ |x i| < (j:ℝ)+1 := by
    have he := (mem_filter.mp hi).2
    have hl := Nat.floor_le (abs_nonneg (x i))
    have hu := Nat.lt_floor_add_one |x i|
    change (b i:ℝ) ≤ |x i| at hl
    change |x i| < (b i:ℝ)+1 at hu
    rw [he] at hl hu
    exact ⟨hl,hu⟩
  have hcard (j : ℕ) : (F j).card ≤ 2 := by
    apply (card_le_card (s := F j) (t := S.filter
      (fun i => (j:ℝ) ≤ |x i| ∧ |x i| < (j:ℝ)+1)) ?_).trans
      (minor_arc_absolute_band_packing S x 1 j hsep)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hband j i hi⟩
  have hpiece (j : ℕ) : (∑ i ∈ F j, 1/(1+(x i)^2)) ≤ 2/(1+(j:ℝ)^2) := by
    calc
      _ ≤ ∑ _i ∈ F j, 1/(1+(j:ℝ)^2) := by
        apply sum_le_sum
        intro i hi
        have hs := pow_le_pow_left₀ (Nat.cast_nonneg j) (hband j i hi).1 2
        rw [sq_abs] at hs
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = ((F j).card:ℝ)/(1+(j:ℝ)^2) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard j) (by positivity)
  have hpartition : (∑ i ∈ S, 1/(1+(x i)^2)) =
      ∑ j ∈ Icc 0 L, ∑ i ∈ F j, 1/(1+(x i)^2) := by
    symm
    exact sum_fiberwise_of_maps_to
      (fun i hi => mem_Icc.mpr ⟨Nat.zero_le _, hindex i hi⟩) _
  have hI : Icc 0 L = insert 0 (Ioc 0 L) := by
    ext j
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  have htail := mrt_quadratic_gap_sum (by norm_num : (0:ℝ)<1) L
  simp only [div_one] at htail
  rw [hpartition]
  apply (sum_le_sum (fun j _ => hpiece j)).trans
  rw [hI, sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_pow (by omega : 2≠0), add_zero, div_one]
  have he : (∑ j ∈ Ioc 0 L, 2/(1+(j:ℝ)^2)) =
      2 * ∑ j ∈ Ioc 0 L, (1+(j:ℝ)^2)⁻¹ := by
    simp only [div_eq_mul_inv, mul_sum]
  rw [he]
  linarith

theorem mrt_sparse_weighted_row_energy {ι : Type*} (K : Finset ι)
    (w freq : ι → ℝ) (a : ι → ℂ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (S : Finset ℝ) (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖mrtExponentialPolynomial K (fun n => (w n:ℂ)) freq (t-s)‖ ≤
        A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial K (fun n => (w n:ℂ)*a n) freq t‖^2) ≤
      (8*A+(S.card:ℝ)*D) * ∑ n ∈ K, w n*‖a n‖^2 := by
  apply mrt_sparse_weighted_polynomial_energy K w freq a hw S (by positivity)
  intro t ht
  have hc : (∑ s ∈ S, 1/(1+(t-s)^2)) ≤ 8 := by
    apply mrt_separated_cauchy_sum S (fun s => t-s)
    intro s hs u hu hsu
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hsep s hs u hu hsu
  calc
    _ ≤ ∑ s ∈ S, (A/(1+(t-s)^2)+D) := sum_le_sum (fun s hs => hkernel t ht s hs)
    _ = A*(∑ s ∈ S, 1/(1+(t-s)^2))+(S.card:ℝ)*D := by
      simp only [sum_add_distrib, div_eq_mul_inv, mul_sum, sum_const, nsmul_eq_mul,
        one_mul]
    _ ≤ A*8+(S.card:ℝ)*D := add_le_add (mul_le_mul_of_nonneg_left hc hA) le_rfl
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U32_5

section U32_6
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical ComplexConjugate

lemma minor_arc_origin_kernel_sum (X M A B C D H : ℕ) (hA : 0 < A)
    (hB0 : 0 < B) (hC0 : 0 < C) (hD0 : 0 < D)
    (hB : B ≤ 2 * A) (hC : C ≤ 2 * A) (hD : D ≤ 2 * A)
    (z₁ z₂ z₃ z₄ : ℕ → ℂ) (hz₁ : ∀ k, ‖z₁ k‖ ≤ 1) (hz₂ : ∀ k, ‖z₂ k‖ ≤ 1)
    (hz₃ : ∀ k, ‖z₃ k‖ ≤ 1) (hz₄ : ∀ k, ‖z₄ k‖ ≤ 1)
    (β₁ β₂ β₃ β₄ V : ℝ) (hV : (H : ℝ) / A + 1 ≤ V) :
    (∑ k ∈ range X, ∑ l ∈ range X, ∑ r ∈ range X, ∑ s ∈ range X,
      ‖∑ m ∈ range M,
        minorArcWindowTerm M A k H (z₁ k) β₁ m * minorArcWindowTerm M B l H (z₂ l) β₂ m *
          conj (minorArcWindowTerm M C r H (z₃ r) β₃ m) *
          conj (minorArcWindowTerm M D s H (z₄ s) β₄ m)‖) ≤
      (X * (3 * H + 1) ^ 3 : ℕ) * minorArcGeometricBound V (β₁ + β₂ - β₃ - β₄) := by
  let Q := ((range X) ×ˢ (range X)) ×ˢ ((range X) ×ˢ (range X))
  let S := fun v : (ℕ × ℕ) × (ℕ × ℕ) =>
    (minorArcWindowInterval M A v.1.1 H ∩ minorArcWindowInterval M B v.1.2 H) ∩
      (minorArcWindowInterval M C v.2.1 H ∩ minorArcWindowInterval M D v.2.2 H)
  let T := Q.filter (fun v => (S v).Nonempty)
  let K := minorArcGeometricBound V (β₁ + β₂ - β₃ - β₄)
  have hV0 : 0 ≤ V := by
    have h : 0 ≤ (H : ℝ) / A := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hK : 0 ≤ K := minor_arc_geometric_nonneg hV0 _
  have hcard : T.card ≤ X * (3 * H + 1) ^ 3 := by
    apply minor_arc_origin_quadruples X H A B C D hA hB hC hD T
    rintro ⟨⟨k, l⟩, ⟨r, s⟩⟩ hv
    obtain ⟨hvQ, m, hm⟩ := mem_filter.mp hv
    have hkX := (mem_product.mp (mem_product.mp hvQ).1).1
    obtain ⟨hm₁, hm₂⟩ := mem_inter.mp hm
    obtain ⟨hmA, hmB⟩ := mem_inter.mp hm₁
    obtain ⟨hmC, hmD⟩ := mem_inter.mp hm₂
    exact ⟨mem_range.mp hkX, m,
      ((mem_minorArcWindowInterval M A k H m hA).mp hmA).2,
      ((mem_minorArcWindowInterval M B l H m hB0).mp hmB).2,
      ((mem_minorArcWindowInterval M C r H m hC0).mp hmC).2,
      ((mem_minorArcWindowInterval M D s H m hD0).mp hmD).2⟩
  have hz (k l r s : ℕ) : ‖z₁ k * z₂ l * conj (z₃ r) * conj (z₄ s)‖ ≤ 1 := by
    simp only [norm_mul, Complex.norm_conj]
    calc
      ‖z₁ k‖ * ‖z₂ l‖ * ‖z₃ r‖ * ‖z₄ s‖ ≤ 1 * 1 * 1 * 1 := by
        gcongr <;> first | exact hz₁ _ | exact hz₂ _ | exact hz₃ _ | exact hz₄ _
      _ = 1 := by norm_num
  calc
    _ ≤ ∑ k ∈ range X, ∑ l ∈ range X, ∑ r ∈ range X, ∑ s ∈ range X,
        if (S ((k, l), (r, s))).Nonempty then K else 0 := by
      repeat' apply sum_le_sum fun _ _ => ?_
      exact minor_arc_window_product_support M A B C D _ _ _ _ H hA _ _ _ _
        β₁ β₂ β₃ β₄ V (hz _ _ _ _) hV
    _ = ∑ v ∈ Q, if (S v).Nonempty then K else 0 := by
      simp only [Q, sum_product]
    _ = (T.card : ℝ) * K := by
      rw [← sum_filter]
      simp only [T, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hcard) hK

end TwoPointCorrelations

end OAI
end U32_6

section U32_7
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical ComplexConjugate

noncomputable def halaszScaledFrequency {k : ℕ} (γ : Fin k → ℝ)
    (m : Fin k → ℤ) : Fin k → AddCircle (1:ℝ) :=
  fun j => ((γ j*(m j:ℝ):ℝ):AddCircle (1:ℝ))

lemma halasz_scaled_character_symm {k : ℕ} (γ : Fin k → ℝ) (m n : Fin k → ℤ) :
    halaszVinogradovCharacter m (halaszScaledFrequency γ n)=
      halaszVinogradovCharacter n (halaszScaledFrequency γ m) := by
  unfold halaszVinogradovCharacter halaszScaledFrequency
  apply prod_congr rfl
  intro j _
  rw [fourier_coe_apply,fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma halasz_scaled_frequency_sub {k : ℕ} (γ : Fin k → ℝ) (m n : Fin k → ℤ) :
    halaszScaledFrequency γ m-halaszScaledFrequency γ n=
      halaszScaledFrequency γ (m-n) := by
  funext j
  simp only [halaszScaledFrequency,Pi.sub_apply,Int.cast_sub,← AddCircle.coe_sub,mul_sub]

lemma halasz_scaled_norm_abs (γ d : ℝ) :
    ‖((|γ| * d:ℝ):AddCircle (1:ℝ))‖=‖((γ*d:ℝ):AddCircle (1:ℝ))‖ := by
  rcases le_total 0 γ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_mul,AddCircle.coe_neg,norm_neg]

lemma halasz_scaled_near_abs {k : ℕ} (γ δ : Fin k → ℝ) (m n : Fin k → ℤ) :
    HalaszWindowNear δ (halaszScaledFrequency γ m) (halaszScaledFrequency γ n) ↔
      HalaszWindowNear δ (halaszScaledFrequency (fun j => |γ j|) m)
        (halaszScaledFrequency (fun j => |γ j|) n) := by
  unfold HalaszWindowNear halaszScaledFrequency
  simp only [← AddCircle.coe_sub,← mul_sub,halasz_scaled_norm_abs]

lemma halasz_weighted_character_power {k M : ℕ} (s : ℕ) (a : Fin M → ℂ)
    (α : Fin k → AddCircle (1:ℝ)) :
    (∑ b : Fin M,a b*halaszVinogradovCharacter
      (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)) α)^s=
      ∑ x : Fin s → Fin M,(∏ i,a (x i))*
        halaszVinogradovCharacter (halaszVinogradovFrequency k x) α := by
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,← halasz_vinogradov_character_sum]
  congr 2
  ext j
  simp [halaszVinogradovFrequency]

lemma halasz_scaled_power {k M : ℕ} (s : ℕ) (γ : Fin k → ℝ)
    (a : Fin M → ℂ) (m : Fin k → ℤ) :
    (∑ b : Fin M,a b*halaszVinogradovCharacter m
      (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))))^s=
      ∑ x : Fin s → Fin M,(∏ i,a (x i))*
        halaszVinogradovCharacter m
          (halaszScaledFrequency γ (halaszVinogradovFrequency k x)) := by
  simp_rw [halasz_scaled_character_symm γ m]
  rw [halasz_weighted_character_power]

end TwoPointCorrelations

end OAI
end U32_7

section U32_8
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical ComplexConjugate

lemma halasz_character_window_inner {k : ℕ} (δ : Fin k → ℝ)
    (m : Fin k → ℤ) (β : Fin k → AddCircle (1:ℝ)) :
    inner ℂ (halaszCharacterL2 m) (halaszWindowL2 δ β)=
      halaszVinogradovCharacter m β*
        ∫ α,conj (halaszVinogradovCharacter m α)*halaszTorusWindow δ α
          ∂halaszVinogradovHaar k := by
  rw [L2.inner_def]
  have he : (∫ α,inner ℂ (halaszCharacterL2 m α) (halaszWindowL2 δ β α)
      ∂halaszVinogradovHaar k)=
      ∫ α,conj (halaszVinogradovCharacter m α)*halaszTorusWindow δ (α+β)
        ∂halaszVinogradovHaar k := by
    apply integral_congr_ae
    filter_upwards [halasz_character_l2_coe m,halasz_window_l2_coe δ β] with α hm hb
    rw [hm,hb]
    simp only [RCLike.inner_apply']
  rw [he,halasz_torus_fourier_translation]

theorem halasz_window_sampling {ι : Type*} {k : ℕ}
    (B : Finset ι) (S : Finset (Fin k → ℤ))
    (β : ι → Fin k → AddCircle (1:ℝ)) (a : ι → ℂ) (δ : Fin k → ℝ)
    (ha : ∀ b∈B,‖a b‖≤1) (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (hphase : ∀ m∈S,∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)^2*(∑ m∈S,‖∑ b∈B,a b*halaszVinogradovCharacter m (β b)‖^2)≤
      (∏ j,2*δ j)*
        (((B×ˢB).filter (fun p => HalaszWindowNear δ (β p.1) (β p.2))).card:ℝ) := by
  let u := ∑ b∈B,a b • halaszWindowL2 δ (β b)
  have he (m : Fin k → ℤ) : inner ℂ (halaszCharacterL2 m) u=
      (∫ α,conj (halaszVinogradovCharacter m α)*halaszTorusWindow δ α
        ∂halaszVinogradovHaar k)*
      (∑ b∈B,a b*halaszVinogradovCharacter m (β b)) := by
    simp only [u,inner_sum,inner_smul_right,halasz_character_window_inner,mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have hb := mrt_gram_analysis S halaszCharacterL2 u (B := 1) (by norm_num)
    (fun m hm => by
      simp only [halasz_character_l2_inner,apply_ite norm,norm_one,norm_zero]
      simp [hm])
  have hs := halasz_synthesis_overlap B (fun b => halaszWindowL2 δ (β b)) a
    (fun b c => HalaszWindowNear δ (β b) (β c)) ha
    (fun b _ c _ => halasz_window_l2_overlap δ hδ hδhalf (β b) (β c))
  apply le_trans _ (hb.trans (by simpa only [one_mul] using hs))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [he,norm_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (prod_nonneg (fun j _ => hδ j))
    (halasz_torus_window_coefficient δ m hδ hδhalf (hphase m hm)) 2

end TwoPointCorrelations

end OAI
end U32_8

section U32_9
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Finset Set
open scoped Classical

lemma mrt_interval_sum_sq_box (S : Finset ℕ) (a : ℕ → ℂ)
    (b c d e : ℝ) :
    Integrable (fun z : ℝ × ℝ => ‖mrtIntervalSum S a z.1 z.2‖ ^ 2)
      ((volume.restrict (Ioc b c)).prod (volume.restrict (Ioc d e))) := by
  apply integrableOn_univ.mp
  exact mrt_interval_sum_sq_integrableOn S a (measure_ne_top _ _)
    measurable_fst measurable_snd

lemma mrt_interval_sum_sq_inner (S : Finset ℕ) (a : ℕ → ℂ)
    (b c : ℝ) {d e : ℝ} (hde : d ≤ e) :
    IntervalIntegrable (fun x => ∫ w in d..e, ‖mrtIntervalSum S a x w‖ ^ 2)
      volume b c := by
  rw [intervalIntegrable_iff]
  simp_rw [intervalIntegral.integral_of_le hde]
  exact (mrt_interval_sum_sq_box S a (min b c) (max b c) d e).integral_prod_left

lemma mrt_interval_sum_sq_swap (S : Finset ℕ) (a : ℕ → ℂ)
    {b c d e : ℝ} (hbc : b ≤ c) (hde : d ≤ e) :
    (∫ x in b..c, ∫ w in d..e, ‖mrtIntervalSum S a x w‖ ^ 2) =
      ∫ w in d..e, ∫ x in b..c, ‖mrtIntervalSum S a x w‖ ^ 2 := by
  simp_rw [intervalIntegral.integral_of_le hbc, intervalIntegral.integral_of_le hde]
  exact integral_integral_swap (mrt_interval_sum_sq_box S a b c d e)

theorem mrt_additive_window_rectangular (S : Finset ℕ) (a : ℕ → ℂ)
    {N h : ℝ} (hN : 0 < N) (hh : 0 < h) (hhN : h ≤ N) :
    (∫ x in N..2 * N, ‖mrtIntervalSum S a x h‖ ^ 2) ≤
      (2 / h) * ∫ x in N..3 * N, ∫ w in 0..3 * h,
        ‖mrtIntervalSum S a x w‖ ^ 2 := by
  let A : ℝ → ℝ := fun x => ∫ w in 0..3 * h, ‖mrtIntervalSum S a x w‖ ^ 2
  have hAi (b c : ℝ) : IntervalIntegrable A volume b c :=
    mrt_interval_sum_sq_inner S a b c (by positivity)
  have hApos (x : ℝ) : 0 ≤ A x :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
  have hp (x : ℝ) : ‖mrtIntervalSum S a x h‖ ^ 2 ≤ h⁻¹ * (A x + A (x + h)) := by
    apply (mrt_interval_sum_averaged_sq S a x hh).trans
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
    apply add_le_add
    · exact intervalIntegral.integral_mono_interval hh.le (by linarith) le_rfl
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (mrt_interval_sum_sq_intervalIntegrable S a measurable_const measurable_id 0 (3*h))
    · rw [show (∫ w in h..3*h, ‖mrtIntervalSum S a (x+h) (w-h)‖ ^ 2) =
          ∫ w in 0..2*h, ‖mrtIntervalSum S a (x+h) w‖ ^ 2 by
          have he : 3*h-h = 2*h := by ring
          simpa only [sub_self, he] using intervalIntegral.integral_comp_sub_right
            (a := h) (b := 3*h)
            (fun w => ‖mrtIntervalSum S a (x+h) w‖ ^ 2) h]
      exact intervalIntegral.integral_mono_interval le_rfl (by positivity) (by linarith)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (mrt_interval_sum_sq_intervalIntegrable S a measurable_const measurable_id 0 (3*h))
  have hshift : (∫ x in N..2*N, A (x+h)) = ∫ x in N+h..2*N+h, A x := by
    exact intervalIntegral.integral_comp_add_right A h
  have hshiftI : IntervalIntegrable (fun x => A (x+h)) volume N (2*N) := by
    simpa only [add_sub_cancel_right] using (hAi (N+h) (2*N+h)).comp_add_right h
  have hi := intervalIntegral.integral_mono_on (by linarith : N ≤ 2*N)
    (mrt_interval_sum_sq_intervalIntegrable S a measurable_id measurable_const N (2*N))
    (((hAi N (2*N)).add hshiftI).const_mul h⁻¹) (fun x _ => hp x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hAi N (2*N)) hshiftI, hshift] at hi
  have h₁ : (∫ x in N..2*N, A x) ≤ ∫ x in N..3*N, A x :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall hApos) (hAi N (3*N))
  have h₂ : (∫ x in N+h..2*N+h, A x) ≤ ∫ x in N..3*N, A x :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hApos) (hAi N (3*N))
  calc
    _ ≤ h⁻¹ * ((∫ x in N..2*N, A x) + ∫ x in N+h..2*N+h, A x) := hi
    _ ≤ h⁻¹ * (2 * ∫ x in N..3*N, A x) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
      linarith
    _ = _ := by dsimp [A]; ring

end TwoPointCorrelations

end OAI
end U32_9

section U32_10
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Finset Set
open scoped Classical

noncomputable def mrtWindowKernel (r t : ℝ) : ℝ :=
  min (16 * r^2) (25 / (1+t^2))

lemma mrt_log_dirichlet_norm (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖mrtLogDirichlet S a t‖ ≤
      ∑ n ∈ S, ‖a n‖ * Real.exp (-Real.log (n:ℝ)) := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, mul_one, neg_one_mul, le_refl]

lemma mrt_log_dirichlet_continuous (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (mrtLogDirichlet S a) := by
  unfold mrtLogDirichlet
  fun_prop

lemma mrt_window_kernel_integrable (S : Finset ℕ) (a : ℕ → ℂ) (r : ℝ) :
    Integrable (fun t => mrtWindowKernel r t * ‖mrtLogDirichlet S a t‖^2) := by
  let C := ∑ n ∈ S, ‖a n‖ * Real.exp (-Real.log (n:ℝ))
  have hm : Measurable (fun t => mrtWindowKernel r t * ‖mrtLogDirichlet S a t‖^2) := by
    unfold mrtWindowKernel mrtLogDirichlet
    fun_prop
  apply (integrable_inv_one_add_sq.const_mul (25*C^2)).mono' hm.aestronglyMeasurable
  filter_upwards with t
  have hn : 0 ≤ mrtWindowKernel r t := le_min (by positivity) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (sq_nonneg _))]
  have hC : ‖mrtLogDirichlet S a t‖^2 ≤ C^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (mrt_log_dirichlet_norm S a t) 2
  calc
    _ ≤ (25/(1+t^2))*C^2 := mul_le_mul (min_le_right _ _) hC (sq_nonneg _)
      (by positivity)
    _ = _ := by ring

lemma mrt_window_frequency_integrable (S : Finset ℕ) (a : ℕ → ℂ) (v : ℝ) :
    Integrable (fun t => ‖mrtWindowMultiplier v t * mrtLogDirichlet S a t‖^2) := by
  let C := ∑ n ∈ S, ‖a n‖ * Real.exp (-Real.log (n:ℝ))
  have hm : Measurable (fun t => ‖mrtWindowMultiplier v t * mrtLogDirichlet S a t‖^2) := by
    unfold mrtWindowMultiplier mrtLogDirichlet
    fun_prop
  apply (integrable_inv_one_add_sq.const_mul ((Real.exp v+1)^2*C^2)).mono'
    hm.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  have hC : ‖mrtLogDirichlet S a t‖^2 ≤ C^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (mrt_log_dirichlet_norm S a t) 2
  calc
    _ ≤ ((Real.exp v+1)^2/(1+t^2))*C^2 :=
      mul_le_mul (mrt_window_multiplier_sq v t) hC (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem mrt_log_window_uniform_kernel (S : Finset ℕ) (a : ℕ → ℂ)
    {u r : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) (hr : r ≤ 3) :
    (∫ y : ℝ, ‖mrtLogWindow S a (Real.log (1+u)) y‖^2) ≤
      (2*Real.pi)⁻¹ *
        ∫ t : ℝ, mrtWindowKernel r t * ‖mrtLogDirichlet S a t‖^2 := by
  rw [mrt_log_window_energy_angular S a (Real.log_nonneg (by linarith))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono (mrt_window_frequency_integrable S a _)
    (mrt_window_kernel_integrable S a r)
  intro t
  change ‖mrtWindowMultiplier (Real.log (1+u)) t * mrtLogDirichlet S a t‖^2 ≤ _
  rw [norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (mrt_relative_window_multiplier hu (hur.trans hr) t).trans
  exact min_le_min (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hu hur 2) (by norm_num)) le_rfl

lemma mrt_log_window_joint_measurable (S : Finset ℕ) (a : ℕ → ℂ) :
    Measurable (fun z : ℝ × ℝ => mrtLogWindow S a (Real.log (1+z.1)) z.2) := by
  apply Finset.measurable_sum
  intro n _
  apply measurable_const.mul
  unfold mrtLogWindowAtom
  simp only [indicator_apply]
  apply Measurable.ite _ (by fun_prop) measurable_const
  exact (measurableSet_le (by fun_prop) measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_const)

lemma mrt_log_window_energy_measurable (S : Finset ℕ) (a : ℕ → ℂ) :
    Measurable (fun u : ℝ => ∫ y : ℝ, ‖mrtLogWindow S a (Real.log (1+u)) y‖^2) := by
  exact ((mrt_log_window_joint_measurable S a).norm.pow_const 2).stronglyMeasurable
    |>.integral_prod_right' |>.measurable

lemma mrt_log_window_energy_intervalIntegrable (S : Finset ℕ) (a : ℕ → ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 3) :
    IntervalIntegrable
      (fun u => ∫ y : ℝ, ‖mrtLogWindow S a (Real.log (1+u)) y‖^2) volume 0 r := by
  let C := (2*Real.pi)⁻¹ *
    ∫ t : ℝ, mrtWindowKernel r t * ‖mrtLogDirichlet S a t‖^2
  rw [intervalIntegrable_iff, uIoc_of_le hr0]
  apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    (mrt_log_window_energy_measurable S a).aestronglyMeasurable (M := C)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact mrt_log_window_uniform_kernel S a hu.1.le hu.2 hr3

theorem mrt_log_window_kernel_average (S : Finset ℕ) (a : ℕ → ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 3) :
    (∫ u in 0..r, ∫ y : ℝ, ‖mrtLogWindow S a (Real.log (1+u)) y‖^2) ≤
      r * (2*Real.pi)⁻¹ *
        ∫ t : ℝ, mrtWindowKernel r t * ‖mrtLogDirichlet S a t‖^2 := by
  have hb := intervalIntegral.integral_mono_on hr0
    (mrt_log_window_energy_intervalIntegrable S a hr0 hr3) intervalIntegrable_const
    (fun u hu => mrt_log_window_uniform_kernel S a hu.1 hu.2 hr3)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc] using hb

end TwoPointCorrelations

end OAI
end U32_10

section U32_11
namespace OAI

namespace J970

section

open Set
namespace ErdosMarkedStrips
open ErdosImplicitCurvature ErdosLocalFiberGraphs ErdosRegularStrip ErdosConvexGraph
open scoped Classical

noncomputable def polynomialSquarePoints (Q : Bivariate) (S : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) ⌊S⌋).product (Finset.Icc (0 : ℤ) ⌊S⌋)).filter
    (fun p => peval Q p.1 p.2 = 0)

theorem mem_polynomialSquarePoints (Q : Bivariate) (S : ℝ) (p : ℤ × ℤ) :
    p ∈ polynomialSquarePoints Q S ↔ InSquare S p ∧ peval Q p.1 p.2 = 0 := by
  simp only [polynomialSquarePoints,InSquare,Finset.mem_filter,Finset.product_eq_sprod,
    Finset.mem_product,Finset.mem_Icc,Int.le_floor,Int.cast_nonneg_iff]

noncomputable def markedFiberPoints (Q : Bivariate) (t S : ℝ) : Finset (ℤ × ℤ) :=
  (polynomialSquarePoints Q S).filter (fun p => (p.1 : ℝ) = t)

theorem mem_markedFiberPoints (Q : Bivariate) (t S : ℝ) (p : ℤ × ℤ) :
    p ∈ markedFiberPoints Q t S ↔ p ∈ polynomialSquarePoints Q S ∧ (p.1 : ℝ) = t := by
  simp only [markedFiberPoints,Finset.mem_filter]

theorem markedFiber_card_le (Q : Bivariate) (t S : ℝ)
    (hp : verticalPolynomial Q t ≠ 0) : (markedFiberPoints Q t S).card ≤ Q.totalDegree := by
  classical
  obtain ⟨z,hz⟩ : ∃ z : ℝ, peval Q t z ≠ 0 := by
    by_contra! h
    apply hp
    apply Polynomial.funext
    intro z
    rw [verticalPolynomial_eval,h z,Polynomial.eval_zero]
  have hfin := boundedFiber_finite Q t 0 S z hz
  have hmap : ∀ p ∈ (markedFiberPoints Q t S : Set (ℤ × ℤ)),
      (p.2 : ℝ) ∈ boundedFiber Q t 0 S := by
    intro p hp
    have hm := (mem_markedFiberPoints Q t S p).mp hp
    have hs := (mem_polynomialSquarePoints Q S p).mp hm.1
    refine ⟨hs.1.2,?_⟩
    simpa only [hm.2] using hs.2
  have hinj : InjOn (fun p : ℤ × ℤ => (p.2 : ℝ)) (markedFiberPoints Q t S : Set (ℤ × ℤ)) := by
    intro p hp q hq hpq
    have hp1 := ((mem_markedFiberPoints Q t S p).mp hp).2
    have hq1 := ((mem_markedFiberPoints Q t S q).mp hq).2
    apply Prod.ext
    · exact_mod_cast hp1.trans hq1.symm
    · change (p.2 : ℝ) = (q.2 : ℝ) at hpq
      exact_mod_cast hpq
  have hc := ncard_le_ncard_of_injOn (fun p : ℤ × ℤ => (p.2 : ℝ)) hmap hinj hfin
  simp only [ncard_coe_finset] at hc
  exact hc.trans (boundedFiber_card_le_degree Q t 0 S z hz)

theorem square_points_partition (Q : Bivariate) (S : ℝ) (E : Finset ℝ)
    (h0 : 0 ∈ E) (hS : S ∈ E) :
    polynomialSquarePoints Q S =
      E.biUnion (fun t => markedFiberPoints Q t S) ∪
        Finset.univ.biUnion (fun i : Fin (E.card-1) =>
          polynomialStripPoints Q (gapLeft E i) (gapRight E i) S) := by
  classical
  ext p
  constructor
  · intro hp
    have hs := (mem_polynomialSquarePoints Q S p).mp hp
    by_cases hm : (p.1 : ℝ) ∈ E
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨p.1,hm,(mem_markedFiberPoints Q p.1 S p).mpr ⟨hp,rfl⟩⟩
    · obtain ⟨i,hi⟩ := exists_gap_of_not_mem E h0 hS hs.1.1 hm
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,
        (mem_polynomialStripPoints Q _ _ S p).mpr ⟨hs.1,hi,hs.2⟩⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hp
      exact ((mem_markedFiberPoints Q t S p).mp ht).1
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
      have hs := (mem_polynomialStripPoints Q _ _ S p).mp hi
      exact (mem_polynomialSquarePoints Q S p).mpr ⟨hs.1,hs.2.2⟩

end ErdosMarkedStrips

end

section

open Set
namespace ErdosMarkedStrips
open ErdosImplicitCurvature ErdosLocalFiberGraphs ErdosRegularStrip ErdosConvexGraph

def RegularOff (Q : Bivariate) (S : ℝ) (E : Finset ℝ) : Prop :=
  ∀ t ∉ E, (peval Q t 0 ≠ 0 ∧ peval Q t S ≠ 0) ∧
    ∀ y ∈ Icc 0 S, peval Q t y = 0 →
      peval (partialX Q) t y ≠ 0 ∧ peval (partialY Q) t y ≠ 0 ∧
        peval (inflectionPolynomial Q) t y ≠ 0

theorem marked_square_lattice_bound (Q : Bivariate) (S : ℝ) (E : Finset ℝ)
    (hS : 0 ≤ S) (h0 : 0 ∈ E) (hSE : S ∈ E)
    (hfiber : ∀ t ∈ E, verticalPolynomial Q t ≠ 0) (hregular : RegularOff Q S E) :
    ((polynomialSquarePoints Q S).card : ℝ) ≤
      13*(E.card : ℝ)*(Q.totalDegree : ℝ)*(1+S^((2 : ℝ)/3)) := by
  classical
  let B := 1+S^((2 : ℝ)/3)
  have hB : 1 ≤ B := by
    dsimp [B]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hS _)
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hstrip (i : Fin (E.card-1)) :
      ((polynomialStripPoints Q (gapLeft E i) (gapRight E i) S).card : ℝ) ≤
        12*(Q.totalDegree : ℝ)*B := by
    apply regular_strip_lattice_bound Q _ _ S hS
    · exact fun t ht => (hregular t (no_mark_in_gap E i ht)).1
    · exact fun t ht => (hregular t (no_mark_in_gap E i ht)).2
  have hcount : (polynomialSquarePoints Q S).card ≤
      (∑ t ∈ E, (markedFiberPoints Q t S).card) +
      ∑ i : Fin (E.card-1), (polynomialStripPoints Q (gapLeft E i) (gapRight E i) S).card := by
    rw [square_points_partition Q S E h0 hSE]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
  have hm : (∑ t ∈ E, ((markedFiberPoints Q t S).card : ℝ)) ≤
      (E.card : ℝ)*(Q.totalDegree : ℝ) := by
    calc
      _ ≤ ∑ _t ∈ E, (Q.totalDegree : ℝ) := Finset.sum_le_sum (fun t ht => by
        exact_mod_cast markedFiber_card_le Q t S (hfiber t ht))
      _ = _ := by simp
  have hg : (∑ i : Fin (E.card-1),
      ((polynomialStripPoints Q (gapLeft E i) (gapRight E i) S).card : ℝ)) ≤
      (E.card : ℝ)*(12*(Q.totalDegree : ℝ)*B) := by
    calc
      _ ≤ ∑ _i : Fin (E.card-1), 12*(Q.totalDegree : ℝ)*B :=
        Finset.sum_le_sum (fun i _ => hstrip i)
      _ = ((E.card-1 : ℕ) : ℝ)*(12*(Q.totalDegree : ℝ)*B) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le E.card 1) (by positivity)
  have hc : ((polynomialSquarePoints Q S).card : ℝ) ≤
      (∑ t ∈ E, ((markedFiberPoints Q t S).card : ℝ)) +
      ∑ i : Fin (E.card-1), ((polynomialStripPoints Q (gapLeft E i) (gapRight E i) S).card : ℝ) := by
    exact_mod_cast hcount
  calc
    ((polynomialSquarePoints Q S).card : ℝ) ≤
        (E.card : ℝ)*(Q.totalDegree : ℝ) + (E.card : ℝ)*(12*(Q.totalDegree : ℝ)*B) :=
      hc.trans (add_le_add hm hg)
    _ ≤ (E.card : ℝ)*(Q.totalDegree : ℝ)*B + (E.card : ℝ)*(12*(Q.totalDegree : ℝ)*B) := by
      have hscale : (E.card : ℝ)*(Q.totalDegree : ℝ) ≤
          (E.card : ℝ)*(Q.totalDegree : ℝ)*B := by
        calc
          _ = (E.card : ℝ)*(Q.totalDegree : ℝ)*1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
      exact add_le_add hscale le_rfl
    _ = 13*(E.card : ℝ)*(Q.totalDegree : ℝ)*(1+S^((2 : ℝ)/3)) := by dsimp [B]; ring

theorem marked_square_cubic_bound (Q : Bivariate) (S : ℝ) (E : Finset ℝ) (C : ℕ)
    (hS : 0 ≤ S) (h0 : 0 ∈ E) (hSE : S ∈ E)
    (hfiber : ∀ t ∈ E, verticalPolynomial Q t ≠ 0) (hregular : RegularOff Q S E)
    (hcard : E.card ≤ C*Q.totalDegree^2) :
    ((polynomialSquarePoints Q S).card : ℝ) ≤
      13*(C : ℝ)*(Q.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3)) := by
  calc
    ((polynomialSquarePoints Q S).card : ℝ) ≤
        13*(E.card : ℝ)*(Q.totalDegree : ℝ)*(1+S^((2 : ℝ)/3)) :=
      marked_square_lattice_bound Q S E hS h0 hSE hfiber hregular
    _ ≤ 13*((C : ℝ)*(Q.totalDegree : ℝ)^2)*(Q.totalDegree : ℝ)*(1+S^((2 : ℝ)/3)) := by
      gcongr
      exact_mod_cast hcard
    _ = _ := by ring

end ErdosMarkedStrips

end

end J970

end OAI
end U32_11

section U32_12
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma sieve_prime_sqrt_product (P : Finset ℕ) :
    (∏ p ∈ P, 1 / Real.sqrt (p : ℝ)) = 1 / Real.sqrt ((∏ p ∈ P, p : ℕ) : ℝ) := by
  simp only [one_div]
  rw [Nat.cast_prod, Real.sqrt_prod P (fun p _ => Nat.cast_nonneg p)]
  exact prod_inv_distrib _

lemma sieve_prime_divisor_subsum {N : ℕ} (hN : N ≠ 0) :
    (∏ p ∈ N.primeFactors, (1 + 1 / Real.sqrt (p : ℝ))) ≤
      ∑ d ∈ N.divisors, 1 / Real.sqrt (d : ℝ) := by
  let P := N.primeFactors
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hi := sieve_prime_subset_injective P hP
  have himg : P.powerset.image (fun T => ∏ p ∈ T, p) ⊆ N.divisors := by
    intro d hd
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hd
    apply Nat.mem_divisors.mpr
    exact ⟨(Finset.prod_dvd_prod_of_subset T P (fun p => p) (mem_powerset.mp hT)).trans
      (Nat.prod_primeFactors_dvd N), hN⟩
  calc
    _ = ∑ T ∈ P.powerset, ∏ p ∈ T, 1 / Real.sqrt (p : ℝ) := prod_one_add P
    _ = ∑ T ∈ P.powerset, 1 / Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro T _
      exact sieve_prime_sqrt_product T
    _ = ∑ d ∈ P.powerset.image (fun T => ∏ p ∈ T, p), 1 / Real.sqrt (d : ℝ) :=
      (sum_image (f := fun d : ℕ => 1 / Real.sqrt (d : ℝ)) hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)

lemma sieve_singular_square_divisor {N : ℕ} (hN : N ≠ 0) :
    sieveSingularFactor N ^ 2 ≤
      (4 : ℝ) ^ 36 * (∑ d ∈ N.divisors, 1 / Real.sqrt (d : ℝ)) :=
  (sieve_singular_square_product N).trans
    (mul_le_mul_of_nonneg_left (sieve_prime_divisor_subsum hN) (by positivity))

noncomputable def sieveSingularMeanConstant : ℝ :=
  (4 : ℝ) ^ 36 * (∑' d : ℕ, (d : ℝ) ^ (-(3 / 2 : ℝ)))

lemma sieve_singular_mean_constant_nonneg : 0 ≤ sieveSingularMeanConstant := by
  unfold sieveSingularMeanConstant
  positivity

theorem sieve_singular_square_average (N : ℕ) :
    (∑ n ∈ Icc 1 N, sieveSingularFactor n ^ 2) ≤ sieveSingularMeanConstant * N := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (4 : ℝ) ^ 36 * (∑ d ∈ n.divisors, 1 / Real.sqrt (d : ℝ)) := by
      apply sum_le_sum
      intro n hn
      exact sieve_singular_square_divisor (by have := (mem_Icc.mp hn).1; omega)
    _ = (4 : ℝ) ^ 36 * (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, 1 / Real.sqrt (d : ℝ)) :=
      (mul_sum _ _ _).symm
    _ ≤ (4 : ℝ) ^ 36 * ((N : ℝ) * (∑' d : ℕ, (d : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (sieve_inverse_sqrt_divisor_average N) (by positivity)
    _ = _ := by unfold sieveSingularMeanConstant; ring

end TwoPointCorrelations

end OAI
end U32_12

section U32_13
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem weighted_theta_error (c : ℕ → ℝ) (α K F D a b : ℝ)
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hsize : ∀ x ∈ Set.Icc a b, |f x| ≤ F / x)
    (hdsize : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ D / x ^ 2)
    (hE : ∀ x ∈ Set.Icc a b,
      |partialCoefficientSum c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ x in a..b, f x)| ≤
      (2 * F + D) * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hb1 : 1 < b := ha1.trans_le hab
  have hla : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlap : 0 < Real.log a := Real.log_pos ha1
  have hxp (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha0.trans_le hx.1
  have hlx (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x :=
    hla.trans (Real.log_le_log ha0 hx.1)
  have hln (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log x ≠ 0 :=
    (zero_lt_one.trans_le (hlx x hx)).ne'
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |f x * (partialCoefficientSum c x - α * x)| ≤ F * K / Real.log a := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (F / x) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = F * K / Real.log x ^ 2 := by field_simp
      _ ≤ F * K / Real.log a := by
        apply div_le_div_of_nonneg_left (mul_nonneg hF hK) hlap
        have hm := Real.log_le_log ha0 hx.1
        nlinarith [sq_nonneg (Real.log x - 1), hlx x hx]
  have hderror (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |deriv f x * (partialCoefficientSum c x - α * x)| ≤
        (D * K) * (x⁻¹ / Real.log x ^ 2) := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (D / x ^ 2) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hdsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxp x hx).ne').continuousWithinAt
  have hg : IntervalIntegrable (fun x : ℝ => (D * K) * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ (fun x hx => (hxp x hx).ne')).div
      (hclog.pow 2) (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (D * K)
  have hi : |∫ x in a..b, deriv f x * (partialCoefficientSum c x - α * x)| ≤
      D * K / Real.log a := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hderror x ⟨hx.1.le, hx.2⟩)) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hh
    apply hh.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (mul_nonneg hD hK) hbnonneg]
  rw [centered_partial_summation c α a b ha0.le hab f hf hdf]
  calc
    _ ≤ |f b * (partialCoefficientSum c b - α * b)| +
        |f a * (partialCoefficientSum c a - α * a)| +
        |∫ t in a..b, deriv f t * (partialCoefficientSum c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ F * K / Real.log a + F * K / Real.log a + D * K / Real.log a := add_le_add (add_le_add (hbound b ⟨hab, le_rfl⟩) (hbound a ⟨le_rfl, hab⟩)) hi
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U32_13

section U32_14
namespace OAI

namespace TwoPointCorrelations

open Finset Filter Asymptotics MeasureTheory
open scoped BigOperators Classical Topology

local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩

lemma modFive_character_shift (χ : DirichletCharacter ℂ 5) (k n : ℕ) :
    χ ((5 * k + n : ℕ) : ZMod 5) = χ (n : ZMod 5) := by
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

lemma modFive_character_period_sum (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    (∑ n ∈ range 5, χ (n : ZMod 5)) = 0 := by
  have hs := χ.sum_eq_zero_of_ne_one hχ
  rw [sum_zmod_five] at hs
  simpa only [sum_range_succ, sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using hs

lemma modFive_character_full_periods (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (k : ℕ) : (∑ n ∈ range (5 * k), χ (n : ZMod 5)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih, zero_add]
      simp_rw [modFive_character_shift]
      exact modFive_character_period_sum χ hχ

lemma modFive_character_prefix_remainder (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (N : ℕ) :
    (∑ n ∈ range N, χ (n : ZMod 5)) =
      ∑ n ∈ range (N % 5), χ (n : ZMod 5) := by
  have hN : N = 5 * (N / 5) + N % 5 := by omega
  conv_lhs => rw [hN, sum_range_add, modFive_character_full_periods χ hχ, zero_add]
  exact sum_congr rfl fun n _ => modFive_character_shift χ (N / 5) n

theorem modFive_character_prefix_norm (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ (n : ZMod 5)‖ ≤ 4 := by
  rw [modFive_character_prefix_remainder χ hχ]
  calc
    _ ≤ ∑ n ∈ range (N % 5), ‖χ (n : ZMod 5)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range (N % 5), (1 : ℝ) := sum_le_sum fun n _ => χ.norm_le_one _
    _ = (N % 5 : ℕ) := by simp
    _ ≤ 4 := by exact_mod_cast (show N % 5 ≤ 4 by omega)

lemma modFive_character_Icc_eq (χ : DirichletCharacter ℂ 5) (N : ℕ) :
    (∑ n ∈ Icc 1 N, χ (n : ZMod 5)) = ∑ n ∈ range (N + 1), χ (n : ZMod 5) := by
  rw [Nat.range_succ_eq_Icc_zero]
  have hset : Icc 1 N = Ioc 0 N := by ext n; simp; omega
  rw [hset, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), Nat.cast_zero,
    MulChar.map_zero χ, zero_add]

theorem modFive_character_Icc_norm (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n : ZMod 5)‖ ≤ 4 := by
  rw [modFive_character_Icc_eq]
  exact modFive_character_prefix_norm χ hχ (N + 1)

lemma modFive_character_sum_bigO (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    (fun N : ℕ => ∑ n ∈ Icc 1 N, χ (n : ZMod 5)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (0 : ℝ)) := by
  refine isBigO_iff.mpr ⟨4, Eventually.of_forall fun N => ?_⟩
  simpa only [Real.rpow_zero, norm_one, mul_one] using modFive_character_Icc_norm χ hχ N

theorem modFive_LFunction_Abel (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Set.Ioi (1 : ℝ),
        (∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod 5)) * (t : ℂ) ^ (-(s + 1)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact LSeries_eq_mul_integral (fun n => χ (n : ZMod 5)) (by norm_num : (0 : ℝ) ≤ 0)
    (by linarith : (0 : ℝ) < s.re) (χ.LSeriesSummable_of_one_lt_re hs)
    (modFive_character_sum_bigO χ hχ)

end TwoPointCorrelations

end OAI
end U32_14

section U32_15
namespace OAI

namespace TwoPointCorrelations

open Complex

noncomputable def modFivePerronKernel (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s / (s * (s + 1))

lemma modFive_perron_denominator_vertical {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    (1 + t ^ 2) / 4 ≤
      ‖((σ : ℂ) + (t : ℂ) * Complex.I) *
        ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hnorm : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, z, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hnorm (norm_nonneg z)
  rw [← sq, Complex.sq_norm] at hm
  have hz : Complex.normSq z = σ ^ 2 + t ^ 2 := by
    simp [Complex.normSq_apply, z]
    ring
  rw [hz] at hm
  rw [norm_mul]
  change (1 + t ^ 2) / 4 ≤ ‖z‖ * ‖z + 1‖
  nlinarith [sq_nonneg t, sq_nonneg (σ - 1 / 2)]

lemma modFive_perron_denominator_horizontal (σ t : ℝ) :
    t ^ 2 ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) *
      ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have h1 : |t| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have h2 : |t| ≤ ‖z + 1‖ := by simpa [z] using Complex.abs_im_le_norm (z + 1)
  have hm := mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg z)
  simpa only [← sq, sq_abs, norm_mul] using hm

lemma modFive_perron_kernel_vertical {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * x ^ σ / (1 + t ^ 2) := by
  have hp : 0 < (1 + t ^ 2) / 4 := by positivity
  have hd := modFive_perron_denominator_vertical hσ t
  rw [modFivePerronKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) hp hd).trans_eq (by
    field_simp)

lemma modFive_perron_kernel_horizontal {x : ℝ} (hx : 0 < x) (σ : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    ‖modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ x ^ σ / t ^ 2 := by
  rw [modFivePerronKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (sq_pos_of_ne_zero ht)
    (modFive_perron_denominator_horizontal σ t)

set_option maxHeartbeats 1600000 in
lemma modFivePerronKernel_integrable {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    MeasureTheory.Integrable (fun t : ℝ =>
      modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have h0 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t ht
    have he := congrArg Complex.re ht
    norm_num at he
    linarith
  have h1 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I + 1 ≠ 0 := by
    intro t ht
    have he := congrArg Complex.re ht
    norm_num at he
    linarith
  have hcont : Continuous (fun t : ℝ =>
      modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    unfold modFivePerronKernel
    have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (hline.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).div
      (hline.mul (hline.add continuous_const)) (fun t => mul_ne_zero (h0 t) (h1 t))
  have hmaj : MeasureTheory.Integrable (fun t : ℝ => 4 * x ^ σ / (1 + t ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      (integrable_inv_one_add_sq.const_mul (4 * x ^ σ))
  apply hmaj.mono' hcont.aestronglyMeasurable
  exact Filter.Eventually.of_forall (modFive_perron_kernel_vertical hx hσ)

end TwoPointCorrelations

end OAI
end U32_15

section U32_16
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_nat_power_frequency_eq {s k N : ℕ} (x y : Fin s → Fin N) :
    halaszNatPowerFrequency k y = halaszNatPowerFrequency k x ↔
      y ∈ halaszVinogradovFiber x k := by
  rw [mem_halaszVinogradovFiber]
  constructor
  · intro h j hj
    have hj1 := (mem_Icc.mp hj).1
    have hjk := (mem_Icc.mp hj).2
    have he := congrFun h (⟨j-1,by omega⟩ : Fin k)
    simpa only [halaszNatPowerFrequency,Nat.sub_add_cancel hj1] using he.symm
  · intro h
    funext j
    exact (h (j.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)).symm

lemma halasz_nat_power_energy (s k N : ℕ) :
    halaszFiberEnergy (univ : Finset (Fin s → Fin N)) (halaszNatPowerFrequency k) =
      halaszVinogradovCount s k N := by
  rw [halasz_fiber_energy_rows,halaszVinogradovCount]
  apply sum_congr rfl
  intro x _
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and,halasz_nat_power_frequency_eq]

lemma halasz_long_residues_injective {s k N Q p r : ℕ} (hN : N<p^(r+1))
    (x y : (Fin k → Fin N) × (Fin s → Fin Q))
    (h : halaszLongResidues p r x = halaszLongResidues p r y) : x.1=y.1 := by
  funext i
  apply Fin.ext
  have he := congrArg ZMod.val (congrFun h i)
  have hx : (x.1 i).val+1<p^(r+1) := lt_of_le_of_lt (by omega) hN
  have hy : (y.1 i).val+1<p^(r+1) := lt_of_le_of_lt (by omega) hN
  simp only [halaszLongResidues,ZMod.val_natCast_of_lt hx,
    ZMod.val_natCast_of_lt hy] at he
  omega

theorem halasz_long_short_refined_energy {s k N Q p r : ℕ}
    (hp : 0<p) (q : ℕ) (hq : 0<q) (hN : N<p^(r+1))
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q))) :
    halaszFiberEnergy F
      (fun x => (halaszLongShortFrequency p q x,halaszLongResidues p r x)) ≤
        N^k * halaszVinogradovCount s k Q := by
  have he : halaszFiberEnergy F
      (fun x => (halaszLongShortFrequency p q x,halaszLongResidues p r x)) =
      halaszFiberEnergy F (fun x => (x.1,halaszNatPowerFrequency k x.2)) := by
    apply halasz_fiber_energy_congr
    intro x _ y _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hf,hz⟩
      have hxy := halasz_long_residues_injective hN y x hz
      refine ⟨hxy,?_⟩
      funext j
      have hj := congrFun hf j
      simp only [halaszLongShortFrequency,hxy] at hj
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.mul_pos hp hq) _)
        (Nat.add_left_cancel hj)
    · rintro ⟨hz,hf⟩
      constructor
      · funext j
        simp only [halaszLongShortFrequency,hz,hf]
      · funext i
        simp only [halaszLongResidues,hz]
  rw [he]
  calc
    _ ≤ halaszFiberEnergy
        ((univ : Finset (Fin k → Fin N)) ×ˢ (univ : Finset (Fin s → Fin Q)))
        (fun x => (x.1,halaszNatPowerFrequency k x.2)) :=
      halasz_fiber_energy_mono (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) _
    _ = _ := by
      rw [halasz_fiber_energy_product,halasz_nat_power_energy]
      simp

theorem halasz_nonsingular_long_short_energy {s k N Q p r : ℕ} [Fact p.Prime]
    (hkp : k<p) (hrk : r+1≤k) (q : ℕ) (hq : 0<q) (hN : N<p^(r+1))
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q)))
    (hF : ∀ x∈F, Function.Injective
      (fun i => (((x.1 i).val+1:ℕ) : ZMod p))) :
    halaszFiberEnergy F (halaszLongShortFrequency p q) ≤
      (k^k*p^((r+1)*r/2)) * (N^k*halaszVinogradovCount s k Q) := by
  exact (halasz_long_short_congruence_energy hkp hrk q F hF).trans
    (Nat.mul_le_mul_left _ (halasz_long_short_refined_energy
      (Fact.out : p.Prime).pos q hq hN F))

end TwoPointCorrelations

end OAI
end U32_16

section U32_17
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_prime_tuple_factored {r : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (v : Fin r → ℕ)
    (hv : v ∈ Fintype.piFinset (fun _ : Fin r => P)) :
    (∏ i, v i) ∈ Nat.factoredNumbers P := by
  apply Nat.mem_factoredNumbers'.mpr
  intro p hp hdiv
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff v).mp hdiv
  have hvi := Fintype.mem_piFinset.mp hv i
  have he := (Nat.prime_dvd_prime_iff_eq hp (hP _ hvi)).mp hi
  exact he.symm ▸ hvi

noncomputable def mrtMixedPrimeFiber (P M : Finset ℕ) (r n : ℕ) :
    Finset ((Fin r → ℕ) × ℕ) :=
  ((Fintype.piFinset (fun _ : Fin r => P)) ×ˢ M).filter
    (fun v => (∏ i, v.1 i) * v.2 = n)

theorem mrt_mixed_prime_fiber_card (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ) {n U : ℕ} (hn : 0 < n) (hnU : n ≤ U) :
    (mrtMixedPrimeFiber P M r n).card ≤ r.factorial *
      (((mrtFactoredUpTo P U).filter (fun d => d ∣ n)).card) := by
  let V := Fintype.piFinset (fun _ : Fin r => P)
  let S := mrtMixedPrimeFiber P M r n
  let D := (mrtFactoredUpTo P U).filter (fun d => d ∣ n)
  have htuple (v : Fin r → ℕ) (hv : v ∈ V) : 0 < ∏ i, v i :=
    prod_pos (fun i _ => (hP _ (Fintype.mem_piFinset.mp hv i)).pos)
  have hmap : ∀ v ∈ S, (∏ i, v.1 i) ∈ D := by
    intro v hv
    obtain ⟨hvm, hprod⟩ := mem_filter.mp hv
    obtain ⟨hvP, _⟩ := mem_product.mp hvm
    have hd : (∏ i, v.1 i) ∣ n := hprod ▸ dvd_mul_right _ _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨htuple _ hvP, (Nat.le_of_dvd hn hd).trans hnU⟩,
      mrt_prime_tuple_factored P hP v.1 hvP⟩, hd⟩
  have hfiber (d : ℕ) : (S.filter (fun v => (∏ i, v.1 i) = d)).card ≤ r.factorial := by
    apply le_trans (card_le_card_of_injOn Prod.fst ?_ ?_)
      (mrt_prime_product_fiber_card V (fun v hv i =>
        hP _ (Fintype.mem_piFinset.mp hv i)) d)
    · intro v hv
      obtain ⟨hvS, hvd⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hvS).1).1, hvd⟩
    · intro v hv w hw he
      obtain ⟨hvS, _⟩ := mem_filter.mp hv
      obtain ⟨hwS, _⟩ := mem_filter.mp hw
      have hvp := (mem_filter.mp hvS).2
      have hwp := (mem_filter.mp hwS).2
      apply Prod.ext he
      apply Nat.eq_of_mul_eq_mul_left
        (htuple v.1 (mem_product.mp (mem_filter.mp hvS).1).1)
      calc
        _ = n := hvp
        _ = _ := by rw [he]; exact hwp.symm
  have hcount : (∑ d ∈ D, (S.filter (fun v => (∏ i, v.1 i) = d)).card) = S.card := by
    simpa using (sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ)))
  rw [← hcount]
  calc
    _ ≤ ∑ _d ∈ D, r.factorial := sum_le_sum (fun d _ => hfiber d)
    _ = _ := by simp [D, Nat.mul_comm]

noncomputable def mrtMixedPrimeCoefficient (P M : Finset ℕ)
    (a b : ℕ → ℂ) (r n : ℕ) : ℂ :=
  ∑ v ∈ mrtMixedPrimeFiber P M r n, (∏ i, a (v.1 i)) * b v.2

theorem mrt_mixed_prime_coefficient_bound (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a b : ℕ → ℂ)
    (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ m ∈ M, ‖b m‖ ≤ 1)
    (r : ℕ) {n U : ℕ} (hn : 0 < n) (hnU : n ≤ U) :
    ‖mrtMixedPrimeCoefficient P M a b r n‖ ≤ (r.factorial : ℝ) *
      (((mrtFactoredUpTo P U).filter (fun d => d ∣ n)).card : ℝ) := by
  have ht (v : (Fin r → ℕ) × ℕ) (hv : v ∈ mrtMixedPrimeFiber P M r n) :
      ‖(∏ i, a (v.1 i)) * b v.2‖ ≤ 1 := by
    obtain ⟨hvm, _⟩ := mem_filter.mp hv
    obtain ⟨hvP, hvM⟩ := mem_product.mp hvm
    rw [norm_mul, norm_prod]
    have hp : (∏ i, ‖a (v.1 i)‖) ≤ 1 :=
      prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => ha _ (Fintype.mem_piFinset.mp hvP i))
    exact (mul_le_mul hp (hb _ hvM) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  calc
    _ ≤ ∑ _v ∈ mrtMixedPrimeFiber P M r n, (1 : ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum ht)
    _ = ((mrtMixedPrimeFiber P M r n).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast mrt_mixed_prime_fiber_card P M hP r hn hnU

end TwoPointCorrelations

end OAI
end U32_17

section U32_18
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_short_bin_reciprocal_mass (P : Finset ℕ) {Y : ℕ} (hY : 0 < Y)
    (hP : P ⊆ Icc Y (2 * Y)) :
    (∑ p ∈ P, (1 : ℝ) / p) ≤ 2 := by
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hc : P.card ≤ 2 * Y := by
    have hh := card_le_card hP
    rw [Nat.card_Icc] at hh
    omega
  calc
    _ ≤ ∑ _p ∈ P, (1 : ℝ) / Y := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hYR (by exact_mod_cast (mem_Icc.mp (hP hp)).1)
    _ = (P.card : ℝ) / Y := by simp [div_eq_mul_inv]
    _ ≤ 2 := (div_le_iff₀ hYR).mpr (by exact_mod_cast hc)

lemma mrt_short_bin_reciprocal_square_mass (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) {Y : ℕ} (hY : 0 < Y)
    (hP : P ⊆ Icc Y (2 * Y)) :
    (∑ p ∈ P, ((1 : ℝ) / p) ^ 2) ≤ 1 := by
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hmem
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hmem).two_le
      have hi : (1 : ℝ) / p ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hp2
      nlinarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
    _ ≤ (1 / 2 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (mrt_short_bin_reciprocal_mass P hY hP) (by norm_num)
    _ = 1 := by norm_num

theorem mrt_short_bin_euler_cube (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) {Y : ℕ} (hY : 0 < Y)
    (hP : P ⊆ Icc Y (2 * Y)) :
    (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 ≤ Real.exp 9 := by
  have hprod : (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ≤
      Real.exp (∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2)) := by
    rw [Real.exp_sum]
    apply prod_le_prod₀
    · intro p hmem
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hmem).two_le
      have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    · exact fun p hmem => mrt_prime_reciprocal_euler_bound (hp p hmem)
  have hn : 0 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := by
    apply prod_nonneg
    intro p hmem
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hmem).two_le
    have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (Real.exp (∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2))) ^ 3 :=
      pow_le_pow_left₀ hn hprod 3
    _ = Real.exp (3 * ∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2)) := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [sum_add_distrib]
      linarith [mrt_short_bin_reciprocal_mass P hY hP,
        mrt_short_bin_reciprocal_square_mass P hp hY hP]

end TwoPointCorrelations

end OAI
end U32_18

section U32_19
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_real_prefix_zero_extension (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), if i = 0 then 0 else a i) = ∑ i ∈ Icc 1 n, a i := by
  rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ite_true, zero_add]
  have he : Ioc 0 n = Icc 1 n := by ext i; simp only [mem_Ioc, mem_Icc]; omega
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_right (by have := (mem_Icc.mp hi).1; omega)]

lemma mrt_square_reciprocal_partial_sum (a : ℕ → ℝ) {m n : ℕ} (hmn : m < n) :
    (∑ i ∈ Ioc m n, a i / (i : ℝ) ^ 2) =
      (∑ i ∈ Icc 1 n, a i) / (n : ℝ) ^ 2 -
      (∑ i ∈ Icc 1 m, a i) / (m + 1 : ℕ) ^ 2 +
      ∑ i ∈ Ioc m (n - 1), (∑ j ∈ Icc 1 i, a j) *
        (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) := by
  have he := sum_Ioc_by_parts (fun i : ℕ => (1 : ℝ) / (i : ℝ) ^ 2)
    (fun i : ℕ => if i = 0 then 0 else a i) hmn
  simp only [smul_eq_mul, mrt_real_prefix_zero_extension] at he
  have hl : (∑ i ∈ Ioc m n, 1 / (i : ℝ) ^ 2 * (if i = 0 then 0 else a i)) =
      ∑ i ∈ Ioc m n, a i / (i : ℝ) ^ 2 := by
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_right (by have := (mem_Ioc.mp hi).1; omega)]
    ring
  rw [hl] at he
  rw [he]
  have hs : (∑ i ∈ Ioc m (n - 1),
      (1 / (i + 1 : ℕ) ^ 2 - 1 / (i : ℝ) ^ 2) * (∑ j ∈ Icc 1 i, a j)) =
      -(∑ i ∈ Ioc m (n - 1), (∑ j ∈ Icc 1 i, a j) *
        (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring

theorem mrt_weighted_square_tail (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    {L U : ℕ} (hL : 0 < L) (hLU : L ≤ U) {C : ℝ} (hC : 0 ≤ C)
    (hprefix : ∀ n ≤ U, (∑ i ∈ Icc 1 n, a i) ≤ C * n) :
    (∑ i ∈ Ioc L U, a i / (i : ℝ) ^ 2) ≤ 2 * C / L := by
  by_cases heq : L = U
  · subst U
    simp only [Ioc_eq_empty_of_le le_rfl, sum_empty]
    positivity
  have hlt : L < U := lt_of_le_of_ne hLU heq
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hUR : (0 : ℝ) < U := by exact_mod_cast hL.trans_le hLU
  have hgap (i : ℕ) (hi : i ∈ Ioc L (U - 1)) :
      (∑ j ∈ Icc 1 i, a j) * (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) ≤
        2 * C * (1 / (i : ℝ) - 1 / (i + 1 : ℕ)) := by
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hL.trans (mem_Ioc.mp hi).1
    have hiU : i ≤ U := (mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)
    have hnon : 0 ≤ 1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2 := by
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith
    calc
      _ ≤ (C * i) * (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) :=
        mul_le_mul_of_nonneg_right (hprefix i hiU) hnon
      _ ≤ _ := by
        have hg : (i : ℝ) * (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) ≤
            2 * (1 / (i : ℝ) - 1 / (i + 1 : ℕ)) := by
          push_cast
          field_simp
          nlinarith
        nlinarith
  have htel : (∑ i ∈ Ioc L (U - 1), (1 / (i : ℝ) - 1 / (i + 1 : ℕ))) =
      1 / (L + 1 : ℕ) - 1 / (U : ℝ) := by
    have hset : Ioc L (U - 1) = Ico (L + 1) U := by
      ext i
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hset]
    calc
      _ = -(∑ i ∈ Ico (L + 1) U, (1 / (i + 1 : ℕ) - 1 / (i : ℝ))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [sum_Ico_sub (fun i : ℕ => (1 : ℝ) / i) (show L + 1 ≤ U by omega)]
        ring
  rw [mrt_square_reciprocal_partial_sum a hlt]
  have htop : (∑ i ∈ Icc 1 U, a i) / (U : ℝ) ^ 2 ≤ C / U := by
    apply (div_le_div_of_nonneg_right (hprefix U le_rfl) (sq_nonneg _)).trans_eq
    field_simp
  have hbot : 0 ≤ (∑ i ∈ Icc 1 L, a i) / (L + 1 : ℕ) ^ 2 :=
    div_nonneg (sum_nonneg (fun i _ => ha i)) (sq_nonneg _)
  have hsum := sum_le_sum hgap
  rw [← mul_sum, htel] at hsum
  have hn : 0 ≤ C / (U : ℝ) := div_nonneg hC hUR.le
  calc
    _ ≤ C / U + 2 * C * (1 / (L + 1 : ℕ) - 1 / (U : ℝ)) := by linarith
    _ = 2 * C / (L + 1 : ℕ) - C / U := by ring
    _ ≤ 2 * C / (L + 1 : ℕ) := sub_le_self _ hn
    _ ≤ 2 * C / L := div_le_div_of_nonneg_left (by positivity) hLR
      (by exact_mod_cast Nat.le_add_right L 1)

end TwoPointCorrelations

end OAI
end U32_19

section U32_20
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtDirichletAtom (F : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  F n / (n : ℂ) * Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I)

noncomputable def mrtCofactorPolynomial (P : Finset ℕ) (F : ℕ → ℂ)
    (N : ℕ) (a t : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 (4 * N),
    if (N : ℝ) < a * m ∧ a * m ≤ 2 * N then
      mrtDirichletAtom F m t / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ)
    else 0

lemma mrt_dirichlet_atom_mul_of_product (F A B : ℕ → ℂ)
    {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hF : F (p * m) = A p * B m) (t : ℝ) :
    mrtDirichletAtom F (p * m) t =
      mrtDirichletAtom A p t * mrtDirichletAtom B m t := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he : Complex.exp (((-Real.log ((p * m : ℕ) : ℝ)) * t : ℝ) * Complex.I) =
      Complex.exp (((-Real.log (p : ℝ)) * t : ℝ) * Complex.I) *
        Complex.exp (((-Real.log (m : ℝ)) * t : ℝ) * Complex.I) := by
    rw [Nat.cast_mul, Real.log_mul hpR.ne' hmR.ne', neg_add, add_mul,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  unfold mrtDirichletAtom
  rw [hF, Nat.cast_mul, he]
  ring

lemma mrt_dirichlet_atom_mul (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (t : ℝ) :
    mrtDirichletAtom F (p * m) t =
      mrtDirichletAtom F p t * mrtDirichletAtom F m t :=
  mrt_dirichlet_atom_mul_of_product F F F hp hm (hF p m hp hm) t

lemma mrt_coarse_polynomial_prime_sum (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (F : ℕ → ℂ) (t : ℝ) :
    mrtCoarsePolynomial P L N F t =
      ∑ p ∈ P, ∑ n ∈ Icc 1 (4 * N),
        if p ∣ n then
          if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
            mrtDirichletAtom F n t /
              ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ)
          else 0
        else 0 := by
  unfold mrtCoarsePolynomial mrtExponentialPolynomial mrtCoarseRamareWeight
  simp only [Complex.ofReal_sum, mul_sum, sum_div, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [show Ioc 0 (4 * N) = Icc 1 (4 * N) by ext n; simp only [mem_Ioc, mem_Icc]; omega]
  apply sum_congr rfl
  intro n _
  unfold mrtRamareWeight mrtDirichletAtom
  by_cases hp : p ∣ n
  · by_cases hw : (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N
    · simp only [ite_eq_left hp, ite_eq_left hw, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      ring
    · simp only [ite_eq_left hp, ite_eq_right hw, mul_zero, Complex.ofReal_zero,
        zero_mul, zero_div]
  · simp only [ite_eq_right hp, zero_mul, Complex.ofReal_zero, mul_zero, zero_div]

lemma mrt_coarse_polynomial_cofactor_sum (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) (N : ℕ)
    (F : ℕ → ℂ) (t : ℝ) :
    mrtCoarsePolynomial P L N F t =
      ∑ p ∈ P, ∑ m ∈ Icc 1 (4 * N / p),
        if (N : ℝ) < L p * m ∧ L p * m ≤ 2 * N then
          mrtDirichletAtom F (p * m) t /
            ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ)
        else 0 := by
  rw [mrt_coarse_polynomial_prime_sum]
  apply sum_congr rfl
  intro p hp
  let G : ℕ → ℂ := fun n =>
    if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then
      mrtDirichletAtom F n t / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ)
    else 0
  have he := divisibility_positivePrefix G p (4 * N) (hP p hp).pos
  simp only [positivePrefix_eq_Icc, natDivisibilityIndicator, ite_mul, one_mul, zero_mul] at he
  change (∑ n ∈ Icc 1 (4 * N), if p ∣ n then G n else 0) = _
  rw [he]
  apply sum_congr rfl
  intro m _
  dsimp only [G]
  rw [Nat.mul_div_cancel_left m (hP p hp).pos]

theorem mrt_coarse_polynomial_factorization_of_product (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F A B : ℕ → ℂ)
    (hF : ∀ p ∈ P, ∀ m, 0 < m → F (p * m) = A p * B m) (t : ℝ) :
    mrtCoarsePolynomial P L N F t =
      ∑ p ∈ P, mrtDirichletAtom A p t * mrtCofactorPolynomial P B N (L p) t := by
  rw [mrt_coarse_polynomial_cofactor_sum P hP]
  apply sum_congr rfl
  intro p hp
  have hp0 := (hP p hp).pos
  have hrange : Icc 1 (4 * N / p) ⊆ Icc 1 (4 * N) := by
    intro m hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)⟩
  calc
    _ = ∑ m ∈ Icc 1 (4 * N),
        if (N : ℝ) < L p * m ∧ L p * m ≤ 2 * N then
          mrtDirichletAtom F (p * m) t /
            ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ)
        else 0 := by
      apply sum_subset hrange
      intro m hm hout
      apply ite_eq_right
      intro hw
      have hpm := (mrt_coarse_window_support hδ (show (0 : ℝ) ≤ m by positivity)
        (hL p hp).1 (hL p hp).2 rfl hw).2
      have hmul : (p : ℝ) * m ≤ (4 * N : ℕ) := by
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        push_cast
        nlinarith
      have hnat : p * m ≤ 4 * N := by exact_mod_cast hmul
      exact hout (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
        (Nat.le_div_iff_mul_le hp0).mpr (by simpa only [Nat.mul_comm] using hnat)⟩)
    _ = _ := by
      unfold mrtCofactorPolynomial
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      by_cases hw : (N : ℝ) < L p * m ∧ L p * m ≤ 2 * N
      · rw [ite_eq_left hw, ite_eq_left hw,
          mrt_dirichlet_atom_mul_of_product F A B hp0 (mem_Icc.mp hm).1
            (hF p hp m (mem_Icc.mp hm).1)]
        ring
      · simp only [ite_eq_right hw, mul_zero]

theorem mrt_coarse_polynomial_factorization (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n) (t : ℝ) :
    mrtCoarsePolynomial P L N F t =
      ∑ p ∈ P, mrtDirichletAtom F p t * mrtCofactorPolynomial P F N (L p) t :=
  mrt_coarse_polynomial_factorization_of_product P hP L N hδ hδ2 hL F F F
    (fun p hp m hm => hF p m (hP p hp).pos hm) t

theorem mrt_coarse_polynomial_bins_of_product {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (bin : ℕ → ι) (hbin : ∀ p ∈ P, bin p ∈ J)
    (lower : ι → ℝ) (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, lower (bin p) ≤ p ∧ (p : ℝ) ≤ δ * lower (bin p))
    (F A B : ℕ → ℂ)
    (hF : ∀ p ∈ P, ∀ m, 0 < m → F (p * m) = A p * B m) (t : ℝ) :
    mrtCoarsePolynomial P (fun p => lower (bin p)) N F t =
      ∑ j ∈ J,
        mrtExponentialPolynomial (P.filter (fun p => bin p = j))
          (fun p => A p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t *
        mrtCofactorPolynomial P B N (lower j) t := by
  rw [mrt_coarse_polynomial_factorization_of_product P hP _ N hδ hδ2 hL F A B hF]
  rw [← sum_fiberwise_of_maps_to hbin]
  apply sum_congr rfl
  intro j _
  unfold mrtExponentialPolynomial
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  have hbp := (mem_filter.mp hp).2
  simp only [mrtDirichletAtom, hbp]

theorem mrt_coarse_polynomial_bins {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (bin : ℕ → ι) (hbin : ∀ p ∈ P, bin p ∈ J)
    (lower : ι → ℝ) (N : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, lower (bin p) ≤ p ∧ (p : ℝ) ≤ δ * lower (bin p))
    (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n) (t : ℝ) :
    mrtCoarsePolynomial P (fun p => lower (bin p)) N F t =
      ∑ j ∈ J,
        mrtExponentialPolynomial (P.filter (fun p => bin p = j))
          (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t *
        mrtCofactorPolynomial P F N (lower j) t :=
  mrt_coarse_polynomial_bins_of_product J P hP bin hbin lower N hδ hδ2 hL F F F
    (fun p hp m hm => hF p m (hP p hp).pos hm) t

end TwoPointCorrelations

end OAI
end U32_20

section U32_21
namespace OAI

namespace TwoPointCorrelations

open Finset Problem337
open scoped Classical

lemma sieve_prime_subset_log_cutoff (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {z : ℕ} (hz : 0 < z) :
    (∑ p ∈ P, Real.log p) ≤ Real.log z ↔ (∏ p ∈ P, p) ≤ z := by
  have hp : 0 < ∏ p ∈ P, (p : ℝ) :=
    prod_pos (fun p hp => by exact_mod_cast (hP p hp).pos)
  rw [← sieve_prime_subset_log P hP, Real.log_le_log_iff hp (by exact_mod_cast hz)]
  rw [← Nat.cast_prod]
  exact Nat.cast_le

theorem sieve_goldbach_denominator_half_product (N z : ℕ) (hN : 2 ∣ N) (hz : 2 ≤ z)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hmean : 2 * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ Real.log z / 2) :
    (∏ p ∈ P, (1 + sieveGoldbachWeight N p)) / 2 ≤
      GoldbachSelberg.denominator N (primorial z) z := by
  have hz0 : (0 : ℝ) < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have he := sieve_euler_truncation P (sieveGoldbachWeight N) (fun p => Real.log p)
    (fun p hp => (sieve_goldbach_weight_pos hN (hP p hp)).le)
    (fun p hp => Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) hz0
    ((sieve_goldbach_mean_le hN P hP).trans hmean)
  have hsets : P.powerset.filter (fun T : Finset ℕ => (∑ p ∈ T, Real.log (p : ℝ)) ≤ Real.log z) =
      P.powerset.filter (fun T => (∏ p ∈ T, p) ≤ z) := by
    ext T
    simp only [mem_filter]
    constructor
    · rintro ⟨hT, h⟩
      exact ⟨hT, (sieve_prime_subset_log_cutoff T
        (fun p hp => hP p (mem_powerset.mp hT hp)) (by omega)).mp h⟩
    · rintro ⟨hT, h⟩
      exact ⟨hT, (sieve_prime_subset_log_cutoff T
        (fun p hp => hP p (mem_powerset.mp hT hp)) (by omega)).mpr h⟩
  rw [hsets] at he
  exact he.trans (sieve_prime_subset_denominator N z hN P hP)

theorem sieve_goldbach_denominator_small_primes (N z : ℕ) (hN : 2 ∣ N) (hz : 2 ≤ z)
    {y : ℝ} (hy : 1 ≤ y)
    (hscale : 4 * (Real.log y + halaszMertensConstant) ≤ Real.log z) :
    (∏ p ∈ sievePrimesUpTo y, (1 + sieveGoldbachWeight N p)) / 2 ≤
      GoldbachSelberg.denominator N (primorial z) z := by
  apply sieve_goldbach_denominator_half_product N z hN hz (sievePrimesUpTo y)
    (sievePrimesUpTo_prime y)
  linarith [halasz_prime_prefix_mass_le hy]

end TwoPointCorrelations

end OAI
end U32_21

section U32_22
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_mem_prime_band {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℕ} (hp : p.Prime) (hap : a < p) (hpb : (p : ℝ) ≤ b) :
    p ∈ mrtPrimeBand a b := by
  apply mem_sdiff.mpr
  constructor
  · exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hb).mpr hpb), hp⟩
  · intro h
    have hpa := (Nat.le_floor_iff ha).mp (mem_Iic.mp (mem_filter.mp h).1)
    linarith

lemma halasz_log_band_endpoints {X v : ℝ} (hX : 0 < X)
    {p : ℕ} (hp : p.Prime)
    (hlo : v ≤ Real.log (X / p)) (hhi : Real.log (X / p) < 2 * v) :
    X / Real.exp (2 * v) < p ∧ (p : ℝ) ≤ X / Real.exp v := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hxquot : 0 < X / p := div_pos hX hp0
  have hexlo : Real.exp v ≤ X / p := (Real.le_log_iff_exp_le hxquot).mp hlo
  have hexhi : X / p < Real.exp (2 * v) := (Real.log_lt_iff_lt_exp hxquot).mp hhi
  constructor
  · apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    have h := (div_lt_iff₀ hp0).mp hexhi
    nlinarith
  · apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have h := (le_div_iff₀ hp0).mp hexlo
    nlinarith

theorem halasz_log_band_mass {X v : ℝ} (hX : 0 < X) (hv : 0 < v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧
      v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ v + 2 * halaszMertensConstant := by
  let a := max 1 (X / Real.exp (2 * v))
  let b := X / Real.exp v
  have hb0 : 0 < b := div_pos hX (Real.exp_pos _)
  by_cases hb : 1 ≤ b
  · have hlower : X / Real.exp (2 * v) ≤ b :=
      div_le_div_of_nonneg_left hX.le (Real.exp_pos _)
        (Real.exp_le_exp.mpr (by linarith))
    have ha : 1 ≤ a := le_max_left _ _
    have hab : a ≤ b := max_le hb hlower
    have hsub : P ⊆ mrtPrimeBand a b := by
      intro p hp
      obtain ⟨hprime, hlo, hhi⟩ := hP p hp
      obtain ⟨hpa, hpb⟩ := halasz_log_band_endpoints hX hprime hlo hhi
      exact halasz_mem_prime_band (by dsimp [a]; positivity) hb0.le hprime
        (max_lt (by exact_mod_cast hprime.one_lt) hpa) hpb
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ) / p)
      hsub (fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (mrtPrimeBand_prime hp).one_le))
        (Nat.cast_nonneg _))
    have hlog : Real.log b - Real.log a ≤ v := by
      have hloga : Real.log (X / Real.exp (2 * v)) ≤ Real.log a :=
        Real.log_le_log (div_pos hX (Real.exp_pos _)) (le_max_right _ _)
      rw [Real.log_div hX.ne' (Real.exp_ne_zero _), Real.log_exp] at hloga
      dsimp [b]
      rw [Real.log_div hX.ne' (Real.exp_ne_zero _), Real.log_exp]
      linarith
    exact hsum.trans ((halasz_prime_band_mass_le ha hab).trans (by linarith))
  · have hempty : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hprime, hlo, hhi⟩ := hP p hp
      have hpb := (halasz_log_band_endpoints hX hprime hlo hhi).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      linarith
    rw [hempty, sum_empty]
    exact add_nonneg hv.le (mul_nonneg (by norm_num) halaszMertensConstant_nonneg)

theorem halasz_log_band_mass_linear {X v : ℝ} (hX : 0 < X) (hv : Real.log 2 ≤ v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧
      v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤
      (1 + 2 * halaszMertensConstant / Real.log 2) * v := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (halasz_log_band_mass hX (htwo.trans_le hv) P hP).trans
  have hm := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2 * halaszMertensConstant / Real.log 2 from
      div_nonneg (mul_nonneg (by norm_num) halaszMertensConstant_nonneg) htwo.le)
  rw [div_mul_cancel₀ _ htwo.ne'] at hm
  nlinarith

end TwoPointCorrelations

end OAI
end U32_22

section U32_23
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def halaszPrimeWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) / n else 0

lemma halasz_prime_weight_prefix (x : ℝ) :
    partialCoefficientSum halaszPrimeWeight x =
      ∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p := by
  have he : Icc 0 ⌊x⌋₊ = Iic ⌊x⌋₊ := by ext n; simp
  simp only [partialCoefficientSum, he, sievePrimesUpTo, halaszPrimeWeight, sum_filter]

lemma halasz_prime_weight_band (f : ℝ → ℝ) {a b : ℝ} :
    (∑ p ∈ mrtPrimeBand a b, f p * (Real.log (p : ℝ) / p)) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * halaszPrimeWeight n := by
  have he : mrtPrimeBand a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext n
    simp only [mrtPrimeBand, sievePrimesUpTo, mem_sdiff, mem_filter, mem_Iic, mem_Ioc]
    by_cases hn : n.Prime <;> simp [hn, not_le, and_comm]
  rw [he, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Prime <;> simp [halaszPrimeWeight, hn]

theorem halasz_prime_partial_summation (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ p ∈ mrtPrimeBand a b, f p * (Real.log (p : ℝ) / p)) -
        (∫ t in a..b, f t / t) =
      f b * (partialCoefficientSum halaszPrimeWeight b - Real.log b) -
      f a * (partialCoefficientSum halaszPrimeWeight a - Real.log a) -
      ∫ t in a..b, deriv f t *
        (partialCoefficientSum halaszPrimeWeight t - Real.log t) := by
  have hxn : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun x hx => (ha.trans_le hx.1).ne'
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b := hdf.intervalIntegrable_of_Icc hab
  have hlogi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b :=
    (continuousOn_id.inv₀ hxn).intervalIntegrable_of_Icc hab
  have hfi : IntervalIntegrable (fun x => f x / x) volume a b :=
    (hfc.div continuousOn_id hxn).intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun x => deriv f x * Real.log x) volume a b :=
    (hdf.mul hclog).intervalIntegrable_of_Icc hab
  have hsum : IntervalIntegrable
      (fun t => deriv f t * partialCoefficientSum halaszPrimeWeight t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc halaszPrimeWeight ha.le hdf.integrableOn_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul halaszPrimeWeight ha.le hab hf
    hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab, ← halasz_prime_weight_band f] at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x hx => Real.hasDerivAt_log (hxn x (by simpa [Set.uIcc_of_le hab] using hx)))
    hdfi hlogi
  have hsplit : (∫ t in a..b, deriv f t * Real.log t + f t * t⁻¹) =
      (∫ t in a..b, deriv f t * Real.log t) + ∫ t in a..b, f t / t := by
    simp only [← div_eq_mul_inv]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t *
      (partialCoefficientSum halaszPrimeWeight t - Real.log t)) =
      (∫ t in a..b, deriv f t * partialCoefficientSum halaszPrimeWeight t) -
      ∫ t in a..b, deriv f t * Real.log t := by
    simp only [mul_sub]
    exact intervalIntegral.integral_sub hsum hdmain
  rw [herr, hAbel]
  dsimp [partialCoefficientSum] at *
  linarith

end TwoPointCorrelations

end OAI
end U32_23

section U32_24
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszPrimeTerm (f : ℕ → ℂ) (N p : ℕ) : ℂ :=
  (Real.log (p : ℝ) : ℂ) * f p * (∑ m ∈ Icc 1 (N / p), f m)

noncomputable def halaszPrimePrefix (f : ℕ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ p ∈ sievePrimesUpTo x, halaszPrimeTerm f N p

noncomputable def halaszPrimeBandConvolution (f : ℕ → ℂ) (N : ℕ) (L U : ℝ) : ℂ :=
  ∑ p ∈ mrtPrimeBand L U, halaszPrimeTerm f N p

lemma halasz_prime_term_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (N p : ℕ) (hp : p.Prime) :
    ‖halaszPrimeTerm f N p‖ ≤ (N : ℝ) * (Real.log (p : ℝ) / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
    apply (le_div_iff₀ hp0).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  unfold halaszPrimeTerm
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  calc
    _ ≤ Real.log (p : ℝ) * 1 * ((N / p : ℕ) : ℝ) := by
      gcongr
      · exact hf p hp.pos
      · exact halasz_bounded_prefix_norm f hf (N / p)
    _ ≤ Real.log (p : ℝ) * ((N : ℝ) / p) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hlog
    _ = _ := by ring

lemma halasz_prime_set_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ‖∑ p ∈ P, halaszPrimeTerm f N p‖ ≤
      (N : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / p := by
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  exact sum_le_sum (fun p hp => halasz_prime_term_bound f hf N p (hP p hp))

lemma halasz_prime_prefix_eq (f : ℕ → ℂ) (N : ℕ) :
    halaszPrimePrefix f N N = halaszPrimeConvolution f N := by
  have he : sievePrimesUpTo (N : ℝ) = (Icc 1 N).filter Nat.Prime := by
    ext p
    simp only [sievePrimesUpTo, Nat.floor_natCast, mem_filter, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  simp only [halaszPrimePrefix, he, halaszPrimeConvolution, halaszPrimeTerm]

lemma halasz_prime_band_eq (f : ℕ → ℂ) (N : ℕ) {L U : ℝ} (hLU : L ≤ U) :
    halaszPrimeBandConvolution f N L U =
      halaszPrimePrefix f N U - halaszPrimePrefix f N L := by
  exact sum_sdiff_eq_sub (f := halaszPrimeTerm f N) (mrt_sievePrimesUpTo_mono hLU)

lemma halasz_prime_prefix_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖halaszPrimePrefix f N x‖ ≤ (N : ℝ) * (Real.log x + halaszMertensConstant) := by
  exact (halasz_prime_set_bound f hf N _ (sievePrimesUpTo_prime x)).trans
    (mul_le_mul_of_nonneg_left (halasz_prime_prefix_mass_le hx) (Nat.cast_nonneg _))

lemma halasz_prime_band_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) {L U : ℝ} (hL : 1 ≤ L) (hLU : L ≤ U) :
    ‖halaszPrimeBandConvolution f N L U‖ ≤
      (N : ℝ) * (Real.log U - Real.log L + 2 * halaszMertensConstant) := by
  exact (halasz_prime_set_bound f hf N _ (fun _ hp => mrtPrimeBand_prime hp)).trans
    (mul_le_mul_of_nonneg_left (halasz_prime_band_mass_le hL hLU) (Nat.cast_nonneg _))

theorem halasz_prime_truncation_error (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ (N : ℝ) / 2) :
    ‖halaszPrimeConvolution f N - halaszPrimeBandConvolution f N L ((N : ℝ) / 2)‖ ≤
      (N : ℝ) * (Real.log L + Real.log 2 + 3 * halaszMertensConstant) := by
  have hN : (2 : ℝ) ≤ N := by linarith
  have hhalf : (N : ℝ) / 2 ≤ N := by linarith
  have he : halaszPrimeConvolution f N -
      halaszPrimeBandConvolution f N L ((N : ℝ) / 2) =
      halaszPrimePrefix f N L +
        halaszPrimeBandConvolution f N ((N : ℝ) / 2) N := by
    rw [halasz_prime_band_eq f N hLN, halasz_prime_band_eq f N hhalf,
      halasz_prime_prefix_eq]
    ring
  rw [he]
  calc
    _ ≤ ‖halaszPrimePrefix f N L‖ +
        ‖halaszPrimeBandConvolution f N ((N : ℝ) / 2) N‖ := norm_add_le _ _
    _ ≤ (N : ℝ) * (Real.log L + halaszMertensConstant) +
        (N : ℝ) * (Real.log 2 + 2 * halaszMertensConstant) := by
      apply add_le_add (halasz_prime_prefix_bound f hf N hL)
      exact (halasz_prime_set_bound f hf N _ (fun _ hp => mrtPrimeBand_prime hp)).trans
        (mul_le_mul_of_nonneg_left (halasz_upper_half_prime_mass hN) (Nat.cast_nonneg _))
    _ = _ := by ring

theorem halasz_truncated_convolution_mean_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖halaszPrimeBandConvolution f N L ((N : ℝ) / 2)‖ +
        (N : ℝ) * (Real.log L + Real.log 2 + 3 * halaszMertensConstant +
          halaszPrimePowerConstant + 1) := by
  have hN : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have ht := halasz_prime_truncation_error f hf N hL hLN
  have hm := halasz_prime_convolution_mean_bound f hf hmul N hN
  have hn := norm_add_le (halaszPrimeBandConvolution f N L ((N : ℝ) / 2))
    (halaszPrimeConvolution f N - halaszPrimeBandConvolution f N L ((N : ℝ) / 2))
  rw [add_sub_cancel] at hn
  linarith

end TwoPointCorrelations

end OAI
end U32_24
