import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Conjectures.Erdos.EpsMrtShortExponential.P020
import Conjectures.Erdos.EpsMrtShortExponential.P025
import Conjectures.Erdos.EpsMrtShortExponential.P033
import Conjectures.Erdos.EpsMrtShortExponential.P034
import Conjectures.Erdos.EpsMrtShortExponential.P035
import Conjectures.Erdos.EpsMrtShortExponential.P036
import Conjectures.Erdos.EpsMrtShortExponential.P042
import Conjectures.Erdos.EpsMrtShortExponential.P048
import Conjectures.Erdos.EpsMrtShortExponential.P049
import Conjectures.Erdos.EpsMrtShortExponential.P050

section U51_0
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped ComplexConjugate

lemma halasz_power_phase_frequency_add (t u x : ℝ) :
    halaszPowerPhase (t + u) x = halaszPowerPhase t x * halaszPowerPhase u x := by
  simp only [halaszPowerPhase, neg_add, add_mul, Complex.ofReal_add, Complex.exp_add]

lemma halasz_power_phase_twist (t : ℝ) (n : ℕ) :
    conj (mrtArchimedeanTwist t n) = halaszPowerPhase t n := by
  rw [mrtArchimedeanTwist, ← Complex.exp_conj]
  unfold halaszPowerPhase
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma halasz_twisted_phase_mean (F : ℕ → ℂ) (t u : ℝ) (N : ℕ) :
    halaszPhaseMean (halaszTwistedFunction F t) u N = halaszPhaseMean F (t + u) N := by
  unfold halaszPhaseMean
  apply sum_congr rfl
  intro n _
  rw [halaszTwistedFunction, halasz_power_phase_twist, halasz_power_phase_frequency_add]
  ring

lemma halasz_twisted_dyadic (F : ℕ → ℂ) (t u : ℝ) (N : ℕ) :
    mrtDyadicPolynomial (halaszTwistedFunction F t) N u = mrtDyadicPolynomial F N (t + u) := by
  rw [halasz_dyadic_phase, halasz_dyadic_phase]
  apply sum_congr rfl
  intro n _
  rw [halaszTwistedFunction, halasz_power_phase_twist, halasz_power_phase_frequency_add]
  ring

lemma halasz_typical_twist {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (F : ℕ → ℂ) (t : ℝ) :
    mrtTypicalCoefficient J P (halaszTwistedFunction F t) =
      halaszTwistedFunction (mrtTypicalCoefficient J P F) t := by
  funext n
  by_cases ht : mrtTypical J P n <;>
    simp [mrtTypicalCoefficient, halaszTwistedFunction, ht]

end TwoPointCorrelations

end OAI
end U51_0

section U51_1
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

lemma halasz_short_sum_sub (F G : ℕ → ℂ) (H : ℕ) (α x : ℝ) :
    shortExponentialSum (fun n => F n - G n) H α x =
      shortExponentialSum F H α x - shortExponentialSum G H α x := by
  simp only [shortExponentialSum, sub_mul, sum_sub_distrib]

theorem halasz_exceptional_kernel {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (hTN : T ≤ N) :
    (∫ t : ℝ, mrtShortKernel T t *
      ‖mrtDyadicPolynomial F N t -
        mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t‖ ^ 2) ≤
      224 * Real.exp 1 *
        (((Finset.Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N := by
  let b := fun n => F n - mrtTypicalCoefficient J P F n
  let δ := (((Finset.Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N
  let A := 16 * Real.exp 1 * δ
  let C := (∑ n ∈ Finset.Ioc N (2*N), ‖b n‖ * Real.exp (-Real.log (n:ℝ)))^2
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have he (t : ℝ) : mrtLogDirichlet (Finset.Ioc N (2*N)) b t =
      mrtDyadicPolynomial F N t - mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t := by
    rw [mrt_log_dirichlet_polynomial _ (fun n hn => hN.trans (Finset.mem_Ioc.mp hn).1)]
    exact halasz_dyadic_sub F (mrtTypicalCoefficient J P F) N t
  have hFc : Continuous (fun t =>
      ‖mrtDyadicPolynomial F N t - mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t‖^2) :=
    ((mrtExponentialPolynomial_continuous _ _ _).sub
      (mrtExponentialPolynomial_continuous _ _ _)).norm.pow 2
  have hbound (t : ℝ) :
      ‖mrtDyadicPolynomial F N t - mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t‖^2 ≤ C := by
    rw [← he]
    exact pow_le_pow_left₀ (norm_nonneg _) (mrt_log_dirichlet_norm _ _ t) 2
  have hp (v : ℝ) (hv : 0 < v) :
      (∫ t in -v..v, ‖mrtDyadicPolynomial F N t -
        mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t‖^2) ≤ A*(v/N+1) := by
    have hh := halasz_exceptional_dyadic_energy J P F hF hN hv
    have hr : 0 ≤ v/(N:ℝ) := div_nonneg hv.le hNr.le
    rw [show 8 * Real.exp 1 * (v / N + 2) *
      (((Finset.Ioc N (2*N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N =
        (8 * Real.exp 1 * δ) * (v / N + 2) by dsimp [δ]; ring] at hh
    have hcoef : 0 ≤ 8 * Real.exp 1 * δ := by positivity
    apply hh.trans
    dsimp [A]
    nlinarith [mul_nonneg hcoef hr]
  have hh := mrt_short_kernel_finite_height _ hFc (fun _ => sq_nonneg _) hbound
    hNr hT hTN hA hA (fun v hv _ => hp v (hT.trans_le hv))
    (fun v hv => hp v (hNr.trans_le hv))
  have hratio : (T/(N:ℝ))^2 ≤ 1 := by
    have hle := (div_le_one hNr).mpr hTN
    have hge : 0 ≤ T/(N:ℝ) := div_nonneg hT.le hNr.le
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 4*A by positivity)
  apply hh.trans
  calc
    _ ≤ 10*A + 4*A := add_le_add le_rfl (by simpa only [mul_one] using hm)
    _ = _ := by dsimp [A, δ]; ring

theorem halasz_typical_short_error {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N H : ℕ} (hH : 0 < H) (hHN : H ≤ N)
    {δ : ℝ} (hδ : ∀ k ∈ ({N, 2*N} : Finset ℕ),
      (((Finset.Ioc k (2*k)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / k ≤ δ) :
    (∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum F H 0 x -
      shortExponentialSum (mrtTypicalCoefficient J P F) H 0 x‖^2) /
        ((N:ℝ)*(H:ℝ)^2) ≤ (139968/(2*Real.pi)) * (448*Real.exp 1*δ) := by
  have hN : 0 < N := hH.trans_le hHN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hTN : (N:ℝ)/H ≤ N := (div_le_iff₀ hHr).mpr (by nlinarith)
  have hk (k : ℕ) (hk : k ∈ ({N, 2*N} : Finset ℕ)) :
      (∫ t : ℝ, mrtShortKernel ((N:ℝ)/H) t *
        ‖mrtDyadicPolynomial F k t -
          mrtDyadicPolynomial (mrtTypicalCoefficient J P F) k t‖^2) ≤
        224*Real.exp 1*δ := by
    have hNk : N ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    have hh := halasz_exceptional_kernel J P F hF (hN.trans_le hNk)
      (div_pos hNr hHr) (hTN.trans (by exact_mod_cast hNk))
    apply hh.trans
    have hm := mul_le_mul_of_nonneg_left (hδ k hk)
      (by positivity : 0 ≤ 224*Real.exp 1)
    simpa only [mul_div_assoc] using hm
  have hh := mrt_literal_short_energy_dyadic
    (fun n => F n - mrtTypicalCoefficient J P F n) hH hHN
  simp_rw [halasz_short_sum_sub, halasz_dyadic_sub] at hh
  have hs := add_le_add (hk N (by simp)) (hk (2*N) (by simp))
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

end TwoPointCorrelations

end OAI
end U51_1

section U51_2
namespace OAI

namespace TwoPointCorrelations

theorem mrt_mixed_real_bin_threshold {η Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ) (hY : 1 < Y)
    (hu : 1 ≤ u) (hτ : 0 ≤ τ)
    (hcost : mrtAmplificationCost (mrtAmplificationOrder ⌈Y⌉₊ u)
        (Real.log (⌈Y⌉₊ : ℝ)) (mrtFrequencyExponent η j) ≤
      η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((mrtAmplificationOrder ⌈Y⌉₊ u).factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
          (2 * mrtAmplificationOrder ⌈Y⌉₊ u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hc := mrt_real_prime_bin_ceil hY
  have hlog : Real.log Y ≤ Real.log (⌈Y⌉₊ : ℝ) :=
    Real.log_le_log (by linarith) hc.2.1
  have ha := mrtFrequencyExponent_nonneg hη hη' j
  have hden : Real.exp (-mrtFrequencyExponent η j * Real.log (⌈Y⌉₊ : ℝ)) ≤
      Real.exp (-mrtFrequencyExponent η j * Real.log Y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog (by linarith))
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le hden
    (2 * mrtAmplificationOrder ⌈Y⌉₊ u)
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hp).trans
  exact mrt_mixed_threshold_amplification hη hη'
    (by exact_mod_cast hc.1) hu hτ j hcost

theorem mrt_mixed_real_bin_separation {η Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ) (hY : 1 < Y)
    (hlogY : 1 ≤ Real.log Y)
    (hYu : Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log u) (hu0 : 0 < u) (hτ : 0 ≤ τ)
    (hsep : 32 * ((j : ℝ) + 2) ^ 2 * (Real.log (Real.log u) + 1) ≤
      η * Real.log Y)
    (hsize : 8 * ((j : ℝ) + 2) ^ 2 * (Real.log Y + Real.log 2) ≤
      η * Real.log u) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((mrtAmplificationOrder ⌈Y⌉₊ u).factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
          (2 * mrtAmplificationOrder ⌈Y⌉₊ u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hc := mrt_real_prime_bin_ceil hY
  have hlog : Real.log Y ≤ Real.log (⌈Y⌉₊ : ℝ) :=
    Real.log_le_log (by linarith) hc.2.1
  apply mrt_mixed_real_bin_threshold hη hη' j hY
    ((Real.log_nonneg_iff hu0).mp (by linarith)) hτ
  apply mrt_amplification_cost_of_separation hη j
    (by exact_mod_cast (show 0 < ⌈Y⌉₊ by omega)) hu0 (hlogY.trans hlog) hYu
  · exact hsep.trans (mul_le_mul_of_nonneg_left hlog hη)
  · exact (mul_le_mul_of_nonneg_left hc.2.2.2 (by positivity)).trans hsize

end TwoPointCorrelations

end OAI
end U51_2

section U51_3
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem minor_arc_typical_working_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ,
      ∀ {ι : Type*} (I : Finset ι) (P : ι → Finset ℕ),
      (∀ i ∈ I, ∀ p ∈ P i, p.Prime) → Set.PairwiseDisjoint (I:Set ι) P →
      ∀ i ∈ I, ∀ X H : ℕ, 2 ≤ H → H ≤ X →
      1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
      ∀ W : ℝ, 1 ≤ W → Real.log (H:ℝ) ≤ W^(1/5:ℝ) →
      (∀ p ∈ P i, p ≠ 2 ∧ 2*R₀ ≤ p ∧ 2*W ≤ (p:ℝ) ∧ (p:ℝ) ≤ (H:ℝ)/W) →
      ∀ F : ℕ → ℂ, Multiplicative F → OneBounded F →
      ∀ r : ℤ, ∀ q : ℕ, 2 ≤ q → W ≤ (q:ℝ) → (q:ℝ) ≤ (H:ℝ)/W →
      ∀ α : ℝ, IsCoprime (q:ℤ) r → |α-(r:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      shortExponentialIntegral (mrtTypicalCoefficient I P F) X H α ≤
        C*(X:ℝ)*H*majorArcWorkingError W := by
  obtain ⟨C,hC,R₀,hbound⟩ := minor_arc_typical_parameter_range_saving
  refine ⟨C+12,by positivity,R₀,?_⟩
  intro ι I P hP hdis i hi X H hH hHX hLH hLL W hW hcap hrange F hFm hFb r q hq hWq hqH α hcop happ
  have hW0 : 0 < W := by linarith
  have hR : 0 < ⌈W⌉₊ := Nat.ceil_pos.mpr hW0
  have hpr : ∀ p ∈ P i, ⌈W⌉₊ ≤ p ∧ p ≤ H := by
    intro p hp
    have hr := hrange p hp
    refine ⟨Nat.ceil_le.mpr (by linarith [hr.2.2.1]),?_⟩
    exact_mod_cast hr.2.2.2.trans (div_le_self (Nat.cast_nonneg H) hW)
  have htail : (∑ p ∈ P i, 1/(p:ℝ)^2) ≤ 2/W := by
    apply (minor_arc_square_reciprocal_sum (P i) ⌈W⌉₊ H hR hpr).trans
    exact div_le_div_of_nonneg_left (by norm_num) hW0 (Nat.le_ceil W)
  have hworking := major_arc_minor_working_rate hW hLH hcap
  have hinv : W⁻¹ ≤ majorArcWorkingError W := by
    calc
      _ = W^(-1:ℝ) := (Real.rpow_neg_one W).symm
      _ ≤ W^(-1/5:ℝ) := Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hW0.le _)
        (by linarith [Real.log_nonneg hW])
  have hx : (X:ℝ)+(H:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show X+H ≤ 2*X by omega)
  have hmain := mul_le_mul_of_nonneg_left hworking (show 0 ≤ C*(X:ℝ)*H by positivity)
  have he : 3*(H:ℝ)*(X+H)*(∑ p ∈ P i, 1/(p:ℝ)^2) ≤
      12*(X:ℝ)*H*majorArcWorkingError W := by
    calc
      _ ≤ 3*(H:ℝ)*(X+H)*(2/W) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ 3*(H:ℝ)*(2*X)*(2/W) := by gcongr
      _ = 12*(X:ℝ)*H*W⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)
  apply (hbound I P hP hdis i hi X H hH hHX hLH hLL W hW hrange
    F hFm hFb r q hq hWq hqH α hcop happ).trans
  have hh := add_le_add hmain he
  convert hh using 1 <;> ring

end TwoPointCorrelations

end OAI
end U51_3

section U51_4
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

noncomputable def halaszTriangleIntegral (N u v : ℝ) : ℂ :=
  (∫ x in N/2..3*N/2, ((2/N*x-1:ℝ):ℂ)*halaszLogPhase u v x) +
  (∫ x in 3*N/2..5*N/2, ((-(2/N)*x+5:ℝ):ℂ)*halaszLogPhase u v x)

lemma halasz_triangle_stationary (N u v : ℝ) (hN : 0 < N) (hu : 0 < u) :
    ‖halaszTriangleIntegral N u v‖ ≤ 110*N/Real.sqrt u := by
  have h1 := halasz_log_stationary_affine u v (N/2) (3*N/2) (2/N) (-1) hu
    (by positivity) (by linarith)
  have h2 := halasz_log_stationary_affine u v (3*N/2) (5*N/2) (-(2/N)) 5 hu
    (by positivity) (by linarith)
  have he1 : 2/N*(3*N/2)+(-1) = 2 := by field_simp [hN.ne']; ring
  have he2 : -(2/N)*(5*N/2)+5 = 0 := by field_simp [hN.ne']; ring
  have he3 : |2/N| = 2/N := abs_of_pos (by positivity)
  have he4 : |-(2/N)| = 2/N := by rw [abs_neg, he3]
  rw [he1, he3, abs_of_pos (by norm_num : (0:ℝ)<2)] at h1
  rw [he2, he4, abs_zero] at h2
  have hr1 : (2+2/N*(3*N/2-N/2))*(10*(3*N/2)/Real.sqrt u) =
      60*N/Real.sqrt u := by field_simp [hN.ne']; ring
  have hr2 : (0+2/N*(5*N/2-3*N/2))*(10*(5*N/2)/Real.sqrt u) =
      50*N/Real.sqrt u := by field_simp [hN.ne']; ring
  rw [hr1] at h1
  rw [hr2] at h2
  exact (norm_add_le _ _).trans (by
    change ‖_‖ + ‖_‖ ≤ _
    simp only [sub_eq_add_neg, div_eq_mul_inv] at h1 h2 ⊢
    linarith)

lemma halasz_triangle_boundary (N u v : ℝ) (hN : 0 < N) :
    halaszLogDoublePrimitive u v (2/N) (-1) (3*N/2) -
      halaszLogDoublePrimitive u v (2/N) (-1) (N/2) +
      halaszLogDoublePrimitive u v (-(2/N)) 5 (5*N/2) -
      halaszLogDoublePrimitive u v (-(2/N)) 5 (3*N/2) =
    ((2/N:ℝ):ℂ) *
      (2*halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2 -
        halaszLogPhase u v (N/2)/(halaszLogSlope u v (N/2):ℂ)^2 -
        halaszLogPhase u v (5*N/2)/(halaszLogSlope u v (5*N/2):ℂ)^2) := by
  have hLa : 2/N*(N/2)+(-1) = 0 := by field_simp [hN.ne']; ring
  have hLb : 2/N*(3*N/2)+(-1) = 2 := by field_simp [hN.ne']; ring
  have hRb : -(2/N)*(3*N/2)+5 = 2 := by field_simp [hN.ne']; ring
  have hRc : -(2/N)*(5*N/2)+5 = 0 := by field_simp [hN.ne']; ring
  unfold halaszLogDoublePrimitive halaszLogAmplitude0 halaszLogAmplitude2
  rw [hLa, hLb, hRb, hRc]
  push_cast
  ring

theorem halasz_triangle_double_integral (N u v : ℝ) (hN : 0 < N)
    (hd : ∀ x ∈ Set.Icc (N/2) (5*N/2), halaszLogSlope u v x ≠ 0) :
    halaszTriangleIntegral N u v =
      ((2/N:ℝ):ℂ) *
        (2*halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2 -
          halaszLogPhase u v (N/2)/(halaszLogSlope u v (N/2):ℂ)^2 -
          halaszLogPhase u v (5*N/2)/(halaszLogSlope u v (5*N/2):ℂ)^2) -
      ((∫ x in N/2..3*N/2, (halaszLogAmplitude2Deriv u v (2/N) (-1) x:ℂ)*
        halaszLogPhase u v x) +
       ∫ x in 3*N/2..5*N/2, (halaszLogAmplitude2Deriv u v (-(2/N)) 5 x:ℂ)*
        halaszLogPhase u v x) := by
  have h1 := halasz_log_double_integral u v (2/N) (-1) (N/2) (3*N/2)
    (by positivity) (by linarith) (fun x hx => hd x ⟨hx.1, by linarith [hx.2]⟩)
  have h2 := halasz_log_double_integral u v (-(2/N)) 5 (3*N/2) (5*N/2)
    (by positivity) (by linarith) (fun x hx => hd x ⟨by linarith [hx.1], hx.2⟩)
  have he := halasz_triangle_boundary N u v hN
  dsimp only [halaszTriangleIntegral]
  simp only [sub_eq_add_neg] at h1 h2 he ⊢
  rw [h1, h2]
  linear_combination he

end TwoPointCorrelations

end OAI
end U51_4

section U51_5
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped ComplexConjugate

lemma halasz_distance_monotone (F : ℕ → ℂ) (hF : OneBounded F) (t : ℝ) :
    Monotone (fun N => squaredDistance F (mrtArchimedeanTwist t) N) := by
  intro n N hnN
  unfold squaredDistance
  apply sum_le_sum_of_subset_of_nonneg (halasz_prime_cutoff_subset hnN)
  intro p hp _
  have hp0 := (mem_filter.mp hp).2.pos
  have hn : ‖F p * conj (mrtArchimedeanTwist t p)‖ ≤ 1 := by
    simpa only [norm_mul, Complex.norm_conj, mrtArchimedeanTwist_norm, mul_one] using hF p hp0
  exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans hn)) (Nat.cast_nonneg p)

lemma halasz_decay_half (M : ℝ) :
    (M + 1) * Real.exp (-M) ≤ 2 * Real.exp (-M / 2) := by
  have hh := Real.add_one_le_exp (M / 2)
  have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-M)).le
  have he : Real.exp (M / 2) * Real.exp (-M) = Real.exp (-M / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hm
  nlinarith [Real.exp_pos (-M)]

theorem halasz_centered_prefix : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ 2 * X → X ≤ N ^ 3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (t T M : ℝ), 0 ≤ M → |t| + Real.log (2 * N : ℕ) ^ 8 ≤ T →
      (∀ v : ℝ, |v| ≤ T → M ≤ squaredDistance F (mrtArchimedeanTwist v) X) →
      ∀ k ∈ Icc N (2 * N),
        ‖halaszPhaseMean (halaszTwistedFunction F t) 0 k‖ ≤
          C * (Real.exp (-M / 2) + Real.log (Real.log N) / Real.log N) * k := by
  obtain ⟨C, X₀, hC, hmean⟩ := halasz_general_twisted_mean
  obtain ⟨K, hK, hcut⟩ := halasz_distance_cutoff_loss
  let D := 2 * C * Real.exp K + C
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  have hNX : ∀ᶠ N : ℕ in atTop, X₀ ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X₀)
  have hNL : ∀ᶠ N : ℕ in atTop, Real.exp 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (Real.exp 1))
  filter_upwards [hNX, hNL, eventually_ge_atTop 2] with N hNX hNL hN2
  intro X _hNX₂ hXN F hF1 hFm hFb t T M hM hT hdist k hk
  have hNk : N ≤ k := (mem_Icc.mp hk).1
  have hk₂ : k ≤ 2 * N := (mem_Icc.mp hk).2
  have hk2 : 2 ≤ k := hN2.trans hNk
  have hXk : X ≤ k ^ 3 := hXN.trans (by gcongr)
  have hlogk : Real.log (N : ℝ) ≤ Real.log k := Real.log_le_log
    (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hNk)
  have hlog2k : Real.log (k : ℝ) ≤ Real.log (2 * N : ℕ) := Real.log_le_log
    (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hk₂)
  have hl0 : 0 ≤ Real.log (k : ℝ) := (Real.exp_pos 1).le.trans (hNL.trans hlogk)
  have hheight : |t| + Real.log (k : ℝ) ^ 8 ≤ T := by
    have hp := pow_le_pow_left₀ hl0 hlog2k 8
    linarith
  let M' := max 0 (M - K)
  have hd : ∀ v : ℝ, |v| ≤ T → M' ≤ squaredDistance F (mrtArchimedeanTwist v) k := by
    intro v hv
    apply max_le
    · exact halasz_distance_nonneg F hFb k v
    · have hd := hdist v hv
      by_cases hkX : k ≤ X
      · have hh := hcut F hFb k X hk2 hkX hXk v
        linarith
      · have hh := halasz_distance_monotone F hFb v (by omega : X ≤ k)
        linarith
  have hm := hmean k (hNX.trans (by exact_mod_cast hNk)) F hF1 hFm hFb
    t T M' (le_max_left _ _) hheight hd
  have he := (halasz_decay_shift hM hK).trans
    (mul_le_mul_of_nonneg_left (halasz_decay_half M) (Real.exp_pos K).le)
  have hR := Real.log_div_self_antitoneOn hNL (hNL.trans hlogk) hlogk
  have hRN : 0 ≤ Real.log (Real.log (N : ℝ)) / Real.log N := by
    apply div_nonneg
    · apply Real.log_nonneg
      exact (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hNL
    · exact (Real.exp_pos 1).le.trans hNL
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hbound : ((M' + 1) * Real.exp (-M') + Real.log (Real.log k) / Real.log k) ≤
      2 * Real.exp K * Real.exp (-M / 2) + Real.log (Real.log N) / Real.log N := by
    dsimp [M']
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hbound (mul_nonneg hC.le hk0)
  have hf : ‖halaszPhaseMean (halaszTwistedFunction F t) 0 k‖ =
      ‖∑ n ∈ Icc 1 k, F n * star (mrtArchimedeanTwist t n)‖ := by
    simp [halaszPhaseMean, halaszPowerPhase, halaszTwistedFunction]
  rw [hf]
  apply hm.trans
  apply hp.trans
  have hfinal : C * (2 * Real.exp K * Real.exp (-M / 2) +
      Real.log (Real.log N) / Real.log N) ≤
      D * (Real.exp (-M / 2) + Real.log (Real.log N) / Real.log N) := by
    dsimp [D]
    nlinarith [mul_nonneg hC.le (Real.exp_pos (-M / 2)).le,
      mul_nonneg (mul_nonneg hC.le (Real.exp_pos K).le) hRN]
  calc
    _ = (C * (2 * Real.exp K * Real.exp (-M / 2) +
        Real.log (Real.log N) / Real.log N)) * k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfinal hk0

end TwoPointCorrelations

end OAI
end U51_5

section U51_6
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem halasz_typical_near_energy {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) (A E U : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hU : 0 < U)
    (hcenter : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean F 0 k‖ ≤ A * k)
    (hnear : ∀ u ∈ Set.Icc (-U) U, ∀ k ∈ Icc N (2 * N),
      ‖halaszPhaseMean F u k -
        (halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean F 0 k‖ ≤ E * k) :
    (∫ u in -U..U, ‖mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N u‖ ^ 2) ≤
      16 * Real.exp 1 * (U / N + 2) *
        (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N +
      100 * Real.pi * A ^ 2 + 200 * U * E ^ 2 := by
  have hbase := halasz_near_dyadic_energy F hN A E U hA hE hU.le hcenter hnear
  have herr := halasz_exceptional_dyadic_energy J P F hF hN hU
  have ht : -U ≤ U := by linarith
  have hc1 : Continuous (mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N) :=
    mrtExponentialPolynomial_continuous _ _ _
  have hc2 : Continuous (mrtDyadicPolynomial F N) := mrtExponentialPolynomial_continuous _ _ _
  have hs := mrt_restricted_energy_split
    (mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N) (mrtDyadicPolynomial F N)
    hc1 hc2 hU.le (Set.Subset.refl (Set.Ioc (-U) U))
  rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht] at hs
  simp_rw [norm_sub_rev] at hs
  calc
    _ ≤ 2 * (∫ u in -U..U, ‖mrtDyadicPolynomial F N u -
          mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N u‖ ^ 2) +
        2 * (∫ u in -U..U, ‖mrtDyadicPolynomial F N u‖ ^ 2) := hs
    _ ≤ 2 * (8 * Real.exp 1 * (U / N + 2) *
          (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N) +
        2 * (50 * Real.pi * A ^ 2 + 100 * U * E ^ 2) := by linarith
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U51_6

section U51_7
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma mrt_typical_prefix_count {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (k : ℕ) [NeZero k] :
    (((Icc 1 k).filter (fun n => ¬mrtTypical J P n)).card : ℝ) =
      (k:ℝ)*(uniformFiniteLaw (Fin k)).probability
        (fun n => ¬mrtTypical J P (1+n.val)) := by
  unfold FiniteLaw.probability FiniteLaw.average uniformFiniteLaw
  dsimp only
  rw [← mul_sum, Fintype.card_fin, ← mul_assoc]
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [mul_one_div_cancel hk, one_mul]
  calc
    _ = ∑ n ∈ Icc 1 k, if ¬mrtTypical J P n then (1:ℝ) else 0 := by
      rw [← sum_filter]
      simp
    _ = _ := by
      symm
      apply sum_bij (fun n : Fin k => fun _ => 1+n.val)
      · intro n _
        exact mem_Icc.mpr ⟨by omega,by have hn:=n.isLt; omega⟩
      · intro n _ m _ he
        apply Fin.ext
        omega
      · intro n hn
        refine ⟨⟨n-1,?_⟩,mem_univ _,?_⟩
        · have hn := mem_Icc.mp hn
          omega
        · have hn := mem_Icc.mp hn
          change 1+(n-1)=n
          omega
      · intro n _
        simp

lemma mrt_typical_prefix_difference {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F) (t : ℝ) (k : ℕ) :
    ‖halaszPhaseMean (mrtTypicalCoefficient J P F) t k - halaszPhaseMean F t k‖ ≤
      (((Icc 1 k).filter (fun n => ¬mrtTypical J P n)).card : ℝ) := by
  unfold halaszPhaseMean
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Icc 1 k,
        ‖mrtTypicalCoefficient J P F n*halaszPowerPhase t n-F n*halaszPowerPhase t n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 k, if ¬mrtTypical J P n then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases ht : mrtTypical J P n
      · simp [mrtTypicalCoefficient,ht]
      · simpa only [mrtTypicalCoefficient,ht,ite_false,zero_mul,zero_sub,norm_neg,
          norm_mul,halasz_power_phase_norm,mul_one,not_false_eq_true,ite_true]
          using hF n (mem_Icc.mp hn).1
    _ = _ := by rw [← sum_filter]; simp

theorem mrt_typical_centered_prefix_density : ∃ C : ℝ, 0<C ∧
    ∀ᶠ N : ℕ in atTop, ∀ P Q : ℝ, ∀ J : ℕ,
      2≤P → P≤Q → 1≤Real.log Q →
      (∀ j∈Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ F : ℕ → ℂ, OneBounded F → ∀ τ : ℝ, ∀ k∈Icc N (2*N),
      ‖halaszPhaseMean (halaszTwistedFunction (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) τ) 0 k -
        halaszPhaseMean (halaszTwistedFunction F τ) 0 k‖ ≤
        C*(Real.log P/Real.log Q)*k := by
  obtain ⟨C,hC,hdensity⟩ := mrt_typical_density
  refine ⟨C,hC,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually hdensity,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop 2]
    with N hdensity hLN hN2
  intro P Q J hP hPQ hQ hmax F hF τ k hk
  have hNk := (mem_Icc.mp hk).1
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hNkR : (N:ℝ)≤k := by exact_mod_cast hNk
  have : NeZero k := ⟨by omega⟩
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  have hs : Real.sqrt (Real.log N) ≤ (Real.log N)^(99/100:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hLN (by norm_num)
  have hscale : (1/2:ℝ)*Real.exp ((Real.log N)^(199/200:ℝ)) ≤ k := by
    have hp := Real.rpow_le_self_of_one_le hLN (show (199/200:ℝ)≤1 by norm_num)
    have he := Real.exp_le_exp.mpr hp
    rw [Real.exp_log hN0] at he
    nlinarith [Real.exp_pos ((Real.log N)^(199/200:ℝ))]
  have heq (n:ℕ) :
      mrtTypical univ (fun j:{j:ℕ // j∈(Icc 1 J:Finset ℕ)} => V j) n ↔
        mrtTypical (Icc 1 J) V n := by simp [mrtTypical]
  have hp := hdensity P Q J hP hPQ hQ
    (fun j hj => (hmax j hj).trans (Real.exp_le_exp.mpr hs)) 1 k hscale
  change (uniformFiniteLaw (Fin k)).probability
    (fun n => ¬mrtTypical univ
      (fun j:{j:ℕ // j∈(Icc 1 J:Finset ℕ)} => V j) (1+n.val)) ≤ _ at hp
  have hp' : (uniformFiniteLaw (Fin k)).probability
      (fun n => ¬mrtTypical (Icc 1 J) V (1+n.val)) ≤ C*(Real.log P/Real.log Q) := by
    simpa only [heq,mul_div_assoc] using hp
  have hcount : (((Icc 1 k).filter (fun n => ¬mrtTypical (Icc 1 J) V n)).card:ℝ) ≤
      C*(Real.log P/Real.log Q)*k := by
    rw [mrt_typical_prefix_count]
    nlinarith [mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg k : (0:ℝ)≤k)]
  rw [← halasz_typical_twist]
  exact (mrt_typical_prefix_difference (Icc 1 J) V (halaszTwistedFunction F τ)
    (halasz_twisted_oneBounded F hF τ) 0 k).trans hcount

end TwoPointCorrelations

end OAI
end U51_7

section U51_8
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

lemma halasz_short_square_integrable (F : ℕ → ℂ) {N H : ℕ} (hHN : H ≤ N) :
    IntervalIntegrable (fun x => ‖shortExponentialSum F H 0 x‖^2)
      volume (N:ℝ) (2*N) := by
  have hh := mrt_interval_sum_sq_intervalIntegrable (Finset.Ioc N (4*N)) F
    (x := id) (h := fun _ => (H:ℝ)) measurable_id measurable_const (N:ℝ) (2*N)
  apply hh.congr
  intro x hx
  rw [uIoc_of_le (by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)] : (N:ℝ) ≤ 2*N)] at hx
  have he := mrt_finite_window_eq_short_sum F hHN ⟨hx.1.le, hx.2⟩ 0
  simpa only [Function.id_def, additiveCharacter, mul_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, mul_one] using congrArg (fun z : ℂ => ‖z‖^2) he

theorem halasz_short_transfer {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N H : ℕ} (hH : 0 < H) (hHN : H ≤ N)
    {δ ε : ℝ}
    (hδ : ∀ k ∈ ({N, 2*N} : Finset ℕ),
      (((Finset.Ioc k (2*k)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / k ≤ δ)
    (htyp : (∫ x in (N:ℝ)..(2*N),
        ‖shortExponentialSum (mrtTypicalCoefficient J P F) H 0 x‖^2) /
          ((N:ℝ)*(H:ℝ)^2) ≤ ε) :
    (∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum F H 0 x‖^2) /
      ((N:ℝ)*(H:ℝ)^2) ≤
        2*ε + (279936/(2*Real.pi))*(448*Real.exp 1*δ) := by
  let G := mrtTypicalCoefficient J P F
  have hI := halasz_short_square_integrable F hHN
  have hJ := halasz_short_square_integrable G hHN
  have hD := halasz_short_square_integrable (fun n => F n-G n) hHN
  simp_rw [halasz_short_sum_sub] at hD
  have hm := intervalIntegral.integral_mono_on (μ := volume)
    (by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)] : (N:ℝ) ≤ 2*N) hI
    ((hD.const_mul 2).add (hJ.const_mul 2)) (fun x _ => by
      have he := norm_add_le
        (shortExponentialSum F H 0 x - shortExponentialSum G H 0 x)
        (shortExponentialSum G H 0 x)
      rw [sub_add_cancel] at he
      nlinarith [sq_nonneg (‖shortExponentialSum F H 0 x - shortExponentialSum G H 0 x‖ -
        ‖shortExponentialSum G H 0 x‖), norm_nonneg (shortExponentialSum F H 0 x)])
  rw [intervalIntegral.integral_add (hD.const_mul 2) (hJ.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  have hn := div_le_div_of_nonneg_right hm
    (show 0 ≤ (N:ℝ)*(H:ℝ)^2 by positivity)
  have herr := halasz_typical_short_error J P F hF hH hHN hδ
  calc
    _ ≤ 2*((∫ x in (N:ℝ)..(2*N),
          ‖shortExponentialSum F H 0 x-shortExponentialSum G H 0 x‖^2) /
          ((N:ℝ)*(H:ℝ)^2)) +
        2*((∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum G H 0 x‖^2) /
          ((N:ℝ)*(H:ℝ)^2)) := by convert hn using 1; ring
    _ ≤ 2*((139968/(2*Real.pi))*(448*Real.exp 1*δ)) + 2*ε := add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num))
        (mul_le_mul_of_nonneg_left htyp (by norm_num))
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U51_8

section U51_9
namespace OAI

namespace TwoPointCorrelations

lemma mrt_log_log_band_upper (Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hQ : 1 ≤ Real.log Q) :
    Real.log (Real.log (mrtBandUpper Q j)) + 1 ≤
      8 * (j : ℝ) ^ 2 * (Real.log (Real.log Q) + 1) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hq0 : 0 < Real.log Q := by linarith
  have hl0 : 0 ≤ Real.log (Real.log Q) := Real.log_nonneg hQ
  have hlj : Real.log (j : ℝ) ≤ j :=
    (Real.log_le_sub_one_of_pos hj0).trans (by linarith)
  have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hlj
    (show 0 ≤ 4 * (j : ℝ) + 2 by positivity)
  have hq := mul_le_mul_of_nonneg_right hj2 hl0
  simp only [mrtBandUpper, Real.log_exp]
  rw [Real.log_mul (pow_ne_zero _ hj0.ne') (pow_ne_zero _ hq0.ne'),
    Real.log_pow, Real.log_pow]
  push_cast
  nlinarith

lemma mrt_log_band_lower_fourth (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) :
    (j : ℝ) ^ 4 * Real.log P ≤ Real.log (mrtBandLower P Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (j : ℝ) ^ 4 ≤ (j : ℝ) ^ (4 * j) :=
    pow_le_pow_right₀ hj1 (by omega)
  have hq : 1 ≤ Real.log Q ^ (j - 1) := one_le_pow₀ hQ
  simp only [mrtBandLower, Real.log_exp]
  apply mul_le_mul_of_nonneg_right _ hP
  exact hp.trans (le_mul_of_one_le_right (by positivity) hq)

lemma mrt_band_adjacent_log_product (P Q : ℝ) (j : ℕ)
    (hP : 0 ≤ Real.log P) (hQ : 0 ≤ Real.log Q) :
    ((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) * Real.log P ≤
      Real.log (mrtBandLower P Q (j + 1)) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hp : (j : ℝ) ^ (4 * j + 2) ≤ ((j : ℝ) + 1) ^ (4 * j + 2) :=
    pow_le_pow_left₀ hj0 (by linarith) _
  have he : ((j : ℝ) + 1) ^ 2 * (j : ℝ) ^ (4 * j + 2) ≤
      ((j : ℝ) + 1) ^ (4 * (j + 1)) := by
    calc
      _ ≤ ((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ (4 * j + 2) :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (pow_nonneg hQ j)) hP
  simpa only [mrtBandUpper, mrtBandLower, Real.log_exp,
    Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_assoc] using hh

theorem mrt_band_factorial_separation {η P Q : ℝ} (hη : 0 ≤ η)
    (j : ℕ) (hj : 1 ≤ j) (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 4096 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P) :
    32 * ((j : ℝ) + 1) ^ 2 *
        (Real.log (Real.log (mrtBandUpper Q (j + 1))) + 1) ≤
      η * Real.log (mrtBandLower P Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl : 0 ≤ Real.log (Real.log Q) + 1 := by
    linarith [Real.log_nonneg hQ]
  have hu := mrt_log_log_band_upper Q (j + 1) (by omega) hQ
  simp only [Nat.cast_add, Nat.cast_one] at hu
  have hp : ((j : ℝ) + 1) ^ 4 ≤ 16 * (j : ℝ) ^ 4 := by
    calc
      _ ≤ (2 * (j : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  calc
    _ ≤ 32 * ((j : ℝ) + 1) ^ 2 *
        (8 * ((j : ℝ) + 1) ^ 2 * (Real.log (Real.log Q) + 1)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 256 * ((j : ℝ) + 1) ^ 4 * (Real.log (Real.log Q) + 1) := by ring
    _ ≤ 4096 * (j : ℝ) ^ 4 * (Real.log (Real.log Q) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right hp hl]
    _ = (j : ℝ) ^ 4 * (4096 * (Real.log (Real.log Q) + 1)) := by ring
    _ ≤ (j : ℝ) ^ 4 * (η * Real.log P) :=
      mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = η * ((j : ℝ) ^ 4 * Real.log P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mrt_log_band_lower_fourth P Q j hj hP hQ) hη

theorem mrt_band_support_separation {η P Q : ℝ} (hη : 0 ≤ η)
    (j : ℕ) (hj : 1 ≤ j) (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 16 ≤ η * Real.log P) :
    8 * ((j : ℝ) + 1) ^ 2 * (Real.log (mrtBandUpper Q j) + Real.log 2) ≤
      η * Real.log (mrtBandLower P Q (j + 1)) := by
  have hy : 1 ≤ Real.log (mrtBandUpper Q j) := by
    have hh := mrt_band_index_le_log_upper Q j hj hQ
    exact (show (1 : ℝ) ≤ j by exact_mod_cast hj).trans hh
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ ((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) by positivity)
  calc
    _ ≤ 16 * ((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) := by
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤
        Real.log (mrtBandUpper Q j) by linarith)
        (show 0 ≤ 8 * ((j : ℝ) + 1) ^ 2 by positivity)]
    _ ≤ η * (((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) * Real.log P) := by
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mrt_band_adjacent_log_product P Q j hP (by linarith)) hη

end TwoPointCorrelations

end OAI
end U51_9

section U51_10
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Complex
open scoped ComplexConjugate

lemma halasz_log_phase_neg (u v x : ℝ) :
    halaszLogPhase (-u) (-v) x = conj (halaszLogPhase u v x) := by
  unfold halaszLogPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_sub, conj_ofReal, conj_I, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg]
  ring

lemma halasz_log_affine_integral_neg (u v m c a b : ℝ) :
    (∫ x in a..b, ((m*x+c:ℝ):ℂ)*halaszLogPhase (-u) (-v) x) =
      conj (∫ x in a..b, ((m*x+c:ℝ):ℂ)*halaszLogPhase u v x) := by
  simp_rw [halasz_log_phase_neg]
  have he (x : ℝ) : ((m*x+c:ℝ):ℂ)*conj (halaszLogPhase u v x) =
      conj (((m*x+c:ℝ):ℂ)*halaszLogPhase u v x) := by simp
  simp_rw [he]
  unfold intervalIntegral
  rw [integral_conj, integral_conj, map_sub]

lemma halasz_triangle_integral_neg (N u v : ℝ) :
    halaszTriangleIntegral N (-u) (-v) = conj (halaszTriangleIntegral N u v) := by
  unfold halaszTriangleIntegral
  simp only [sub_eq_add_neg]
  rw [halasz_log_affine_integral_neg, halasz_log_affine_integral_neg, map_add]

lemma halasz_triangle_stationary_abs (N u v : ℝ) (hN : 0 < N) (hu : u ≠ 0) :
    ‖halaszTriangleIntegral N u v‖ ≤ 110*N/Real.sqrt |u| := by
  rcases lt_or_gt_of_ne hu with hn | hp
  · have hh := halasz_triangle_stationary N (-u) (-v) hN (neg_pos.mpr hn)
    rw [halasz_triangle_integral_neg, norm_conj, ← abs_of_neg hn] at hh
    exact hh
  · simpa only [abs_of_pos hp] using halasz_triangle_stationary N u v hN hp

end TwoPointCorrelations

end OAI
end U51_10

section U51_11
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical ComplexConjugate

lemma halasz_loglog_power_cutoff (N X : ℕ) (hN : 2 ≤ N) (hX2 : 2 ≤ X) (hX : X ≤ N ^ 3) :
    Real.log (Real.log X) ≤ Real.log (Real.log N) + Real.log 3 := by
  have hX1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hLN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hh := Real.log_le_log (zero_lt_one.trans hX1)
    (show (X : ℝ) ≤ (N : ℝ) ^ 3 by exact_mod_cast hX)
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hh' := Real.log_le_log (Real.log_pos hX1) hh
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hLN.ne'] at hh'
  linarith

theorem halasz_near_prefix_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ 2 * X → X ≤ N ^ 3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) X ≤
        Real.log (Real.log X) / 10 →
      ∀ u : ℝ, |u| ≤ (Real.log N) ^ (1 / (16 : ℝ)) →
      ∀ k ∈ Icc N (2 * N),
      ‖halaszPhaseMean (halaszTwistedFunction F t) u k -
        (halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I)) *
          halaszPhaseMean (halaszTwistedFunction F t) 0 k‖ ≤
        (36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8) *
          (Real.log N) ^ (-1 / (16 : ℝ)) * k := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp halasz_near_renormalization
  obtain ⟨B, hB, hcut⟩ := halasz_distance_cutoff_loss
  have hLL : ∀ᶠ N : ℕ in atTop, 4 * Real.log 3 + 40 * B ≤ Real.log (Real.log (N : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (eventually_ge_atTop (4 * Real.log 3 + 40 * B))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 4, hLL] with N hNK hN2 hLLN
  intro X hNX hXN F hF1 hFm hFb t hD u hu k hk
  have hNk := (mem_Icc.mp hk).1
  have hX2 : 2 ≤ X := by omega
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hLNk : Real.log (N : ℝ) ≤ Real.log k := Real.log_le_log hN0 (by exact_mod_cast hNk)
  have hLLNk : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log k) :=
    Real.log_le_log hLN hLNk
  have hLLX := halasz_loglog_power_cutoff N X (by omega) hX2 hXN
  have hDk : squaredDistance F (mrtArchimedeanTwist t) k ≤ Real.log (Real.log k) / 8 := by
    have hupp : squaredDistance F (mrtArchimedeanTwist t) k ≤
        squaredDistance F (mrtArchimedeanTwist t) X + B := by
      by_cases hkX : k ≤ X
      · have hm := halasz_distance_monotone F hFb t hkX
        linarith
      · have hXk : X ≤ k := by omega
        have hkc : k ≤ X ^ 3 := by
          have hsq : 4 ≤ X ^ 2 := by nlinarith
          calc
            k ≤ 2 * N := (mem_Icc.mp hk).2
            _ ≤ 4 * X := by omega
            _ ≤ X * X ^ 2 := by nlinarith
            _ = X ^ 3 := by ring
        exact hcut F hFb X k hX2 hXk hkc t
    linarith
  have huk : |u| ≤ (Real.log k) ^ (1 / (16 : ℝ)) := hu.trans
    (Real.rpow_le_rpow hLN.le hLNk (by norm_num))
  have hh := hK k (hNK.trans hNk) F hF1 hFm hFb ∅ (by simp) (by simp) t hDk u huk
  have he : mrtMissingCoefficient F ∅ = F := by
    funext n
    simp [mrtMissingCoefficient, mrtPrimeMask, mrtPrimeAvoids]
  rw [he] at hh
  apply hh.trans
  have hr := Real.rpow_le_rpow_of_nonpos hLN hLNk (by norm_num : (-1 / (16 : ℝ)) ≤ 0)
  have hc : 0 ≤ 36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8 := by
    unfold halaszPrimePowerLogConstant
    positivity
  calc
    _ ≤ (36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8) * k *
        (Real.log N) ^ (-1 / (16 : ℝ)) := by gcongr
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U51_11

section U51_12
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem halasz_typical_centered_prefix : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, X ≤ N^3 →
      ∀ F : ℕ → ℂ, F 1=1 →
      (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ t T M : ℝ, 0 ≤ M → |t|+Real.log (2*N:ℕ)^8 ≤ T →
      (∀ u : ℝ, |u| ≤ T → M ≤ squaredDistance F (mrtArchimedeanTwist u) X) →
      ∀ {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, ∀ p ∈ P j, p.Prime) → Set.PairwiseDisjoint (J : Set ι) P →
      (∀ j ∈ J, ∀ p ∈ P j, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean (halaszTwistedFunction (mrtTypicalCoefficient J P F) t) 0 k‖  ≤
        C*(Real.exp (-2*M/5)+(Real.log N)^(-1/4:ℝ))*k := by
  obtain ⟨C₀,X₀,hC₀,hmean⟩ := halasz_typical_mean_value
  obtain ⟨K,hK,hcut⟩ := halasz_distance_cutoff_loss
  let C := C₀*(10*Real.exp (2*K/5)+1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  obtain ⟨N₀,hscale⟩ := eventually_atTop.mp halasz_typical_cutoff_scale
  have hx : ∀ᶠ N : ℕ in atTop, X₀ ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X₀)
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop 2,hx,hl]
    with N hNN hN2 hXN hLN
  intro X hX F hF1 hFm hFb t T M _hM hT hdist ι J P hP hdis hupper k hk
  have hNk := (mem_Icc.mp hk).1
  have hk2 : 2 ≤ k := hN2.trans hNk
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlogk : Real.log (N:ℝ) ≤ Real.log (k:ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hNk)
  have hlk : 0 < Real.log (k:ℝ) := by linarith
  obtain ⟨hR,hRlo,hRhi,herr⟩ := hscale k (hNN.trans hNk)
  let G := halaszTwistedFunction F t
  let M' := max 0 (M-K)
  have hPk : ∀ j ∈ J, P j ⊆ primesUpTo k := by
    intro j hj p hp
    have hu := (hupper j hj p hp).trans
      (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogk))
    have hpN : (p:ℝ) ≤ k := hu.trans (hRhi.trans (by linarith))
    exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast (show (p:ℝ) < (k:ℝ)+1 by linarith)),hP j hj p hp⟩
  have hd : ∀ u ∈ Set.Icc (-(Real.log (k:ℝ)^8)) (Real.log (k:ℝ)^8),
      M' ≤ squaredDistance G (mrtArchimedeanTwist u) k := by
    intro u hu
    rw [halasz_twisted_distance]
    apply max_le
    · exact halasz_distance_nonneg F hFb k (t+u)
    · have hloghi : Real.log (k:ℝ) ≤ Real.log (2*N:ℕ) :=
        Real.log_le_log hk0 (by exact_mod_cast (mem_Icc.mp hk).2)
      have hheight : |t+u| ≤ T := calc
        |t+u| ≤ |t|+|u| := abs_add_le _ _
        _  ≤  |t|+Real.log (k:ℝ)^8 := add_le_add le_rfl (abs_le.mpr hu)
        _  ≤  |t|+Real.log (2*N:ℕ)^8 := by gcongr
        _  ≤  T := hT
      have hb := hdist (t+u) hheight
      by_cases hkX : k ≤ X
      · have hc := hcut F hFb k X hk2 hkX (hX.trans (by gcongr)) (t+u)
        linarith
      · have hc := halasz_distance_monotone F hFb (t+u) (by omega : X ≤ k)
        linarith
  have hh := hmean k (hXN.trans (by exact_mod_cast hNk)) G
    (halasz_twisted_one F hF1 t) (halasz_twisted_mul F hFm t)
    (halasz_twisted_oneBounded F hFb t) J P hPk hdis
    (Real.exp (Real.sqrt (Real.log (k:ℝ)))) hR hRlo hRhi
    (fun j hj p hp => (hupper j hj p hp).trans
      (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogk))) M' (le_max_left _ _) hd
  have hdec : (M'+1)*Real.exp (-M'/2) ≤
      10*Real.exp (2*K/5)*Real.exp (-2*M/5) := by
    apply (halasz_typical_decay (le_max_left 0 (M-K))).trans
    calc
      10*Real.exp (-2*M'/5) ≤ 10*Real.exp (-2*(M-K)/5) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have := le_max_right 0 (M-K)
        dsimp [M']
        linarith
      _ = _ := by
        rw [show -2*(M-K)/5 = 2*K/5 + (-2*M/5) by ring,Real.exp_add]
        ring
  have hpow : (Real.log (k:ℝ))^(-1/4:ℝ) ≤ (Real.log N)^(-1/4:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hlogk (by norm_num)
  have hfinal : C₀*((M'+1)*Real.exp (-M'/2)+
      (1+Real.log (Real.exp (Real.sqrt (Real.log (k:ℝ)))))*Real.log (Real.log k)/Real.log k)  ≤
      C*(Real.exp (-2*M/5)+(Real.log N)^(-1/4:ℝ)) := by
    have he : 0 ≤ Real.exp (-2*M/5) := (Real.exp_pos _).le
    have hp : 0 ≤ (Real.log N)^(-1/4:ℝ) := Real.rpow_nonneg (by linarith) _
    have hc : 0 ≤ 10*Real.exp (2*K/5) := by positivity
    calc
      _ ≤ C₀*(10*Real.exp (2*K/5)*Real.exp (-2*M/5)+(Real.log N)^(-1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hdec (herr.trans hpow)) hC₀.le
      _ ≤ C₀*((10*Real.exp (2*K/5)+1)*(Real.exp (-2*M/5)+(Real.log N)^(-1/4:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hC₀.le
        nlinarith [mul_nonneg hc hp]
      _ = _ := by dsimp [C]; ring
  have heq : halaszPhaseMean (halaszTwistedFunction (mrtTypicalCoefficient J P F) t) 0 k =
      ∑ n ∈ Icc 1 k, mrtTypicalCoefficient J P G n := by
    rw [halasz_typical_twist]
    simp [halaszPhaseMean,halaszPowerPhase]
  rw [heq]
  apply hh.trans
  calc
    _ = (C₀*((M'+1)*Real.exp (-M'/2)+
      (1+Real.log (Real.exp (Real.sqrt (Real.log (k:ℝ)))))*Real.log (Real.log k)/Real.log k))*k := by ring
    _  ≤  _ := mul_le_mul_of_nonneg_right hfinal hk0.le

end TwoPointCorrelations

end OAI
end U51_12

section U51_13
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma halasz_short_integral_cells (F : ℕ → ℂ) (A N H : ℕ) (α : ℝ) :
    (∫ x in (A:ℝ)..(A+N:ℕ), ‖shortExponentialSum F H α x‖) =
      ∑ v ∈ range N, ‖shortExponentialSum F H α (A+v:ℕ)‖ := by
  symm
  calc
    _ = ∑ v ∈ range N, ∫ x in (A+v:ℕ)..(A+v+1:ℕ),
        ‖shortExponentialSum F H α x‖ := by
      apply sum_congr rfl
      intro v _
      simpa only [Nat.cast_add, Nat.cast_one] using
        (integral_shortExponentialSum_unit F H α (A+v)).symm
    _ = _ := by
      simpa only [Nat.add_zero, Nat.add_assoc] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun n : ℕ => ((A+n:ℕ):ℝ)) (n := N)
          (fun v _ => by simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one, add_assoc] using
            shortExponentialSum_unit_integrable F H α (A+v)))

lemma halasz_window_shift (F : ℕ → ℂ) (A H v : ℕ) (α : ℝ) :
    shortWindowSum (fun n => F (A+n)) H α v = shortWindowSum F H α (A+v) := by
  simp only [shortWindowSum, Nat.add_assoc]

lemma halasz_translated_bad_count {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (A N : ℕ) [NeZero N] :
    (∑ n ∈ range N, if ¬mrtTypical J P (A+n+1) then (1:ℝ) else 0) =
      (N:ℝ) * (uniformFiniteLaw (Fin N)).probability
        (fun n => ¬mrtTypical J P (A+1+n.val)) := by
  unfold FiniteLaw.probability FiniteLaw.average uniformFiniteLaw
  dsimp only
  rw [← mul_sum, Fintype.card_fin, ← mul_assoc]
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [mul_one_div_cancel hN, one_mul]
  symm
  apply sum_bij (fun n _ => n.val)
  · intro n _
    exact mem_range.mpr n.isLt
  · intro n _ m _ he
    exact Fin.ext he
  · intro n hn
    exact ⟨⟨n, mem_range.mp hn⟩, mem_univ _, rfl⟩
  · intro n _
    simp only [Nat.add_right_comm A 1 n.val]

theorem halasz_typical_short_L1 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    (A N H : ℕ) [NeZero (N+H)] (α δ : ℝ)
    (hδ : (uniformFiniteLaw (Fin (N+H))).probability
      (fun n => ¬mrtTypical J P (A+1+n.val)) ≤ δ) :
    (∫ x in (A:ℝ)..(A+N:ℕ), ‖shortExponentialSum F H α x‖) ≤
      (∫ x in (A:ℝ)..(A+N:ℕ),
        ‖shortExponentialSum (mrtTypicalCoefficient J P F) H α x‖) +
        (H:ℝ)*(N+H)*δ := by
  let G := mrtTypicalCoefficient J P F
  have herr := window_error_from_density (fun n => F (A+n)) (fun n => G (A+n))
    (fun n => if ¬mrtTypical J P (A+n) then (1:ℝ) else 0)
    (fun _ => by split_ifs <;> positivity)
    (fun n hn => minor_arc_typical_pointwise_error J P F hF (by omega)) H N α
  simp only [halasz_window_shift] at herr
  have hcount := halasz_translated_bad_count J P A (N+H)
  simp only [Nat.add_assoc] at hcount
  rw [hcount] at herr
  have herr' : (∑ v ∈ range N,
      ‖shortWindowSum F H α (A+v)-shortWindowSum G H α (A+v)‖) ≤
      (H:ℝ)*(N+H)*δ := by
    apply herr.trans
    have hs := mul_le_mul_of_nonneg_left hδ
      (show 0 ≤ (H:ℝ)*(N+H) by positivity)
    simpa only [mul_assoc, Nat.cast_add, Nat.add_assoc] using hs
  rw [halasz_short_integral_cells, halasz_short_integral_cells]
  simp_rw [norm_shortExponentialSum_eq_window]
  calc
    _ ≤ ∑ v ∈ range N, (‖shortWindowSum G H α (A+v)‖ +
        ‖shortWindowSum F H α (A+v)-shortWindowSum G H α (A+v)‖) := by
      apply sum_le_sum
      intro v _
      have hh := norm_add_le (shortWindowSum G H α (A+v))
        (shortWindowSum F H α (A+v)-shortWindowSum G H α (A+v))
      rw [add_sub_cancel] at hh
      exact hh
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add le_rfl herr'

end TwoPointCorrelations

end OAI
end U51_13

section U51_14
namespace OAI

namespace TwoPointCorrelations

theorem mrt_actual_band_mixed_bound {η P Q Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hYlo : Real.exp (-1) * mrtBandLower P Q (j + 1) ≤ Y)
    (hYhi : Y ≤ mrtBandUpper Q (j + 1))
    (hulo : Real.exp (-1) * mrtBandLower P Q (j + 2) ≤ u)
    (huhi : u ≤ mrtBandUpper Q (j + 2)) (hτ : 0 ≤ τ) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((mrtAmplificationOrder ⌈Y⌉₊ u).factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
          (2 * mrtAmplificationOrder ⌈Y⌉₊ u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hP0 : 0 ≤ Real.log P := by linarith
  have hbase (k : ℕ) (hk : 1 ≤ k) :
      2 ≤ Real.log (mrtBandLower P Q k) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hh := mrt_log_band_lower_fourth P Q k hk hP0 hQ
    have hp : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
    have hp2 : (2 : ℝ) ≤ (k : ℝ) ^ 4 * Real.log P := by
      have hmul := mul_le_mul hp hP (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
      norm_num at hmul
      exact hmul
    exact hp2.trans hh
  have hY0 : 0 < Y := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hYlo
  have hu0 : 0 < u := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hulo
  have hlogYlo : Real.log (mrtBandLower P Q (j + 1)) - 1 ≤ Real.log Y := by
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hYlo
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp] at hh
    change -1 + Real.log (mrtBandLower P Q (j + 1)) ≤ Real.log Y at hh
    linarith
  have hlogulo : Real.log (mrtBandLower P Q (j + 2)) - 1 ≤ Real.log u := by
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hulo
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp] at hh
    change -1 + Real.log (mrtBandLower P Q (j + 2)) ≤ Real.log u at hh
    linarith
  have hybase := hbase (j + 1) (by omega)
  have hubase := hbase (j + 2) (by omega)
  have hlogY : 1 ≤ Real.log Y := by linarith
  have hlogu : 1 ≤ Real.log u := by linarith
  have hYhalf : Real.log (mrtBandLower P Q (j + 1)) / 2 ≤ Real.log Y := by linarith
  have huhalf : Real.log (mrtBandLower P Q (j + 2)) / 2 ≤ Real.log u := by linarith
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).mp (by linarith)
  have hlogYhi : Real.log Y ≤ Real.log (mrtBandUpper Q (j + 1)) :=
    Real.log_le_log hY0 hYhi
  have hloguhi : Real.log u ≤ Real.log (mrtBandUpper Q (j + 2)) :=
    Real.log_le_log hu0 huhi
  have hhalfBudget : 4096 * (Real.log (Real.log Q) + 1) ≤ (η / 2) * Real.log P := by
    linarith
  have hsep0 := mrt_band_factorial_separation (show 0 ≤ η / 2 by positivity)
    (j + 1) (by omega) hP0 hQ hhalfBudget
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_assoc, show 1 + 1 = 2 by decide] at hsep0
  have hsep : 32 * ((j : ℝ) + 2) ^ 2 * (Real.log (Real.log u) + 1) ≤
      η * Real.log Y := by
    calc
      _ ≤ 32 * ((j : ℝ) + 2) ^ 2 *
          (Real.log (Real.log (mrtBandUpper Q (j + 2))) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (Real.log_le_log (by linarith) hloguhi) le_rfl
      _ ≤ (η / 2) * Real.log (mrtBandLower P Q (j + 1)) := by
        convert hsep0 using 1
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hYhalf hη]
  have h16 : 16 ≤ (η / 2) * Real.log P := by
    have hl := Real.log_nonneg hQ
    linarith
  have hsize0 := mrt_band_support_separation (show 0 ≤ η / 2 by positivity)
    (j + 1) (by omega) hP0 hQ h16
  simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 by decide,
    Nat.cast_add, Nat.cast_one] at hsize0
  have hsize : 8 * ((j : ℝ) + 2) ^ 2 * (Real.log Y + Real.log 2) ≤
      η * Real.log u := by
    calc
      _ ≤ 8 * ((j : ℝ) + 2) ^ 2 *
          (Real.log (mrtBandUpper Q (j + 1)) + Real.log 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hlogYhi le_rfl) (by positivity)
      _ ≤ (η / 2) * Real.log (mrtBandLower P Q (j + 2)) := by
        convert hsize0 using 1
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left huhalf hη]
  have hc := mrt_real_prime_bin_ceil hY1
  have hYu : Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log u := by
    have hmult : 1 ≤ 8 * ((j : ℝ) + 2) ^ 2 := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [sq_nonneg (j : ℝ)]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hh := le_mul_of_one_le_left
      (show 0 ≤ Real.log Y + Real.log 2 by linarith) hmult
    have he : η * Real.log u ≤ Real.log u :=
      mul_le_of_le_one_left (by linarith) (by linarith)
    exact hc.2.2.2.trans (hh.trans (hsize.trans he))
  exact mrt_mixed_real_bin_separation hη hη' j hY1 hlogY hYu hu0 hτ hsep hsize

end TwoPointCorrelations

end OAI
end U51_14

section U51_15
namespace OAI

namespace TwoPointCorrelations

lemma mrt_log_later_band_lower (P Q : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) :
    (k : ℝ) ^ 8 * Real.log Q * Real.log P ≤
      Real.log (mrtBandLower P Q k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hpow : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ (4 * k) :=
    pow_le_pow_right₀ hk1 (by omega)
  have hq : Real.log Q ≤ Real.log Q ^ (k - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ k - 1 by omega)
  simp only [mrtBandLower, Real.log_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hpow hq (by linarith) (by positivity)) hP

theorem mrt_later_band_exponential_budget {η P Q : ℝ} (hη : 0 ≤ η)
    (k : ℕ) (hk : 2 ≤ k) (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 ≤ η * Real.log Q) :
    2048 * (k : ℝ) ^ 6 * Real.log P ≤
      η * Real.log (mrtBandLower P Q k) / (4 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 := mul_le_mul_of_nonneg_left (mrt_log_later_band_lower P Q k hk hP hQ) hη
  have h2 := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ (k : ℝ) ^ 8 * Real.log P by positivity)
  apply (le_div_iff₀ (by positivity : 0 < 4 * (k : ℝ) ^ 2)).mpr
  have he : (2048 * (k : ℝ) ^ 6 * Real.log P) * (4 * (k : ℝ) ^ 2) =
      8192 * (k : ℝ) ^ 8 * Real.log P := by ring
  rw [he]
  nlinarith

end TwoPointCorrelations

end OAI
end U51_15

section U51_16
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_band_upper_log_mono {Q : ℝ} (hQ : 1 ≤ Real.log Q)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Real.log (mrtBandUpper Q i) ≤ Real.log (mrtBandUpper Q j) := by
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hi.trans hij
  have hbase : (i:ℝ)^(4*i+2) ≤ (j:ℝ)^(4*j+2) :=
    (pow_le_pow_left₀ hi0 (Nat.cast_le.mpr hij) _).trans
      (pow_le_pow_right₀ hj1 (by omega))
  simp only [mrtBandUpper,Real.log_exp]
  exact mul_le_mul hbase (pow_le_pow_right₀ hQ hij)
    (by positivity) (by positivity)

theorem mrt_maximal_band_exists {Q B : ℝ} (hQ : 1 ≤ Real.log Q)
    (hB : Real.log Q ≤ B) :
    ∃ J : ℕ, 1 ≤ J ∧ Real.log (mrtBandUpper Q J) ≤ B ∧
      B < Real.log (mrtBandUpper Q (J+1)) ∧
      ∀ j ∈ Icc 1 J, Real.log (mrtBandUpper Q j) ≤ B := by
  have hB0 : 0 ≤ B := by linarith
  let S := (Icc 1 ⌊B⌋₊).filter (fun j => Real.log (mrtBandUpper Q j) ≤ B)
  have h1 : 1 ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨le_rfl,?_⟩,?_⟩
    · exact Nat.le_floor (by simpa using (show (1:ℝ) ≤ B by linarith))
    · simpa [mrtBandUpper] using hB
  let J := S.max' ⟨1,h1⟩
  have hJmem : J ∈ S := max'_mem S ⟨1,h1⟩
  have hJ : 1 ≤ J := (mem_Icc.mp (mem_filter.mp hJmem).1).1
  have hJB : Real.log (mrtBandUpper Q J) ≤ B := (mem_filter.mp hJmem).2
  refine ⟨J,hJ,hJB,?_,fun j hj =>
    (mrt_band_upper_log_mono hQ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).trans hJB⟩
  by_contra hh
  have hnext : Real.log (mrtBandUpper Q (J+1)) ≤ B := le_of_not_gt hh
  have hnextB : J+1 ≤ ⌊B⌋₊ := Nat.le_floor
    ((mrt_band_index_le_log_upper Q (J+1) (by omega) hQ).trans hnext)
  have hnextmem : J+1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hnextB⟩,hnext⟩
  have hh' : J+1 ≤ J := le_max' S (J+1) hnextmem
  omega

lemma mrt_next_band_log_le_lower_cube {P Q : ℝ}
    (hP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) {j : ℕ} (hj : 2 ≤ j) :
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.log (mrtBandLower P Q j)^3 := by
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hindex : ((j+1:ℕ):ℝ)^(4*(j+1)+2) ≤ (j:ℝ)^(12*j) := by
    by_cases htwo : j=2
    · subst j
      norm_num
    have hj3 : 3 ≤ j := by omega
    have hj3R : (3:ℝ) ≤ j := by exact_mod_cast hj3
    have hsq : ((j+1:ℕ):ℝ) ≤ (j:ℝ)^2 := by push_cast; nlinarith
    calc
      _ ≤ ((j:ℝ)^2)^(4*(j+1)+2) := pow_le_pow_left₀ (by positivity) hsq _
      _ = (j:ℝ)^(2*(4*(j+1)+2)) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hj1 (by omega)
  have hq : Real.log Q^(j+1) ≤ Real.log Q^(3*(j-1)) :=
    pow_le_pow_right₀ hQ (by omega)
  have hp : (1:ℝ) ≤ Real.log P^3 := one_le_pow₀ hP
  have he1 : 4*j*3=12*j := by omega
  have he2 : (j-1)*3=3*(j-1) := by omega
  simp only [mrtBandUpper,mrtBandLower,Real.log_exp,mul_pow,← pow_mul,he1,he2]
  exact (mul_le_mul hindex hq (by positivity) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) hp)

theorem mrt_maximal_band_lower {P Q B K : ℝ}
    (hP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hB : Real.log Q ≤ B) (hK : K^3 ≤ B)
    (hfirst : K ≤ Real.log P ∨ Real.log (mrtBandUpper Q 2) ≤ B) :
    ∃ J : ℕ, 1 ≤ J ∧ K ≤ Real.log (mrtBandLower P Q J) ∧
      B < Real.log (mrtBandUpper Q (J+1)) ∧
      ∀ j ∈ Icc 1 J, Real.log (mrtBandUpper Q j) ≤ B := by
  obtain ⟨J,hJ,_,hnext,hall⟩ := mrt_maximal_band_exists hQ hB
  refine ⟨J,hJ,?_,hnext,hall⟩
  by_cases hJ1 : J=1
  · subst J
    rcases hfirst with hp | hu
    · simpa [mrtBandLower] using hp
    · norm_num only at hnext
      linarith
  · have hJ2 : 2 ≤ J := by omega
    apply le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0)
      (show 0 ≤ Real.log (mrtBandLower P Q J) by
        simp only [mrtBandLower,Real.log_exp]
        positivity)
    exact hK.trans (hnext.le.trans (mrt_next_band_log_le_lower_cube hP hQ hJ2))

end TwoPointCorrelations

end OAI
end U51_16

section U51_17
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

lemma halasz_triangle_boundary_bound (N u v lam : ℝ) (hN : 0 < N) (hlam : 0 < lam)
    (hs : ∀ x ∈ Set.Icc (N/2) (5*N/2), lam ≤ |halaszLogSlope u v x|) :
    ‖((2/N:ℝ):ℂ) *
      (2*halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2 -
        halaszLogPhase u v (N/2)/(halaszLogSlope u v (N/2):ℂ)^2 -
        halaszLogPhase u v (5*N/2)/(halaszLogSlope u v (5*N/2):ℂ)^2)‖ ≤
      8/(N*lam^2) := by
  have hp (x : ℝ) (hx : x ∈ Set.Icc (N/2) (5*N/2)) :
      ‖halaszLogPhase u v x/(halaszLogSlope u v x:ℂ)^2‖ ≤ 1/lam^2 := by
    simp only [norm_div, norm_pow, halasz_log_phase_norm, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hs x hx
  have hpa := hp (N/2) ⟨le_rfl, by linarith⟩
  have hpb := hp (3*N/2) ⟨by linarith, by linarith⟩
  have hpc := hp (5*N/2) ⟨by linarith, le_rfl⟩
  have he : 2*halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2 =
      2*(halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2) := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hN), he]
  have hb := norm_sub_le
    (2*(halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2) -
      halaszLogPhase u v (N/2)/(halaszLogSlope u v (N/2):ℂ)^2)
    (halaszLogPhase u v (5*N/2)/(halaszLogSlope u v (5*N/2):ℂ)^2)
  have hb' := norm_sub_le
    (2*(halaszLogPhase u v (3*N/2)/(halaszLogSlope u v (3*N/2):ℂ)^2))
    (halaszLogPhase u v (N/2)/(halaszLogSlope u v (N/2):ℂ)^2)
  rw [norm_mul] at hb'
  have htwo : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  rw [htwo] at hb'
  calc
    _ ≤ (2/N)*(4/lam^2) := by
      gcongr
      simp only [div_eq_mul_inv] at hb hb' hpa hpb hpc ⊢
      linarith
    _ = _ := by ring

lemma halasz_triangle_remainder_bound (N u v lam : ℝ) (hN : 0 < N) (hlam : 0 < lam)
    (hs : ∀ x ∈ Set.Icc (N/2) (5*N/2), lam ≤ |halaszLogSlope u v x|) :
    ‖(∫ x in N/2..3*N/2, (halaszLogAmplitude2Deriv u v (2/N) (-1) x:ℂ)*
        halaszLogPhase u v x) +
       ∫ x in 3*N/2..5*N/2, (halaszLogAmplitude2Deriv u v (-(2/N)) 5 x:ℂ)*
        halaszLogPhase u v x‖ ≤
      112*|u| /(N^2*lam^3) + 192*u^2/(N^3*lam^4) := by
  have h1 := halasz_log_remainder_integral u v (2/N) (-1) (N/2) (N/2) (3*N/2) lam 2
    (by positivity) le_rfl (by linarith) hlam
    (fun x hx => hs x ⟨hx.1, by linarith [hx.2]⟩) (by
      intro x hx
      apply abs_le.mpr
      have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
      constructor <;> nlinarith [hx.1,hx.2])
  have h2 := halasz_log_remainder_integral u v (-(2/N)) 5 (N/2) (3*N/2) (5*N/2) lam 2
    (by positivity) (by linarith) (by linarith) hlam
    (fun x hx => hs x ⟨by linarith [hx.1], hx.2⟩) (by
      intro x hx
      apply abs_le.mpr
      have he : (-(2/N)*x)*N = -2*x := by field_simp [hN.ne']
      constructor <;> nlinarith [hx.1,hx.2])
  have hpos : 0 < 2/N := by positivity
  rw [abs_of_pos hpos] at h1
  rw [abs_neg, abs_of_pos hpos] at h2
  have he :
      (3*(2/N)*|u| /((N/2)^2*lam^3) + 2*2*|u| /((N/2)^3*lam^3) +
        3*2*u^2/((N/2)^4*lam^4))*(3*N/2-N/2) +
      (3*(2/N)*|u| /((N/2)^2*lam^3) + 2*2*|u| /((N/2)^3*lam^3) +
        3*2*u^2/((N/2)^4*lam^4))*(5*N/2-3*N/2) =
      112*|u| /(N^2*lam^3) + 192*u^2/(N^3*lam^4) := by
    field_simp
    ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq he)

theorem halasz_triangle_nonstationary (N u v lam : ℝ) (hN : 0 < N) (hlam : 0 < lam)
    (hs : ∀ x ∈ Set.Icc (N/2) (5*N/2), lam ≤ |halaszLogSlope u v x|) :
    ‖halaszTriangleIntegral N u v‖ ≤ 8/(N*lam^2) +
      112*|u| /(N^2*lam^3) + 192*u^2/(N^3*lam^4) := by
  rw [halasz_triangle_double_integral N u v hN (by
    intro x hx
    exact abs_pos.mp (hlam.trans_le (hs x hx)))]
  exact (norm_sub_le _ _).trans (by
    have h1 := halasz_triangle_boundary_bound N u v lam hN hlam hs
    have h2 := halasz_triangle_remainder_bound N u v lam hN hlam hs
    linarith)

end TwoPointCorrelations

end OAI
end U51_17

section U51_18
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

lemma halasz_log_error_square (L : ℝ) (hL : 1 ≤ L) :
    (Real.log L / L) ^ 2 ≤ 2 * L ^ (-1 / (16 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hh := log_sq_le_two_mul L hL
  have hr : 1 / L ≤ L ^ (-1 / (16 : ℝ)) := by
    simpa only [Real.rpow_neg_one, one_div] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-1 : ℝ) ≤ -1 / 16)
  calc
    _ = Real.log L ^ 2 / L ^ 2 := div_pow _ _ _
    _ ≤ (2 * L) / L ^ 2 := div_le_div_of_nonneg_right hh (sq_nonneg L)
    _ = 2 * (1 / L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by norm_num)

theorem halasz_centered_typical_energy : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ 2 * X → X ≤ N ^ 3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (t T M : ℝ), 0 ≤ M → |t| + Real.log (2 * N : ℕ) ^ 8 ≤ T →
      (∀ v : ℝ, |v| ≤ T → M ≤ squaredDistance F (mrtArchimedeanTwist v) X) →
      squaredDistance F (mrtArchimedeanTwist t) X ≤ Real.log (Real.log X) / 10 →
      ∀ {ι : Type} (J : Finset ι) (P : ι → Finset ℕ),
      (∫ u in -((Real.log N) ^ (1 / (16 : ℝ)))..((Real.log N) ^ (1 / (16 : ℝ))),
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N (t + u)‖ ^ 2) ≤
        48 * Real.exp 1 *
          (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N +
        C * (Real.exp (-M) + (Real.log N) ^ (-1 / (16 : ℝ))) := by
  obtain ⟨C₀, hC₀, hcenter⟩ := halasz_centered_prefix
  let D : ℝ := 36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8
  let C : ℝ := 400 * Real.pi * C₀ ^ 2 + 200 * D ^ 2
  have hD : 0 < D := by dsimp [D, halaszPrimePowerLogConstant]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hL : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hcenter, halasz_near_prefix_uniform, hL, eventually_ge_atTop 2]
    with N hcenter hnear hLN hN2
  intro X hNX hXN F hF1 hFm hFb t T M hM hT hd hsmall ι J P
  let G := halaszTwistedFunction F t
  let L := Real.log (N : ℝ)
  let R := Real.log L / L
  let U := L ^ (1 / (16 : ℝ))
  let A := C₀ * (Real.exp (-M / 2) + R)
  let E := D * L ^ (-1 / (16 : ℝ))
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hR : 0 ≤ R := div_nonneg (Real.log_nonneg hLN) hL0.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hU : 0 < U := Real.rpow_pos_of_pos hL0 _
  have hUN : U ≤ (N : ℝ) := by
    calc
      U ≤ L := Real.rpow_le_self_of_one_le hLN (by norm_num)
      _ ≤ (N : ℝ) := by
        have hh := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) by exact_mod_cast (show 0 < N by omega))
        dsimp [L]
        linarith
  have hc : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean G 0 k‖ ≤ A * k :=
    hcenter X hNX hXN F hF1 hFm hFb t T M hM hT hd
  have hn : ∀ u ∈ Set.Icc (-U) U, ∀ k ∈ Icc N (2 * N),
      ‖halaszPhaseMean G u k -
        (halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean G 0 k‖ ≤ E * k := by
    intro u hu k hk
    exact hnear X hNX hXN F hF1 hFm hFb t hsmall u (abs_le.mpr hu) k hk
  have hh := halasz_typical_near_energy J P G (halasz_twisted_oneBounded F hFb t)
    (by omega : 0 < N) A E U hA hE hU hc hn
  have hpoly (u : ℝ) : mrtDyadicPolynomial (mrtTypicalCoefficient J P G) N u =
      mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N (t + u) := by
    dsimp [G]
    rw [halasz_typical_twist, halasz_twisted_dyadic]
  simp_rw [hpoly] at hh
  have hmain : 100 * Real.pi * A ^ 2 + 200 * U * E ^ 2 ≤
      C * (Real.exp (-M) + L ^ (-1 / (16 : ℝ))) := by
    have hexp : Real.exp (-M / 2) ^ 2 = Real.exp (-M) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hs := halasz_log_error_square L hLN
    have hsum : (Real.exp (-M / 2) + R) ^ 2 ≤
        2 * (Real.exp (-M) + 2 * L ^ (-1 / (16 : ℝ))) := by
      change (Real.exp (-M / 2) + Real.log L / L) ^ 2 ≤ _
      nlinarith [sq_nonneg (Real.exp (-M / 2) - Real.log L / L)]
    have he : U * E ^ 2 = D ^ 2 * L ^ (-1 / (16 : ℝ)) := by
      have hp : L ^ (1 / (16 : ℝ)) * L ^ (-1 / (16 : ℝ)) = 1 := by
        rw [← Real.rpow_add hL0]
        norm_num
      dsimp [U, E]
      calc
        _ = D ^ 2 * (L ^ (1 / (16 : ℝ)) * L ^ (-1 / (16 : ℝ))) * L ^ (-1 / (16 : ℝ)) := by ring
        _ = _ := by rw [hp]; ring
    rw [mul_assoc (200 : ℝ) U (E ^ 2), he]
    have hm := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ 100 * Real.pi * C₀ ^ 2 by positivity)
    dsimp [A, C]
    nlinarith [mul_nonneg (sq_nonneg D) (Real.exp_pos (-M)).le,
      mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg C₀)) (Real.exp_pos (-M)).le]
  apply hh.trans
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hratio : U / (N : ℝ) ≤ 1 := (div_le_one hNr).mpr hUN
  have hbad : 0 ≤ (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) := by positivity
  have hexc : 16 * Real.exp 1 * (U / N + 2) *
      (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N ≤
      48 * Real.exp 1 * (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N := by
    calc
      _ ≤ 16 * Real.exp 1 * 3 *
          (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N := by
        gcongr
        linarith
      _ = _ := by ring
  calc
    _ = 16 * Real.exp 1 * (U / N + 2) *
        (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N +
        (100 * Real.pi * A ^ 2 + 200 * U * E ^ 2) := by ring
    _ ≤ _ := add_le_add hexc hmain

end TwoPointCorrelations

end OAI
end U51_18

section U51_19
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma mrt_typical_phase_mean_expansion {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (t u : ℝ) (k : ℕ) :
    halaszPhaseMean (halaszTwistedFunction (mrtTypicalCoefficient J P F) t) u k =
      ∑ I ∈ J.powerset, (-1 : ℂ)^I.card *
        halaszPhaseMean (halaszTwistedFunction (mrtMissingCoefficient F (I.biUnion P)) t) u k := by
  unfold halaszPhaseMean halaszTwistedFunction
  simp_rw [mrtTypicalCoefficient_expansion, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  ring

lemma mrt_typical_phase_error {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (t u : ℝ) (k : ℕ) (E : ℝ)
    (hE : ∀ I ∈ J.powerset,
      ‖halaszPhaseMean (halaszTwistedFunction (mrtMissingCoefficient F (I.biUnion P)) t) u k -
        (halaszPowerPhase u k / (1 + (-u : ℂ)*Complex.I)) *
          halaszPhaseMean (halaszTwistedFunction (mrtMissingCoefficient F (I.biUnion P)) t) 0 k‖ ≤ E) :
    ‖halaszPhaseMean (halaszTwistedFunction (mrtTypicalCoefficient J P F) t) u k -
      (halaszPowerPhase u k / (1 + (-u : ℂ)*Complex.I)) *
        halaszPhaseMean (halaszTwistedFunction (mrtTypicalCoefficient J P F) t) 0 k‖ ≤
      (2 : ℝ)^J.card * E := by
  rw [mrt_typical_phase_mean_expansion, mrt_typical_phase_mean_expansion, mul_sum,
    ← sum_sub_distrib]
  calc
    _ ≤ ∑ I ∈ J.powerset, ‖(-1 : ℂ)^I.card *
        halaszPhaseMean (halaszTwistedFunction (mrtMissingCoefficient F (I.biUnion P)) t) u k -
      (halaszPowerPhase u k / (1 + (-u : ℂ)*Complex.I)) *
        ((-1 : ℂ)^I.card *
          halaszPhaseMean (halaszTwistedFunction (mrtMissingCoefficient F (I.biUnion P)) t) 0 k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ I ∈ J.powerset, E := by
      apply sum_le_sum
      intro I hI
      have he (a b c d : ℂ) : a*b-c*(a*d)=a*(b-c*d) := by ring
      rw [he, norm_mul, norm_pow]
      simpa only [norm_neg, norm_one, one_pow, one_mul] using hE I hI
    _ = _ := by simp [sum_const, nsmul_eq_mul, card_powerset]

theorem mrt_missing_near_prefix :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) (2*N) ≤
        Real.log (Real.log (2*N : ℕ))/10 →
      ∀ u : ℝ, |u| ≤ (Real.log N)^(1/(16:ℝ)) →
      ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean (halaszTwistedFunction (mrtMissingCoefficient F Q) t) u k -
        (halaszPowerPhase u k / (1 + (-u : ℂ)*Complex.I)) *
          halaszPhaseMean (halaszTwistedFunction (mrtMissingCoefficient F Q) t) 0 k‖ ≤
        (36*(halaszPrimePowerLogConstant+1)*Real.exp 8) *
          (Real.log N)^(-1/(16:ℝ)) * k := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp halasz_near_renormalization
  have hLL : ∀ᶠ N : ℕ in atTop, 4*Real.log 3 ≤ Real.log (Real.log (N:ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 4,hLL] with N hNK hN4 hLLN
  intro F hF1 hFm hFb Q hQ hQcut t hD u hu k hk
  have hNk := (mem_Icc.mp hk).1
  have hk2 := (mem_Icc.mp hk).2
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hLN : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hLNk : Real.log (N:ℝ) ≤ Real.log k := Real.log_le_log hN0 (by exact_mod_cast hNk)
  have hLLNk : Real.log (Real.log (N:ℝ)) ≤ Real.log (Real.log k) :=
    Real.log_le_log hLN hLNk
  have hpow : 2*N ≤ N^3 := by
    have hs : 2 ≤ N^2 := by nlinarith
    calc
      2*N ≤ N^2*N := Nat.mul_le_mul_right N hs
      _ = N^3 := by ring
  have hLL2 := halasz_loglog_power_cutoff N (2*N) (by omega) (by omega) hpow
  have hDk : squaredDistance F (mrtArchimedeanTwist t) k ≤ Real.log (Real.log k)/8 := by
    have hm := halasz_distance_monotone F hFb t hk2
    linarith
  have hcut (p : ℕ) (hp : p ∈ Q) : (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log k)) :=
    (hQcut p hp).trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hLNk))
  have huk : |u| ≤ (Real.log k)^(1/(16:ℝ)) :=
    hu.trans (Real.rpow_le_rpow hLN.le hLNk (by norm_num))
  have hh := hK k (hNK.trans hNk) F hF1 hFm hFb Q hQ hcut t hDk u huk
  apply hh.trans
  have hr := Real.rpow_le_rpow_of_nonpos hLN hLNk (by norm_num : (-1/(16:ℝ))≤0)
  have hc : 0 ≤ 36*(halaszPrimePowerLogConstant+1)*Real.exp 8 := by
    unfold halaszPrimePowerLogConstant
    positivity
  calc
    _ ≤ (36*(halaszPrimePowerLogConstant+1)*Real.exp 8) * k *
        (Real.log N)^(-1/(16:ℝ)) := by gcongr
    _ = _ := by ring

theorem mrt_typical_near_renormalization :
    ∀ᶠ N : ℕ in atTop, ∀ {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, ∀ p ∈ P j, p.Prime) →
      (∀ j ∈ J, ∀ p ∈ P j, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) (2*N) ≤
        Real.log (Real.log (2*N : ℕ))/10 →
      ∀ u : ℝ, |u| ≤ (Real.log N)^(1/(16:ℝ)) →
      ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean (halaszTwistedFunction (mrtTypicalCoefficient J P F) t) u k -
        (halaszPowerPhase u k / (1 + (-u : ℂ)*Complex.I)) *
          halaszPhaseMean (halaszTwistedFunction (mrtTypicalCoefficient J P F) t) 0 k‖ ≤
        (2:ℝ)^J.card * (36*(halaszPrimePowerLogConstant+1)*Real.exp 8) *
          (Real.log N)^(-1/(16:ℝ)) * k := by
  filter_upwards [mrt_missing_near_prefix] with N hn
  intro ι J P hP hcut F hF1 hFm hFb t hD u hu k hk
  have hh := mrt_typical_phase_error J P F t u k
    ((36*(halaszPrimePowerLogConstant+1)*Real.exp 8) * (Real.log N)^(-1/(16:ℝ)) * k) ?_
  · convert hh using 1; ring
  intro I hI
  apply hn F hF1 hFm hFb (I.biUnion P) _ _ t hD u hu k hk
  · intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    exact hP j (mem_powerset.mp hI hj) p hp
  · intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    exact hcut j (mem_powerset.mp hI hj) p hp

end TwoPointCorrelations

end OAI
end U51_19

section U51_20
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma halasz_short_square_cells (F : ℕ → ℂ) (A N H : ℕ) (α : ℝ) :
    (∫ x in (A:ℝ)..(A+N:ℕ), ‖shortExponentialSum F H α x‖^2) =
      ∑ v ∈ range N, ‖shortExponentialSum F H α (A+v:ℕ)‖^2 := by
  have hi (v : ℕ) : IntervalIntegrable (fun x => ‖shortExponentialSum F H α x‖^2)
      volume (v:ℝ) (v+1) := by
    apply (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => ‖shortExponentialSum F H α v‖^2) volume (v:ℝ) (v+1)).congr_uIoo
    intro x hx
    rw [Set.uIoo_of_le (by linarith : (v:ℝ) ≤ v+1)] at hx
    dsimp only
    rw [shortExponentialSum_on_unit_cell F H α v ⟨hx.1.le, hx.2⟩]
  have he (v : ℕ) : (∫ x in (v:ℝ)..(v+1), ‖shortExponentialSum F H α x‖^2) =
      ‖shortExponentialSum F H α v‖^2 := by
    calc
      _ = ∫ _x in (v:ℝ)..(v+1), ‖shortExponentialSum F H α v‖^2 := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro x hx
        dsimp only
        rw [shortExponentialSum_on_unit_cell F H α v ⟨hx.1.le, hx.2⟩]
      _ = _ := by simp
  symm
  calc
    _ = ∑ v ∈ range N, ∫ x in (A+v:ℕ)..(A+v+1:ℕ),
        ‖shortExponentialSum F H α x‖^2 := by
      apply sum_congr rfl
      intro v _
      simpa only [Nat.cast_add, Nat.cast_one] using (he (A+v)).symm
    _ = _ := by
      simpa only [Nat.add_zero, Nat.add_assoc] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun n : ℕ => ((A+n:ℕ):ℝ)) (n := N)
          (fun v _ => by simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one, add_assoc] using hi (A+v)))

lemma halasz_short_mean_square (F : ℕ → ℂ) {N H : ℕ}
    (hN : 0 < N) (hH : 0 < H) (α : ℝ) :
    ((∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum F H α x‖) / ((N:ℝ)*H))^2 ≤
      (∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum F H α x‖^2) / ((N:ℝ)*(H:ℝ)^2) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hs := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ))
    (fun v => ‖shortExponentialSum F H α (N+v:ℕ)‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hs
  have he : (2*(N:ℝ)) = ((N+N:ℕ):ℝ) := by push_cast; ring
  rw [he, halasz_short_integral_cells, halasz_short_square_cells]
  calc
    _ = (∑ v ∈ range N, ‖shortExponentialSum F H α (N+v:ℕ)‖)^2 /
        ((N:ℝ)^2*(H:ℝ)^2) := by rw [div_pow, mul_pow]
    _ ≤ ((N:ℝ)*(∑ v ∈ range N, ‖shortExponentialSum F H α (N+v:ℕ)‖^2)) /
        ((N:ℝ)^2*(H:ℝ)^2) := div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp

theorem halasz_short_mean_transfer {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N H : ℕ} [NeZero (N+H)] (hH : 0 < H) (hHN : H ≤ N) {δ ε : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : (uniformFiniteLaw (Fin (N+H))).probability
      (fun n => ¬mrtTypical J P (N+1+n.val)) ≤ δ)
    (htyp : (∫ x in (N:ℝ)..(2*N),
        ‖shortExponentialSum (mrtTypicalCoefficient J P F) H 0 x‖^2) /
          ((N:ℝ)*(H:ℝ)^2) ≤ ε) :
    (∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum F H 0 x‖) / ((N:ℝ)*H) ≤
      Real.sqrt ε + 2*δ := by
  have hN : 0 < N := hH.trans_le hHN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hm := Real.le_sqrt_of_sq_le
    ((halasz_short_mean_square (mrtTypicalCoefficient J P F) hN hH 0).trans htyp)
  have hl := halasz_typical_short_L1 J P F hF N N H 0 δ hδ
  have he : ((N+N:ℕ):ℝ) = 2*(N:ℝ) := by push_cast; ring
  rw [he] at hl
  have hd := div_le_div_of_nonneg_right hl (mul_nonneg hNr.le hHr.le)
  rw [add_div] at hd
  apply hd.trans
  apply add_le_add hm
  apply (div_le_iff₀ (mul_pos hNr hHr)).mpr
  have hHNr : (H:ℝ) ≤ N := by exact_mod_cast hHN
  nlinarith [mul_nonneg (mul_nonneg hHr.le hδ0) (sub_nonneg.mpr hHNr)]

end TwoPointCorrelations

end OAI
end U51_20

section U51_21
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtMixedBinCost (η : ℝ) (j : ℕ) (τ Y u : ℝ) : ℝ :=
  Real.exp (-mrtFrequencyExponent η (j + 1) * Real.log u) ^ 2 *
    ((16 * Real.exp 10 *
      (τ + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((mrtAmplificationOrder ⌈Y⌉₊ u).factorial : ℝ) ^ 2) /
      Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
        (2 * mrtAmplificationOrder ⌈Y⌉₊ u))

lemma mrt_mixed_bin_cost_bound {η P Q Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hYlo : Real.exp (-1) * mrtBandLower P Q (j + 1) ≤ Y)
    (hYhi : Y ≤ mrtBandUpper Q (j + 1))
    (hulo : Real.exp (-1) * mrtBandLower P Q (j + 2) ≤ u)
    (huhi : u ≤ mrtBandUpper Q (j + 2)) (hτ : 0 ≤ τ) :
    mrtMixedBinCost η j τ Y u ≤ 16 * Real.exp 10 * (τ + 1) *
      Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have he : Real.exp (-mrtFrequencyExponent η (j + 1) * Real.log u) ^ 2 =
      Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hb := mul_le_mul_of_nonneg_left
    (mrt_actual_band_mixed_bound hη hη' j hP hQ hbudget hYlo hYhi hulo huhi hτ)
    (show 0 ≤ 16 * Real.exp 10 by positivity)
  unfold mrtMixedBinCost
  rw [he]
  convert hb using 1 <;> ring

theorem mrt_mixed_bin_cost_sum {β κ : Type*} (B : Finset β) (K : Finset κ)
    (Y : β → ℝ) (u : κ → ℝ) {η P Q τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hY : ∀ b ∈ B, Real.exp (-1) * mrtBandLower P Q (j + 1) ≤ Y b ∧
      Y b ≤ mrtBandUpper Q (j + 1))
    (hu : ∀ k ∈ K, Real.exp (-1) * mrtBandLower P Q (j + 2) ≤ u k ∧
      u k ≤ mrtBandUpper Q (j + 2)) (hτ : 0 ≤ τ) :
    2 * ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, mrtMixedBinCost η j τ (Y b) (u k) ≤
      32 * Real.exp 10 * (τ + 1) * B.card * K.card *
        ∑ k ∈ K, Real.exp (-η * Real.log (u k) / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hb (b : β) (hmem : b ∈ B) :
      (K.card : ℝ) * ∑ k ∈ K, mrtMixedBinCost η j τ (Y b) (u k) ≤
      (K.card : ℝ) * (16 * Real.exp 10 * (τ + 1) *
        ∑ k ∈ K, Real.exp (-η * Real.log (u k) / (2 * ((j : ℝ) + 2) ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    exact mrt_mixed_bin_cost_bound hη hη' j hP hQ hbudget
      (hY b hmem).1 (hY b hmem).2 (hu k hk).1 (hu k hk).2 hτ
  calc
    _ ≤ 2 * ∑ b ∈ B, (K.card : ℝ) * (16 * Real.exp 10 * (τ + 1) *
        ∑ k ∈ K, Real.exp (-η * Real.log (u k) / (2 * ((j : ℝ) + 2) ^ 2))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by norm_num)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end TwoPointCorrelations

end OAI
end U51_21

section U51_22
namespace OAI

namespace TwoPointCorrelations

lemma halasz_log_far_slope (N u v x : ℝ) (hN : 0 < N) (hx : N/2 ≤ x)
    (hfar : 4*|u| ≤ N*|v|) : |v|/2 ≤ |halaszLogSlope u v x| := by
  have hxp : 0 < x := (half_pos hN).trans_le hx
  have hu : |u/x| ≤ 2*|u|/N := by
    rw [abs_div, abs_of_pos hxp]
    calc
      _ ≤ |u|/(N/2) := div_le_div_of_nonneg_left (abs_nonneg u) (half_pos hN) hx
      _ = _ := by ring
  have hv : 2*|u|/N ≤ |v|/2 := (div_le_iff₀ hN).mpr (by nlinarith)
  have hh := abs_add_le (v-u/x) (u/x)
  rw [sub_add_cancel, abs_sub_comm v (u/x)] at hh
  unfold halaszLogSlope
  linarith

theorem halasz_triangle_far (N u v : ℝ) (hN : 0 < N) (hv : v ≠ 0)
    (hfar : 4*|u| ≤ N*|v|) :
    ‖halaszTriangleIntegral N u v‖ ≤ 512/(N*v^2) := by
  have hvp : 0 < |v| := abs_pos.mpr hv
  apply (halasz_triangle_nonstationary N u v (|v|/2) hN (half_pos hvp)
    (fun x hx => halasz_log_far_slope N u v x hN hx.1 hfar)).trans
  have hs : (4*|u|)^2 ≤ (N*|v|)^2 :=
    pow_le_pow_left₀ (by positivity) hfar 2
  have hm := mul_le_mul_of_nonneg_right hfar (mul_nonneg hN.le (abs_nonneg v))
  rw [← sq_abs v, ← sq_abs u]
  field_simp
  nlinarith

end TwoPointCorrelations

end OAI
end U51_22

section U51_23
namespace OAI

namespace TwoPointCorrelations

lemma halasz_sharp_near_scalar (C₁ C₂ D L M R : ℝ)
    (hL : 1 ≤ L) :
    50 * Real.pi * (C₁ * (Real.exp (-M / 2) + Real.log L / L) + C₂ * R) ^ 2 +
      100 * L ^ (1/16:ℝ) * (D * L ^ (-3/50:ℝ)) ^ 2 ≤
      (600 * Real.pi * C₁ ^ 2 + 300 * Real.pi * C₂ ^ 2 + 100 * D ^ 2) *
        (R ^ 2 + Real.exp (-M) + L ^ (-1/32:ℝ)) := by
  have hL0 : 0 < L := by linarith
  have he : Real.exp (-M / 2) ^ 2 = Real.exp (-M) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hr : (Real.log L / L) ^ 2 ≤ 2 * L ^ (-1/32:ℝ) := by
    apply (halasz_log_error_square L hL).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-1/(16:ℝ)) ≤ -1/32))
      (by norm_num)
  have hs : (C₁ * (Real.exp (-M / 2) + Real.log L / L) + C₂ * R) ^ 2 ≤
      3 * C₁ ^ 2 * Real.exp (-M) +
      6 * C₁ ^ 2 * L ^ (-1/32:ℝ) + 3 * C₂ ^ 2 * R ^ 2 := by
    have hh : (C₁ * (Real.exp (-M / 2) + Real.log L / L) + C₂ * R) ^ 2 ≤
        3 * (C₁ * Real.exp (-M / 2)) ^ 2 +
        3 * (C₁ * (Real.log L / L)) ^ 2 + 3 * (C₂ * R) ^ 2 := by
      nlinarith [sq_nonneg (C₁ * Real.exp (-M / 2) - C₁ * (Real.log L / L)),
        sq_nonneg (C₁ * Real.exp (-M / 2) - C₂ * R),
        sq_nonneg (C₁ * (Real.log L / L) - C₂ * R)]
    have hh' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 3 * C₁ ^ 2 by positivity)
    simp only [mul_pow, he] at hh
    nlinarith
  have hpow : L ^ (1/16:ℝ) * (D * L ^ (-3/50:ℝ)) ^ 2 ≤
      D ^ 2 * L ^ (-1/32:ℝ) := by
    have hp : L ^ (1/16:ℝ) * (L ^ (-3/50:ℝ)) ^ 2 = L ^ (-23/400:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
      norm_num
    calc
      _ = D ^ 2 * (L ^ (1/16:ℝ) * (L ^ (-3/50:ℝ)) ^ 2) := by ring
      _ = D ^ 2 * L ^ (-23/400:ℝ) := by rw [hp]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (sq_nonneg D)
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 50 * Real.pi by positivity)
  have hp' := mul_le_mul_of_nonneg_left hpow (show (0:ℝ) ≤ 100 by norm_num)
  have hR : 0 ≤ R ^ 2 := sq_nonneg R
  have hE : 0 ≤ Real.exp (-M) := (Real.exp_pos _).le
  have hP : 0 ≤ L ^ (-1/32:ℝ) := Real.rpow_nonneg hL0.le _
  have h₁ : 0 ≤ Real.pi * C₁ ^ 2 := by positivity
  have h₂ : 0 ≤ Real.pi * C₂ ^ 2 := by positivity
  have h₃ : 0 ≤ D ^ 2 := sq_nonneg D
  nlinarith [mul_nonneg h₁ hR, mul_nonneg h₁ hE, mul_nonneg h₁ hP,
    mul_nonneg h₂ hR, mul_nonneg h₂ hE, mul_nonneg h₂ hP,
    mul_nonneg h₃ hR, mul_nonneg h₃ hE]

end TwoPointCorrelations

end OAI
end U51_23

section U51_24
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_typical_dyadic_count {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (N : ℕ) [NeZero N] :
    (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) =
      (N : ℝ) * (uniformFiniteLaw (Fin N)).probability
        (fun n => ¬mrtTypical J P (N + 1 + n.val)) := by
  unfold FiniteLaw.probability FiniteLaw.average uniformFiniteLaw
  dsimp only
  rw [← mul_sum, Fintype.card_fin, ← mul_assoc]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [mul_one_div_cancel hN, one_mul]
  calc
    _ = ∑ n ∈ Ioc N (2 * N), if ¬mrtTypical J P n then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp
    _ = _ := by
      symm
      apply sum_bij (fun n : Fin N => fun _ => N + 1 + n.val)
      · intro n _
        apply mem_Ioc.mpr
        have hn := n.isLt
        omega
      · intro n _ m _ he
        apply Fin.ext
        omega
      · intro n hn
        refine ⟨⟨n - (N + 1), ?_⟩, mem_univ _, ?_⟩
        · have hn := mem_Ioc.mp hn
          omega
        · have hn := mem_Ioc.mp hn
          change N + 1 + (n - (N + 1)) = n
          omega
      · intro n _
        simp

lemma halasz_typical_dyadic_density_bound {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) {N : ℕ} [NeZero N] (δ : ℝ)
    (hδ : (uniformFiniteLaw (Fin N)).probability
      (fun n => ¬mrtTypical J P (N + 1 + n.val)) ≤ δ) :
    (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N ≤ δ := by
  rw [halasz_typical_dyadic_count]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simpa [mul_div_cancel_left₀ _ hNr] using hδ

end TwoPointCorrelations

end OAI
end U51_24

section U51_25
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem mrt_band_near_renormalization :
    ∀ᶠ N : ℕ in atTop, ∀ P Q : ℝ, ∀ J : ℕ,
      1≤Real.log Q → 1≤J →
      (∀ j∈Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      ∀ τ : ℝ, squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        Real.log (Real.log (2*N:ℕ))/10 →
      ∀ u : ℝ, |u|≤(Real.log N)^(1/16:ℝ) → ∀ k∈Icc N (2*N),
      ‖halaszPhaseMean (halaszTwistedFunction (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) τ) u k -
        (halaszPowerPhase u k/(1+(-u:ℂ)*Complex.I))*
          halaszPhaseMean (halaszTwistedFunction (mrtTypicalCoefficient (Icc 1 J)
            (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) τ) 0 k‖ ≤
        (36*(halaszPrimePowerLogConstant+1)*Real.exp 8) *
          (Real.log N)^(-3/50:ℝ)*k := by
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [mrt_typical_near_renormalization,hlog.eventually halasz_band_power_cost,
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with N hnear hcost hLN
  intro P Q J hQ hJ hmax F hF1 hFm hFb τ hsmall u hu k hk
  have hupper : Real.log (mrtBandUpper Q J) ≤ 2*Real.sqrt (Real.log N) := by
    have hh := Real.log_le_log (show 0 < mrtBandUpper Q J from Real.exp_pos _)
      (hmax J (mem_Icc.mpr ⟨hJ,le_rfl⟩))
    rw [Real.log_exp] at hh
    linarith [Real.sqrt_nonneg (Real.log (N:ℝ))]
  have hcount : (2:ℝ)^(Icc 1 J).card ≤ (Real.log N)^(1/1000:ℝ) := by
    simpa using hcost Q J hQ hupper
  have hb : ∀ j∈Icc 1 J, ∀ p∈mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j),
      (p:ℝ)≤Real.exp (Real.sqrt (Real.log N)) := by
    intro j hj p hp
    exact ((mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp).2).trans (hmax j hj)
  have hh := hnear (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
    (fun _ _ _ hp => mrtPrimeBand_prime hp) hb F hF1 hFm hFb τ hsmall u hu k hk
  have hL0 : 0<Real.log (N:ℝ) := by linarith
  have hc : 0≤36*(halaszPrimePowerLogConstant+1)*Real.exp 8 := by
    unfold halaszPrimePowerLogConstant
    positivity
  apply hh.trans
  calc
    _ ≤ (Real.log N)^(1/1000:ℝ) * (36*(halaszPrimePowerLogConstant+1)*Real.exp 8) *
        (Real.log N)^(-1/16:ℝ)*k := by gcongr
    _ = (36*(halaszPrimePowerLogConstant+1)*Real.exp 8) *
        ((Real.log N)^(1/1000:ℝ)*(Real.log N)^(-1/16:ℝ))*k := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hL0]
      have hp := Real.rpow_le_rpow_of_exponent_le hLN
        (show (1/1000:ℝ)+(-1/16:ℝ)≤(-3/50:ℝ) by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc) (Nat.cast_nonneg k)

end TwoPointCorrelations

end OAI
end U51_25

section U51_26
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory

lemma halasz_short_dyadic_cells (B : ℕ → ℂ) (n H : ℕ) (α : ℝ) :
    (∑ k ∈ Ico n (2*n), ‖shortExponentialSum B H α k‖) =
      ∫ x in (n:ℝ)..(2*n), ‖shortExponentialSum B H α x‖ := by
  have he := halasz_short_integral_cells B n n H α
  rw [show n+n=2*n by omega] at he
  rw [show 2*(n:ℝ)=((2*n:ℕ):ℝ) by push_cast; ring,he]
  symm
  apply sum_bij (fun v : ℕ => fun _ => n+v)
  · intro v hv
    exact mem_Ico.mpr ⟨by omega,by have := mem_range.mp hv; omega⟩
  · intro v _ w _ h
    omega
  · intro k hk
    have := mem_Ico.mp hk
    exact ⟨k-n,mem_range.mpr (by omega),by omega⟩
  · intro _ _
    rfl

theorem halasz_short_global_energy (B : ℕ → ℂ) (hB : OneBounded B)
    (X H K : ℕ) (hH : 0 < H) (hK : 1 ≤ K) (α ε : ℝ)
    (hε : 0 ≤ ε) (hbudget : 1 ≤ ε*K)
    (henergy : ∀ n : ℕ, K ≤ n → 2*n ≤ X →
      (∫ x in (n:ℝ)..(2*n), ‖shortExponentialSum B H α x‖^2)/
        ((n:ℝ)*(H:ℝ)^2) ≤ ε^2) :
    shortExponentialIntegral B X H α ≤ 2*ε*X*H+2*(K:ℝ)*H := by
  rw [shortExponentialIntegral_eq_sum]
  apply mrt_dyadic_prefix_bound _ X K H ε hK (Nat.cast_nonneg H) hε hbudget
    (fun _ => norm_nonneg _) (fun n => minor_arc_short_sum_trivial B hB H n α)
  intro n hn hnx
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hhr : (0:ℝ) < H := by exact_mod_cast hH
  have hmean := Real.le_sqrt_of_sq_le
    ((halasz_short_mean_square B hn0 hH α).trans (henergy n hn hnx))
  rw [Real.sqrt_sq hε] at hmean
  rw [halasz_short_dyadic_cells]
  simpa only [mul_assoc] using (div_le_iff₀ (mul_pos hnr hhr)).mp hmean

lemma halasz_sharp_log_error_comparison {L l : ℝ} (hL : 1 ≤ L)
    (hlo : L/2 ≤ l) (hhi : l ≤ L) :
    Real.log l/l^(1/80:ℝ) ≤ 2*(Real.log L/L^(1/80:ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have hlog := Real.log_le_log hl0 hhi
  have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < L/2 by positivity) hlo
    (show (-1/80:ℝ) ≤ 0 by norm_num)
  have htwo : (2:ℝ)^(1/80:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ 2 by norm_num) (show (1/80:ℝ) ≤ 1 by norm_num)
  have he : (2:ℝ)^(-1/80:ℝ)=((2:ℝ)^(1/80:ℝ))⁻¹ := by
    rw [show (-1/80:ℝ)=-(1/80:ℝ) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  rw [Real.div_rpow hL0.le (by norm_num : (0:ℝ)≤2),he,div_inv_eq_mul] at hpow
  have hp : l^(-1/80:ℝ) ≤ 2*L^(-1/80:ℝ) := by
    exact hpow.trans (by nlinarith only
      [mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hL0.le (-1/80))])
  have hll : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlp : 0 ≤ l^(-1/80:ℝ) := Real.rpow_nonneg hl0.le _
  have hh := mul_le_mul hlog hp hlp hll
  have hinv (x : ℝ) (hx : 0 ≤ x) : x^(-1/80:ℝ)=(x^(1/80:ℝ))⁻¹ := by
    rw [show (-1/80:ℝ)=-(1/80:ℝ) by ring,Real.rpow_neg hx]
  rw [hinv l hl0.le,hinv L hL0.le] at hh
  convert hh using 1 <;> ring

lemma halasz_sharp_root_error_comparison {L l : ℝ} (hL : 1 ≤ L)
    (hlo : L/2 ≤ l) (hhi : l ≤ L) :
    Real.sqrt (Real.log l/l^(1/80:ℝ)) ≤ 2*Real.sqrt (Real.log L/L^(1/80:ℝ)) := by
  have hδ : 0 ≤ Real.log L/L^(1/80:ℝ) := div_nonneg (Real.log_nonneg hL) (by positivity)
  apply (Real.sqrt_le_sqrt (halasz_sharp_log_error_comparison hL hlo hhi)).trans
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt hδ]⟩

end TwoPointCorrelations

end OAI
end U51_26

section U51_27
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtLogBins (H P Q : ℝ) : Finset ℕ :=
  Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊

theorem mrt_actual_bin_moment_sum {η P Q τ H₀ H₁ : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hH₀ : 2 ≤ H₀) (hH₁ : 2 ≤ H₁) (hτ : 0 ≤ τ) :
    2 * ∑ b ∈ mrtLogBins H₀ (mrtBandLower P Q (j + 1)) (mrtBandUpper Q (j + 1)),
      ((mrtLogBins H₁ (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2))).card : ℝ) *
        ∑ k ∈ mrtLogBins H₁ (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2)),
          mrtMixedBinCost η j τ (mrtPrimeLogLower H₀ b) (mrtPrimeLogLower H₁ k) ≤
      64 * Real.exp 11 * (τ + 1) *
        (H₀ * Real.log (mrtBandUpper Q (j + 1)) + 1) *
        (H₁ * Real.log (mrtBandUpper Q (j + 2)) + 1) *
        (H₁ / (η / (2 * ((j : ℝ) + 2) ^ 2))) *
        (mrtBandLower P Q (j + 2)) ^ (-(η / (2 * ((j : ℝ) + 2) ^ 2))) := by
  let B := mrtLogBins H₀ (mrtBandLower P Q (j + 1)) (mrtBandUpper Q (j + 1))
  let K := mrtLogBins H₁ (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2))
  let β : ℝ := η / (2 * ((j : ℝ) + 2) ^ 2)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβH : β ≤ H₁ := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hd : 1 ≤ 2 * ((j : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg (j : ℝ)]
    have hh := div_le_self hη.le hd
    dsimp [β]
    linarith
  have hUpper (k : ℕ) : 1 ≤ mrtBandUpper Q (k + 1) := by
    apply Real.one_le_exp
    have hk : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
    exact mul_nonneg (pow_nonneg hk _) (pow_nonneg (by linarith : 0 ≤ Real.log Q) _)
  have hLower (k : ℕ) : 1 ≤ mrtBandLower P Q (k + 1) := by
    apply Real.one_le_exp
    positivity
  have hU₂ : 1 ≤ mrtBandUpper Q (j + 2) := by
    simpa only [Nat.add_assoc] using hUpper (j + 1)
  have hL₂ : 1 ≤ mrtBandLower P Q (j + 2) := by
    simpa only [Nat.add_assoc] using hLower (j + 1)
  have hcB := mrt_log_bin_card (P := mrtBandLower P Q (j + 1))
    (by linarith : 0 ≤ H₀) (hUpper j)
  have hcK := mrt_log_bin_card (P := mrtBandLower P Q (j + 2))
    (by linarith : 0 ≤ H₁) hU₂
  have hh := mrt_mixed_bin_cost_sum B K (mrtPrimeLogLower H₀) (mrtPrimeLogLower H₁)
    hη.le hη' j hP hQ hbudget
    (fun b hb => mrt_log_bin_endpoints (by linarith) (Real.exp_pos _) (hUpper j) hb)
    (fun k hk => mrt_log_bin_endpoints (by linarith) (Real.exp_pos _) hU₂ hk) hτ
  have hs := mrt_first_band_exponential_sum hβ (by linarith : 0 < H₁)
    hβH hL₂ ⌊H₁ * Real.log (mrtBandUpper Q (j + 2))⌋₊
  have he (k : ℕ) :
      -η * Real.log (mrtPrimeLogLower H₁ k) / (2 * ((j : ℝ) + 2) ^ 2) =
        -β * (k : ℝ) / H₁ := by
    simp only [mrtPrimeLogLower, Real.log_exp]
    dsimp [β]
    ring
  simp_rw [he] at hh
  apply hh.trans
  have hnB : 0 ≤ H₀ * Real.log (mrtBandUpper Q (j + 1)) + 1 :=
    (Nat.cast_nonneg B.card).trans hcB
  have hnK : 0 ≤ H₁ * Real.log (mrtBandUpper Q (j + 2)) + 1 :=
    (Nat.cast_nonneg K.card).trans hcK
  calc
    _ ≤ 32 * Real.exp 10 * (τ + 1) *
        (H₀ * Real.log (mrtBandUpper Q (j + 1)) + 1) *
        (H₁ * Real.log (mrtBandUpper Q (j + 2)) + 1) *
        ((2 * Real.exp 1 * H₁ / β) * (mrtBandLower P Q (j + 2)) ^ (-β)) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hcB (by positivity)
        · exact hcK
        · exact Nat.cast_nonneg K.card
        · positivity
      · exact hs
      · exact sum_nonneg (fun _ _ => (Real.exp_pos _).le)
      · positivity
    _ = _ := by
      rw [show Real.exp 11 = Real.exp 10 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      dsimp [β]
      ring

end TwoPointCorrelations

end OAI
end U51_27

section U51_28
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

lemma halasz_triangle_trivial (N u v : ℝ) (hN : 0 < N) :
    ‖halaszTriangleIntegral N u v‖ ≤ 4*N := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := N/2) (b := 3*N/2) (C := (2:ℝ))
    (f := fun x => ((2/N*x-1:ℝ):ℂ)*halaszLogPhase u v x) (by
      intro x hx
      rw [norm_mul, halasz_log_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [Set.uIoc_of_le (by linarith : N/2 ≤ 3*N/2)] at hx
      apply abs_le.mpr
      have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
      constructor <;> nlinarith [hx.1,hx.2])
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 3*N/2) (b := 5*N/2) (C := (2:ℝ))
    (f := fun x => ((-(2/N)*x+5:ℝ):ℂ)*halaszLogPhase u v x) (by
      intro x hx
      rw [norm_mul, halasz_log_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [Set.uIoc_of_le (by linarith : 3*N/2 ≤ 5*N/2)] at hx
      apply abs_le.mpr
      have he : (-(2/N)*x)*N = -2*x := by field_simp [hN.ne']
      constructor <;> nlinarith [hx.1,hx.2])
  rw [abs_of_nonneg (by linarith : 0 ≤ 3*N/2-N/2)] at h1
  rw [abs_of_nonneg (by linarith : 0 ≤ 5*N/2-3*N/2)] at h2
  exact (norm_add_le _ _).trans (by linarith)

lemma halasz_triangle_zero_decay (N u : ℝ) (hN : 0 < N) (hu : u ≠ 0) :
    ‖halaszTriangleIntegral N u 0‖ ≤ 9300*N/u^2 := by
  have hu0 : 0 < |u| := abs_pos.mpr hu
  have hlam : 0 < 2*|u|/(5*N) := by positivity
  apply (halasz_triangle_nonstationary N u 0 (2*|u|/(5*N)) hN hlam (by
    intro x hx
    have hxp : 0 < x := (half_pos hN).trans_le hx.1
    simp only [halaszLogSlope, sub_zero, abs_div, abs_of_pos hxp]
    calc
      _ = |u|/(5*N/2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg u) hxp hx.2)).trans_eq
  rw [← sq_abs u]
  field_simp [hN.ne', hu0.ne']
  ring

theorem halasz_triangle_zero (N u : ℝ) (hN : 0 < N) :
    ‖halaszTriangleIntegral N u 0‖ ≤ 18600*N/(1+u^2) := by
  by_cases hsmall : u^2 ≤ 1
  · apply (halasz_triangle_trivial N u 0 hN).trans
    apply (le_div_iff₀ (by positivity : 0 < 1+u^2)).mpr
    nlinarith [sq_nonneg u]
  · have hu : u ≠ 0 := by intro hu; subst u; norm_num at hsmall
    apply (halasz_triangle_zero_decay N u hN hu).trans
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero hu) (by positivity : 0 < 1+u^2)).mpr
    nlinarith

end TwoPointCorrelations

end OAI
end U51_28
