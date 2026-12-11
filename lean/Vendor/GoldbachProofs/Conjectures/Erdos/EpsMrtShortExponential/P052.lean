import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Erdos.EpsMrtShortExponential.P021
import Conjectures.Erdos.EpsMrtShortExponential.P026
import Conjectures.Erdos.EpsMrtShortExponential.P034
import Conjectures.Erdos.EpsMrtShortExponential.P049
import Conjectures.Erdos.EpsMrtShortExponential.P050
import Conjectures.Erdos.EpsMrtShortExponential.P051

section U52_0
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory

lemma halasz_sharp_near_energy (B F : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (C₁ C₂ D L M R : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D)
    (hL : 1 ≤ L) (hR : 0 ≤ R)
    (hcenter : ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean F 0 k‖ ≤ C₁*(Real.exp (-M/2)+Real.log L/L)*k)
    (hprefix : ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean B 0 k - halaszPhaseMean F 0 k‖ ≤ C₂*R*k)
    (hnear : ∀ u ∈ Set.Icc (-(L^(1/16:ℝ))) (L^(1/16:ℝ)), ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean B u k -
        (halaszPowerPhase u k/(1+(-u:ℂ)*Complex.I))*halaszPhaseMean B 0 k‖ ≤
          (D*L^(-3/50:ℝ))*k) :
    (∫ u in -(L^(1/16:ℝ))..(L^(1/16:ℝ)), ‖mrtDyadicPolynomial B N u‖^2) ≤
      (600*Real.pi*C₁^2+300*Real.pi*C₂^2+100*D^2)*
        (R^2+Real.exp (-M)+L^(-1/32:ℝ)) := by
  let A := C₁*(Real.exp (-M/2)+Real.log L/L)+C₂*R
  have hL0 : 0 < L := by linarith
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg
      (mul_nonneg hC₁ (add_nonneg (Real.exp_pos _).le
        (div_nonneg (Real.log_nonneg hL) hL0.le))) (mul_nonneg hC₂ hR)
  have hc : ∀ k ∈ Icc N (2*N), ‖halaszPhaseMean B 0 k‖ ≤ A*k := by
    intro k hk
    calc
      _ = ‖(halaszPhaseMean B 0 k-halaszPhaseMean F 0 k)+halaszPhaseMean F 0 k‖ := by
        congr 1
        abel
      _ ≤ ‖halaszPhaseMean B 0 k-halaszPhaseMean F 0 k‖+‖halaszPhaseMean F 0 k‖ :=
        norm_add_le _ _
      _ ≤ C₂*R*k+C₁*(Real.exp (-M/2)+Real.log L/L)*k := add_le_add (hprefix k hk) (hcenter k hk)
      _ = A*k := by dsimp [A]; ring
  have hh := halasz_near_dyadic_energy B hN A (D*L^(-3/50:ℝ))
    (L^(1/16:ℝ)) hA (mul_nonneg hD (Real.rpow_nonneg hL0.le _))
    (Real.rpow_nonneg hL0.le _) hc hnear
  exact hh.trans (halasz_sharp_near_scalar C₁ C₂ D L M R hL)

end TwoPointCorrelations

end OAI
end U52_0

section U52_1
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma halasz_actual_bands_disjoint (P Q : ℝ) (J : ℕ)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    Set.PairwiseDisjoint (Icc 1 J : Set ℕ)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) := by
  have hh := mrt_actual_bands_pairwise_disjoint P Q J hP hPQ hlogP
  intro i hi j hj hij
  exact @hh ⟨i, hi⟩ (Set.mem_univ _) ⟨j, hj⟩ (Set.mem_univ _)
    (fun he => hij (congrArg Subtype.val he))

theorem halasz_actual_band_density : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (L ^ (99 / 100 : ℝ))) →
      ∀ N : ℕ, 0 < N →
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      (((Ioc N (2*N)).filter (fun n => ¬mrtTypical (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) n)).card : ℝ) / N ≤
        C * Real.log P / Real.log Q := by
  obtain ⟨C, hC, hd⟩ := mrt_typical_density
  refine ⟨C, hC, ?_⟩
  filter_upwards [hd] with L hd
  intro P Q J hP hPQ hlogQ hmax N hN hscale
  have : NeZero N := ⟨hN.ne'⟩
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  have heq (n : ℕ) :
      mrtTypical univ (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} => V j) n ↔
        mrtTypical (Icc 1 J) V n := by simp [mrtTypical]
  have hp := hd P Q J hP hPQ hlogQ hmax (N+1) N hscale
  change (uniformFiniteLaw (Fin N)).probability
    (fun n => ¬mrtTypical univ
      (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} => V j) (N+1+n.val)) ≤ _ at hp
  have hp' : (uniformFiniteLaw (Fin N)).probability
      (fun n => ¬mrtTypical (Icc 1 J) V (N+1+n.val)) ≤
        C * Real.log P / Real.log Q := by simpa only [heq] using hp
  exact halasz_typical_dyadic_density_bound (Icc 1 J) V _ hp'

end TwoPointCorrelations

end OAI
end U52_1

section U52_2
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem halasz_band_near_energy : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ (P Q : ℝ) (J : ℕ), 2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (L ^ (99 / 100 : ℝ))) →
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      ∀ X : ℕ, N ≤ 2 * X → X ≤ N ^ 3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (t T M : ℝ), 0 ≤ M → |t| + Real.log (2 * N : ℕ) ^ 8 ≤ T →
      (∀ v : ℝ, |v| ≤ T → M ≤ squaredDistance F (mrtArchimedeanTwist v) X) →
      squaredDistance F (mrtArchimedeanTwist t) X ≤ Real.log (Real.log X) / 10 →
      (∫ u in -((Real.log N) ^ (1 / (16 : ℝ)))..((Real.log N) ^ (1 / (16 : ℝ))),
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F)
          N (t + u)‖ ^ 2) ≤
        C * (Real.log P / Real.log Q + Real.exp (-M) +
          (Real.log N) ^ (-1 / (16 : ℝ))) := by
  obtain ⟨C₁, hC₁, hnear⟩ := halasz_centered_typical_energy
  obtain ⟨C₂, hC₂, hdensity⟩ := mrt_typical_density
  let C := 48 * Real.exp 1 * C₂ + C₁
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hdensity] with L hdensity
  filter_upwards [hnear, eventually_ge_atTop 2] with N hnear hN2
  have : NeZero N := ⟨by omega⟩
  intro P Q J hP hPQ hQ hmax hN X hNX hXN F hF1 hFm hFb t T M hM hT hd hsmall
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  have heq (n : ℕ) :
      mrtTypical univ (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} => V j) n ↔
        mrtTypical (Icc 1 J) V n := by
    simp [mrtTypical]
  have hp := hdensity P Q J hP hPQ hQ hmax (N + 1) N hN
  change (uniformFiniteLaw (Fin N)).probability
    (fun n => ¬mrtTypical univ
      (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} => V j) (N + 1 + n.val)) ≤ _ at hp
  have hp' : (uniformFiniteLaw (Fin N)).probability
      (fun n => ¬mrtTypical (Icc 1 J) V (N + 1 + n.val)) ≤
        C₂ * Real.log P / Real.log Q := by
    simpa only [heq] using hp
  have hcount := halasz_typical_dyadic_density_bound (Icc 1 J) V _ hp'
  have hh := hnear X hNX hXN F hF1 hFm hFb t T M hM hT hd hsmall (Icc 1 J) V
  have hR : 0 ≤ Real.log P / Real.log Q := div_nonneg
    (Real.log_nonneg (by linarith)) (by linarith)
  have hB : 0 ≤ Real.exp (-M) + (Real.log N) ^ (-1 / (16 : ℝ)) := by positivity
  have hA : 0 ≤ 48 * Real.exp 1 * C₂ := by positivity
  calc
    _ ≤ 48 * Real.exp 1 *
          (C₂ * Real.log P / Real.log Q) +
        C₁ * (Real.exp (-M) + (Real.log N) ^ (-1 / (16 : ℝ))) := by
      apply hh.trans
      have hs := mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ 48 * Real.exp 1)
      simpa only [mul_div_assoc, add_comm] using add_le_add_right hs
        (C₁ * (Real.exp (-M) + (Real.log N) ^ (-1 / (16 : ℝ))))
    _ = (48 * Real.exp 1 * C₂) * (Real.log P / Real.log Q) +
        C₁ * (Real.exp (-M) + (Real.log N) ^ (-1 / (16 : ℝ))) := by ring
    _ ≤ _ := by
      dsimp [C]
      nlinarith [mul_nonneg hA hB, mul_nonneg hC₁.le hR]

end TwoPointCorrelations

end OAI
end U52_2

section U52_3
namespace OAI

namespace TwoPointCorrelations

lemma mrt_log_band_upper_mono {Q : ℝ} (hQ : 1 ≤ Real.log Q)
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    Real.log (mrtBandUpper Q i) ≤ Real.log (mrtBandUpper Q k) := by
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (hi.trans hik)
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  simp only [mrtBandUpper, Real.log_exp]
  apply mul_le_mul
  · exact (pow_le_pow_left₀ hi0 hik' _).trans
      (pow_le_pow_right₀ hk1 (by omega))
  · exact pow_le_pow_right₀ hQ hik
  · positivity
  · positivity

lemma mrt_bin_prefactor_exponential {P L η k : ℝ}
    (hk : 2 ≤ k) (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hL : 1 ≤ L) (hη : 0 < η)
    (hlogL : Real.log L ≤ 8 * k ^ 2 * Real.log P)
    (hinv : η⁻¹ ≤ Real.log P) :
    512 * Real.exp 11 * k ^ 8 * P ^ 3 * L ^ 2 / η ≤
      Real.exp (1024 * k ^ 2 * Real.log P) := by
  have hk0 : 0 ≤ k := by linarith
  have hc : (512 : ℝ) ≤ Real.exp 512 := by
    linarith [Real.add_one_le_exp (512 : ℝ)]
  have hkexp : k ^ 8 ≤ Real.exp (8 * k) := by
    have hh : k ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
    exact (pow_le_pow_left₀ hk0 hh 8).trans_eq (Real.exp_nat_mul k 8).symm
  have hpexp : P ^ 3 = Real.exp (3 * Real.log P) := by
    rw [show Real.exp (3 * Real.log P) = (Real.exp (Real.log P)) ^ 3 by
      simpa using Real.exp_nat_mul (Real.log P) 3, Real.exp_log hP0]
  have hLexp : L ^ 2 ≤ Real.exp (16 * k ^ 2 * Real.log P) := by
    calc
      L ^ 2 = Real.exp (2 * Real.log L) := by
        rw [show Real.exp (2 * Real.log L) = (Real.exp (Real.log L)) ^ 2 by
          simpa using Real.exp_nat_mul (Real.log L) 2, Real.exp_log (by linarith : 0 < L)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hPexp := hpexp.le
  have hηexp : η⁻¹ ≤ Real.exp (Real.log P) :=
    hinv.trans (by linarith [Real.add_one_le_exp (Real.log P)])
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk2p : k ≤ k ^ 2 * Real.log P := by nlinarith
  have hpp : Real.log P ≤ k ^ 2 * Real.log P := by
    nlinarith [mul_nonneg (show 0 ≤ k ^ 2 - 1 by nlinarith) (by linarith : 0 ≤ Real.log P)]
  have hbase : 8 ≤ k ^ 2 * Real.log P := by
    nlinarith [mul_nonneg (show 0 ≤ k ^ 2 - 4 by nlinarith) (by linarith : 0 ≤ Real.log P - 2)]
  calc
    _ = 512 * Real.exp 11 * k ^ 8 * P ^ 3 * L ^ 2 * η⁻¹ := by ring
    _ ≤ Real.exp 512 * Real.exp 11 * Real.exp (8 * k) *
        Real.exp (3 * Real.log P) * Real.exp (16 * k ^ 2 * Real.log P) *
        Real.exp (Real.log P) := by gcongr
    _ = Real.exp (523 + 8 * k + 4 * Real.log P + 16 * k ^ 2 * Real.log P) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem mrt_actual_bin_prefactor {η P Q : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 6)
    (k : ℕ) (hk : 2 ≤ k) (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P) :
    64 * Real.exp 11 *
        (mrtResolution P Q η (k - 1) * Real.log (mrtBandUpper Q (k - 1)) + 1) *
        (mrtResolution P Q η k * Real.log (mrtBandUpper Q k) + 1) *
        (mrtResolution P Q η k / (η / (2 * (k : ℝ) ^ 2))) ≤
      Real.exp (1024 * (k : ℝ) ^ 2 * Real.log P) := by
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hP1 : 1 ≤ P := (Real.one_lt_exp_iff.mpr (by linarith : 0 < Real.log P)).le.trans_eq
    (Real.exp_log hP0)
  have hy : 1 ≤ Real.log (Real.log Q) + 1 := by linarith [Real.log_nonneg hQ]
  have hpη : 1 ≤ η * Real.log P := by nlinarith
  have hinv : η⁻¹ ≤ Real.log P := by
    rw [← one_div, div_le_iff₀ hη]
    nlinarith
  have hyP : Real.log (Real.log Q) + 1 ≤ Real.log P := by
    nlinarith [mul_le_mul_of_nonneg_right hη' (by linarith : 0 ≤ Real.log P)]
  have hL : 1 ≤ Real.log (mrtBandUpper Q k) :=
    (show (1 : ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)).trans
      (mrt_band_index_le_log_upper Q k (by omega) hQ)
  have hlogL : Real.log (Real.log (mrtBandUpper Q k)) ≤
      8 * (k : ℝ) ^ 2 * Real.log P := by
    have hh := mrt_log_log_band_upper Q k (by omega) hQ
    have hh' := mul_le_mul_of_nonneg_left hyP (show 0 ≤ 8 * (k : ℝ) ^ 2 by positivity)
    linarith
  have hH₁ := mrt_resolution_le hP1 hQ hη.le k
  have hH₀ : mrtResolution P Q η (k - 1) ≤ (k : ℝ) ^ 2 * P := by
    apply (mrt_resolution_le hP1 hQ hη.le (k - 1)).trans
    gcongr
    exact_mod_cast Nat.sub_le k 1
  have hU := mrt_log_band_upper_mono hQ (show 1 ≤ k - 1 by omega) (Nat.sub_le k 1)
  have hH₀0 : 0 ≤ mrtResolution P Q η (k - 1) := (mrtResolution_pos P Q η (by omega)).le
  have hH₁0 : 0 ≤ mrtResolution P Q η k := (mrtResolution_pos P Q η (by omega)).le
  have hU₀0 : 0 ≤ Real.log (mrtBandUpper Q (k - 1)) := by
    have hh := mrt_band_index_le_log_upper Q (k - 1) (by omega) hQ
    exact (Nat.cast_nonneg _).trans hh
  have hB : 1 ≤ (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by nlinarith) hP1) hL
  have hF₀ : mrtResolution P Q η (k - 1) * Real.log (mrtBandUpper Q (k - 1)) + 1 ≤
      2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k) := by
    have hh := mul_le_mul hH₀ hU hU₀0 (by positivity : 0 ≤ (k : ℝ) ^ 2 * P)
    nlinarith
  have hF₁ : mrtResolution P Q η k * Real.log (mrtBandUpper Q k) + 1 ≤
      2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k) := by
    have hh := mul_le_mul_of_nonneg_right hH₁ (by linarith : 0 ≤ Real.log (mrtBandUpper Q k))
    nlinarith
  calc
    _ ≤ 64 * Real.exp 11 *
        (2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k)) *
        (2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k)) *
        (((k : ℝ) ^ 2 * P) / (η / (2 * (k : ℝ) ^ 2))) := by gcongr
    _ = 512 * Real.exp 11 * (k : ℝ) ^ 8 * P ^ 3 *
        Real.log (mrtBandUpper Q k) ^ 2 / η := by field_simp; ring
    _ ≤ _ := mrt_bin_prefactor_exponential hk1 hP0 hP hL hη hlogL hinv

end TwoPointCorrelations

end OAI
end U52_3

section U52_4
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem mrt_first_bin_moment_sum {η P Q N T : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 12) (hP : 1 ≤ P) (hQ0 : 0 < Q) (hQ : 1 ≤ Real.log Q)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hN : 0 < N) (hT : 0 ≤ T) :
    64 * Real.exp 1 * ((mrtLogBins (mrtBaseResolution P Q η) P Q).card : ℝ) *
        ∑ k ∈ mrtLogBins (mrtBaseResolution P Q η) P Q,
          (Real.exp (-mrtFrequencyExponent η 0 *
              Real.log (mrtPrimeLogLower (mrtBaseResolution P Q η) k))) ^ 2 *
            (T * mrtPrimeLogLower (mrtBaseResolution P Q η) k / N + 1) ≤
      1024 * Real.exp 2 * (T * Q / N + 1) * (mrtBaseResolution P Q η)⁻¹ := by
  let H := mrtBaseResolution P Q η
  let β := 2 * mrtFrequencyExponent η 0
  have hβ : 1 / 4 ≤ β := by
    dsimp [β]
    rw [mrtFrequencyExponent_zero]
    linarith
  have hβ' : β ≤ 1 / 2 := by
    dsimp [β]
    rw [mrtFrequencyExponent_zero]
    linarith
  have hH0 : 0 < H := mrtBaseResolution_pos P Q η
  have hQ1 : 1 < Q := by
    have hh : 1 < Real.exp (Real.log Q) := Real.one_lt_exp_iff.mpr (by linarith)
    simpa only [Real.exp_log hQ0] using hh
  have he (k : ℕ) :
      (Real.exp (-mrtFrequencyExponent η 0 * Real.log (mrtPrimeLogLower H k))) ^ 2 =
        Real.exp (-β * (k : ℝ) / H) := by
    rw [← Real.exp_nat_mul]
    simp only [mrtPrimeLogLower, Real.log_exp]
    dsimp [β]
    congr 1
    ring
  dsimp only [H] at he
  simp_rw [he]
  have hs := mrt_log_bin_weighted_sum (by linarith : 0 < β) hH0
    (by dsimp [H]; linarith : β ≤ H) hP hQ1.le hN hT
  have hc := mrt_log_bin_card (P := P) hH0.le hQ1.le
  have hc' : ((mrtLogBins H P Q).card : ℝ) ≤ 2 * H * Real.log Q := by
    have hh : 1 ≤ H * Real.log Q := by dsimp [H]; nlinarith
    change ((Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card : ℝ) ≤ _
    linarith
  have hi : 1 / β ≤ 4 := (div_le_iff₀ (by linarith : 0 < β)).mpr (by linarith)
  have hbalance : H ^ 2 * Real.log Q * P ^ (-β) = H⁻¹ := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < P)]
    dsimp [β, H]
    rw [show Real.log P * -(2 * mrtFrequencyExponent η 0) =
      -2 * mrtFrequencyExponent η 0 * Real.log P by ring]
    exact mrt_base_resolution_first_cost P Q η hQ1
  calc
    _ ≤ 64 * Real.exp 1 * (2 * H * Real.log Q) *
        (((2 * Real.exp 1 * H / β) * P ^ (-β)) * (T * Q / N + 1)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hc' (by positivity)
      · exact hs
      · exact sum_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le
          (by unfold mrtPrimeLogLower; positivity))
      · positivity
    _ = 256 * Real.exp 2 * (T * Q / N + 1) *
        (H ^ 2 * Real.log Q * P ^ (-β)) * (1 / β) := by
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      ring
    _ ≤ 256 * Real.exp 2 * (T * Q / N + 1) * H⁻¹ * 4 := by
      rw [hbalance]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by dsimp [H]; ring

end TwoPointCorrelations

end OAI
end U52_4

section U52_5
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

noncomputable def halaszTriangleWeight (N x : ℝ) : ℝ :=
  max 0 (min (2/N*x-1) (5-2/N*x))

lemma halasz_triangle_weight_nonneg (N x : ℝ) : 0 ≤ halaszTriangleWeight N x :=
  le_max_left _ _

lemma halasz_triangle_weight_le_two (N x : ℝ) : halaszTriangleWeight N x ≤ 2 := by
  unfold halaszTriangleWeight
  apply max_le (by norm_num)
  have h1 := min_le_left (2/N*x-1) (5-2/N*x)
  have h2 := min_le_right (2/N*x-1) (5-2/N*x)
  linarith

lemma halasz_triangle_weight_left_zero (N x : ℝ) (hN : 0 < N) (hx : x ≤ N/2) :
    halaszTriangleWeight N x = 0 := by
  unfold halaszTriangleWeight
  apply max_eq_left
  apply (min_le_left _ _).trans
  have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
  nlinarith

lemma halasz_triangle_weight_right_zero (N x : ℝ) (hN : 0 < N) (hx : 5*N/2 ≤ x) :
    halaszTriangleWeight N x = 0 := by
  unfold halaszTriangleWeight
  apply max_eq_left
  apply (min_le_right _ _).trans
  have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
  nlinarith

lemma halasz_triangle_weight_left (N x : ℝ) (hN : 0 < N)
    (hx : x ∈ Set.Icc (N/2) (3*N/2)) : halaszTriangleWeight N x = 2/N*x-1 := by
  unfold halaszTriangleWeight
  have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
  rw [min_eq_left (by nlinarith [hx.2]), max_eq_right (by nlinarith [hx.1])]

lemma halasz_triangle_weight_right (N x : ℝ) (hN : 0 < N)
    (hx : x ∈ Set.Icc (3*N/2) (5*N/2)) : halaszTriangleWeight N x = -(2/N)*x+5 := by
  unfold halaszTriangleWeight
  have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
  rw [min_eq_right (by nlinarith [hx.1]), max_eq_right (by nlinarith [hx.2])]
  ring

lemma halasz_triangle_weight_dyadic (N x : ℝ) (hN : 0 < N)
    (hx : x ∈ Set.Icc N (2*N)) : 1 ≤ halaszTriangleWeight N x := by
  unfold halaszTriangleWeight
  apply le_max_of_le_right
  apply le_min
  · have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
    nlinarith [hx.1]
  · have he : (2/N*x)*N = 2*x := by field_simp [hN.ne']
    nlinarith [hx.2]

noncomputable def halaszTriangleFunction (N u v x : ℝ) : ℂ :=
  (halaszTriangleWeight N x:ℂ)*halaszLogPhase u v x

lemma halasz_triangle_function_zero (N u v x : ℝ) (hN : 0 < N)
    (hx : x ∉ Set.Icc (N/2) (5*N/2)) : halaszTriangleFunction N u v x = 0 := by
  rw [Set.mem_Icc, not_and_or] at hx
  rcases hx with hx | hx
  · simp only [not_le] at hx
    simp only [halaszTriangleFunction, halasz_triangle_weight_left_zero N x hN hx.le,
      Complex.ofReal_zero, zero_mul]
  · simp only [not_le] at hx
    simp only [halaszTriangleFunction, halasz_triangle_weight_right_zero N x hN hx.le,
      Complex.ofReal_zero, zero_mul]

lemma halasz_triangle_function_continuous (N u v : ℝ) (hN : 0 < N) :
    Continuous (halaszTriangleFunction N u v) := by
  have hw : Continuous (halaszTriangleWeight N) := by unfold halaszTriangleWeight; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have he : halaszTriangleFunction N u v =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds (half_pos hN)] with x hx
      simp only [halaszTriangleFunction, halasz_triangle_weight_left_zero N x hN hx.le,
        Complex.ofReal_zero, zero_mul]
    exact he.continuousAt
  · exact (Complex.continuous_ofReal.comp hw).continuousAt.mul
      (halasz_log_phase_deriv u v x hx).continuousAt

lemma halasz_triangle_function_compact (N u v : ℝ) (hN : 0 < N) :
    HasCompactSupport (halaszTriangleFunction N u v) :=
  HasCompactSupport.intro isCompact_Icc (fun x hx => halasz_triangle_function_zero N u v x hN hx)

end TwoPointCorrelations

end OAI
end U52_5

section U52_6
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem halasz_typical_near_actual : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 < Real.log P → 1 ≤ J →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ F : ℕ → ℂ, F 1=1 →
      (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ (X : ℕ) (τ T M : ℝ), X ≤ N^3 → 0 ≤ M → |τ|+Real.log (2*N:ℕ)^8 ≤ T →
      (∀ v : ℝ, |v| ≤ T → M ≤ squaredDistance F (mrtArchimedeanTwist v) X) →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤ Real.log (Real.log (2*N:ℕ))/10 →
      (∫ u in -((Real.log N)^(1/16:ℝ))..((Real.log N)^(1/16:ℝ)),
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N (τ+u)‖^2) ≤
        C*(Real.exp (-4*M/5)+(Real.log N)^(-1/32:ℝ)) := by
  obtain ⟨C₀,hC₀,hcenter⟩ := halasz_typical_centered_prefix
  let D := 36*(halaszPrimePowerLogConstant+1)*Real.exp 8
  refine ⟨100*Real.pi*C₀^2+100*D^2,by positivity,?_⟩
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hcenter,mrt_band_near_renormalization,hl,eventually_ge_atTop 2]
    with N hcenter hnear hL hN
  intro P Q J hP hPQ hlogP hJ hmax F hF1 hFm hFb X τ T M hX hM hT hd hsmall
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let B := halaszTwistedFunction (mrtTypicalCoefficient (Icc 1 J) V F) τ
  have hQ : 1 ≤ Real.log Q := hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  have hpr : ∀ j ∈ Icc 1 J, ∀ p ∈ V j, p.Prime := fun _ _ _ hp => mrtPrimeBand_prime hp
  have hupper : ∀ j ∈ Icc 1 J, ∀ p ∈ V j, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N)) := by
    intro j hj p hp
    exact ((mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp).2).trans (hmax j hj)
  have hc := hcenter X hX F hF1 hFm hFb τ T M hM hT hd (Icc 1 J) V hpr
    (halasz_actual_bands_disjoint P Q J hP hPQ hlogP) hupper
  have hD : 0 ≤ D := by dsimp [D,halaszPrimePowerLogConstant]; positivity
  have hn : ∀ u ∈ Set.Icc (-((Real.log N)^(1/16:ℝ))) ((Real.log N)^(1/16:ℝ)),
      ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean B u k-(halaszPowerPhase u k/(1+(-u:ℂ)*Complex.I))*
        halaszPhaseMean B 0 k‖ ≤ (D*(Real.log N)^(-3/50:ℝ))*k := by
    intro u hu k hk
    exact hnear P Q J hQ hJ hmax F hF1 (fun a b ha hb _ => hFm a b ha hb) hFb
      τ hsmall u (abs_le.mpr hu) k hk
  have hh := halasz_typical_near_bound B (by omega) C₀ D (Real.log N) M hC₀.le hD hL hc hn
  simpa only [B,halasz_twisted_dyadic] using hh

end TwoPointCorrelations

end OAI
end U52_6

section U52_7
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Set

lemma halasz_restricted_near_energy (b : ℕ → ℂ) (N : ℕ)
    (t U A : ℝ) (hU : 0 ≤ U)
    (hnear : (∫ u in -U..U, ‖mrtDyadicPolynomial b N (t + u)‖^2) ≤ A)
    (E : Set ℝ) (hE : E ⊆ Ioc (t-U) (t+U)) :
    (∫ s in E, ‖mrtDyadicPolynomial b N s‖^2) ≤ A := by
  have hc : Continuous (fun s => ‖mrtDyadicPolynomial b N s‖^2) :=
    (mrtExponentialPolynomial_continuous _ _ _).norm.pow 2
  have hab : t-U ≤ t+U := by linarith
  have he : (∫ u in -U..U, ‖mrtDyadicPolynomial b N (t + u)‖^2) =
      ∫ s in (t-U)..(t+U), ‖mrtDyadicPolynomial b N s‖^2 := by
    simpa only [sub_eq_add_neg, add_comm] using
      (intervalIntegral.integral_comp_add_left
        (fun s => ‖mrtDyadicPolynomial b N s‖^2) t (a := -U) (b := U))
  rw [he, intervalIntegral.integral_of_le hab] at hnear
  apply le_trans _ hnear
  exact setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hc.intervalIntegrable _ _))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hE)

end TwoPointCorrelations

end OAI
end U52_7

section U52_8
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma mrt_later_bin_prefactor_saving {η P Q : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 6)
    (k : ℕ) (hk : 2 ≤ k) (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P) :
    (64 * Real.exp 11 *
        (mrtResolution P Q η (k - 1) * Real.log (mrtBandUpper Q (k - 1)) + 1) *
        (mrtResolution P Q η k * Real.log (mrtBandUpper Q k) + 1) *
        (mrtResolution P Q η k / (η / (2 * (k : ℝ) ^ 2)))) *
        (mrtBandLower P Q k) ^ (-(η / (2 * (k : ℝ) ^ 2))) ≤
      P⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hy : 1 ≤ Real.log (Real.log Q) + 1 := by linarith [Real.log_nonneg hQ]
  have hηQ : 8192 ≤ η * Real.log Q := by
    have hh := mul_le_mul_of_nonneg_left hPQ hη.le
    nlinarith
  have hlarge := mrt_later_band_exponential_budget (P := P) (Q := Q) hη.le k hk
    (by linarith) hQ hηQ
  have hkpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hk1 (by norm_num)
  have hkp : (k : ℝ) ≤ (k : ℝ) ^ 2 * Real.log P := by
    have hh : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hpp : Real.log P ≤ (k : ℝ) ^ 2 * Real.log P := by
    have hh : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    nlinarith
  have hlogk : Real.log (k : ℝ) ≤ k :=
    (Real.log_le_sub_one_of_pos hk0).trans (by linarith)
  have hsave : 1024 * (k : ℝ) ^ 2 * Real.log P + Real.log P + 2 * Real.log (k : ℝ) ≤
      η * Real.log (mrtBandLower P Q k) / (2 * (k : ℝ) ^ 2) := by
    have hh := mul_le_mul_of_nonneg_right hkpow (by linarith : 0 ≤ Real.log P)
    have he : η * Real.log (mrtBandLower P Q k) / (2 * (k : ℝ) ^ 2) =
        2 * (η * Real.log (mrtBandLower P Q k) / (4 * (k : ℝ) ^ 2)) := by ring
    rw [he]
    nlinarith
  have hL0 : 0 < mrtBandLower P Q k := Real.exp_pos _
  calc
    _ ≤ Real.exp (1024 * (k : ℝ) ^ 2 * Real.log P) *
        (mrtBandLower P Q k) ^ (-(η / (2 * (k : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_right (mrt_actual_bin_prefactor hη hη' k hk hP0 hP hQ hbudget)
        (Real.rpow_nonneg hL0.le _)
    _ = Real.exp (1024 * (k : ℝ) ^ 2 * Real.log P -
        η * Real.log (mrtBandLower P Q k) / (2 * (k : ℝ) ^ 2)) := by
      rw [Real.rpow_def_of_pos hL0, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-Real.log P - 2 * Real.log (k : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = P⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log hP0,
        show Real.exp (2 * Real.log (k : ℝ)) = (Real.exp (Real.log (k : ℝ))) ^ 2 by
          simpa using Real.exp_nat_mul (Real.log (k : ℝ)) 2,
        Real.exp_log hk0]
      ring

theorem mrt_later_bin_moment_sum {η P Q τ : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hτ : 0 ≤ τ) :
    2 * ∑ b ∈ mrtLogBins (mrtResolution P Q η (j + 1))
        (mrtBandLower P Q (j + 1)) (mrtBandUpper Q (j + 1)),
      ((mrtLogBins (mrtResolution P Q η (j + 2))
        (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2))).card : ℝ) *
      ∑ k ∈ mrtLogBins (mrtResolution P Q η (j + 2))
        (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2)),
        mrtMixedBinCost η j τ
          (mrtPrimeLogLower (mrtResolution P Q η (j + 1)) b)
          (mrtPrimeLogLower (mrtResolution P Q η (j + 2)) k) ≤
      (τ + 1) * P⁻¹ * (((j : ℝ) + 2) ^ 2)⁻¹ := by
  have hresolution (k : ℕ) (hk : 1 ≤ k) : 2 ≤ mrtResolution P Q η k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    dsimp [mrtResolution]
    nlinarith [mrtBaseResolution_pos P Q η]
  have hh := mrt_actual_bin_moment_sum hη hη' j hP hQ hbudget
    (hresolution (j + 1) (by omega)) (hresolution (j + 2) (by omega)) hτ
  apply hh.trans
  have hs := mul_le_mul_of_nonneg_left
    (mrt_later_bin_prefactor_saving hη hη' (j + 2) (by omega) hP0 hP hQ hPQ hbudget)
    (show 0 ≤ τ + 1 by linarith)
  have hj : j + 2 - 1 = j + 1 := by omega
  simp only [hj, Nat.cast_add, Nat.cast_ofNat] at hs
  convert hs using 1 <;> ring

end TwoPointCorrelations

end OAI
end U52_8

section U52_9
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory
open scoped FourierTransform

lemma halasz_triangle_integral_function (N u v : ℝ) (hN : 0 < N) :
    (∫ x, halaszTriangleFunction N u v x) = halaszTriangleIntegral N u v := by
  have hz (x : ℝ) (hx : x ∉ Set.Ioc (N/2) (5*N/2)) :
      halaszTriangleFunction N u v x = 0 := by
    rw [Set.mem_Ioc, not_and_or] at hx
    rcases hx with hx | hx
    · simp only [not_lt] at hx
      simp only [halaszTriangleFunction, halasz_triangle_weight_left_zero N x hN hx,
        Complex.ofReal_zero, zero_mul]
    · apply halasz_triangle_function_zero N u v x hN
      intro hx'
      exact hx hx'.2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← intervalIntegral.integral_of_le (by linarith : N/2 ≤ 5*N/2)]
  have hc := halasz_triangle_function_continuous N u v hN
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (N/2) (3*N/2)) (hc.intervalIntegrable (3*N/2) (5*N/2))]
  unfold halaszTriangleIntegral
  congr 1
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : N/2 ≤ 3*N/2)] at hx
    unfold halaszTriangleFunction
    rw [halasz_triangle_weight_left N x hN hx]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : 3*N/2 ≤ 5*N/2)] at hx
    unfold halaszTriangleFunction
    rw [halasz_triangle_weight_right N x hN hx]

lemma halasz_log_phase_fourier (u ξ x : ℝ) :
    Complex.exp (((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I)*halaszLogPhase u 0 x =
      halaszLogPhase u (2*Real.pi*ξ) x := by
  unfold halaszLogPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem halasz_triangle_fourier (N u ξ : ℝ) (hN : 0 < N) :
    𝓕 (halaszTriangleFunction N u 0) ξ =
      halaszTriangleIntegral N u (2*Real.pi*ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he (x : ℝ) :
      Complex.exp (((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I) • halaszTriangleFunction N u 0 x =
        halaszTriangleFunction N u (2*Real.pi*ξ) x := by
    rw [smul_eq_mul]
    unfold halaszTriangleFunction
    rw [← mul_assoc, mul_comm _ (halaszTriangleWeight N x:ℂ), mul_assoc,
      halasz_log_phase_fourier]
  simp_rw [he]
  exact halasz_triangle_integral_function N u (2*Real.pi*ξ) hN

end TwoPointCorrelations

end OAI
end U52_9

section U52_10
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem halasz_band_near_actual_scale : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ τ M : ℝ, 0 ≤ M → |τ|+Real.log (2*N:ℕ)^8 ≤ 2*N →
      (∀ v:ℝ, |v| ≤ 2*N → M ≤ squaredDistance F (mrtArchimedeanTwist v) (2*N)) →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        Real.log (Real.log (2*N:ℕ))/10 →
      (∫ u in -((Real.log N)^(1/16:ℝ))..((Real.log N)^(1/16:ℝ)),
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F)
          N (τ+u)‖^2) ≤
        C*(Real.log P/Real.log Q+Real.exp (-M)+(Real.log N)^(-1/16:ℝ)) := by
  obtain ⟨C₁,hC₁,hnear⟩ := halasz_centered_typical_energy
  obtain ⟨C₂,hC₂,hdensity⟩ := mrt_typical_density
  refine ⟨48*Real.exp 1*C₂+C₁,by positivity,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hnear,hlog.eventually hdensity,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop 2]
    with N hnear hdensity hlogN hN2
  intro P Q J hP hPQ hQ hmax F hF1 hFm hFb τ M hM hτ hd hsmall
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have : NeZero N := ⟨by omega⟩
  have hs : Real.sqrt (Real.log N) ≤ (Real.log N)^(99/100:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hlogN (by norm_num)
  have hscale : (1/2:ℝ)*Real.exp ((Real.log N)^(199/200:ℝ)) ≤ N := by
    have hp := Real.rpow_le_self_of_one_le hlogN (show (199/200:ℝ)≤1 by norm_num)
    have he := Real.exp_le_exp.mpr hp
    rw [Real.exp_log hN0] at he
    nlinarith [Real.exp_pos ((Real.log N)^(199/200:ℝ))]
  have heq (n:ℕ) :
      mrtTypical univ (fun j:{j:ℕ // j∈(Icc 1 J:Finset ℕ)} => V j) n ↔
        mrtTypical (Icc 1 J) V n := by simp [mrtTypical]
  have hp := hdensity P Q J hP hPQ hQ
    (fun j hj => (hmax j hj).trans (Real.exp_le_exp.mpr hs)) (N+1) N hscale
  change (uniformFiniteLaw (Fin N)).probability
    (fun n => ¬mrtTypical univ
      (fun j:{j:ℕ // j∈(Icc 1 J:Finset ℕ)} => V j) (N+1+n.val)) ≤ _ at hp
  have hp' : (uniformFiniteLaw (Fin N)).probability
      (fun n => ¬mrtTypical (Icc 1 J) V (N+1+n.val)) ≤ C₂*Real.log P/Real.log Q := by
    simpa only [heq] using hp
  have hcount := halasz_typical_dyadic_density_bound (Icc 1 J) V _ hp'
  have hcube : 2*N ≤ N^3 := by
    have hs : 2 ≤ N^2 := by nlinarith
    calc
      2*N ≤ N^2*N := Nat.mul_le_mul_right N hs
      _ = N^3 := by ring
  have hh := hnear (2*N) (by omega) hcube F hF1 hFm hFb τ (2*N) M hM hτ hd hsmall
    (Icc 1 J) V
  have hR : 0 ≤ Real.log P/Real.log Q := div_nonneg
    (Real.log_nonneg (by linarith)) (by linarith)
  have hB : 0 ≤ Real.exp (-M)+(Real.log N)^(-1/16:ℝ) := by positivity
  have hA : 0 ≤ 48*Real.exp 1*C₂ := by positivity
  calc
    _ ≤ 48*Real.exp 1*(C₂*Real.log P/Real.log Q)+
        C₁*(Real.exp (-M)+(Real.log N)^(-1/16:ℝ)) := by
      apply hh.trans
      have hs' := mul_le_mul_of_nonneg_left hcount (show (0:ℝ)≤48*Real.exp 1 by positivity)
      simpa only [mul_div_assoc,add_comm] using add_le_add_right hs'
        (C₁*(Real.exp (-M)+(Real.log N)^(-1/16:ℝ)))
    _ = (48*Real.exp 1*C₂)*(Real.log P/Real.log Q)+
        C₁*(Real.exp (-M)+(Real.log N)^(-1/16:ℝ)) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg hA hB,mul_nonneg hC₁.le hR]

lemma halasz_center_window_room :
    ∀ᶠ N : ℕ in atTop,
      Real.log (2*N:ℕ)^8+(Real.log N)^(1/16:ℝ) ≤ N := by
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := (isLittleO_pow_exp_pos_mul_atTop 8 (b := 1) (by norm_num)).bound
    (show (0:ℝ)<1/512 by norm_num)
  filter_upwards [hlog.eventually hb,hlog.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop 2] with N hb hLN hN
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hLN0 : 0 ≤ Real.log (N:ℝ) := by linarith
  have hL2 : 0 ≤ Real.log (2*N:ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤2*N by omega))
  have hup : Real.log (2*N:ℕ) ≤ 2*Real.log (N:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num : (2:ℝ)≠0) hN0.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hp := pow_le_pow_left₀ hL2 hup 8
  norm_num [mul_pow] at hp
  have hpow : Real.log (N:ℝ) ≤ Real.log (N:ℝ)^8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hLN (show 1≤8 by norm_num)
  have hr := Real.rpow_le_self_of_one_le hLN (show (1/16:ℝ)≤1 by norm_num)
  rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤Real.log (N:ℝ)^8),
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_log hN0] at hb
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at ⊢
  nlinarith

theorem halasz_near_restricted_actual_scale : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ τ M : ℝ, 0 ≤ M →
      (∀ v:ℝ, |v| ≤ 2*N → M ≤ squaredDistance F (mrtArchimedeanTwist v) (2*N)) →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        Real.log (Real.log (2*N:ℕ))/10 →
      ∀ E : Set ℝ, E ⊆ Set.Ioc (-(N:ℝ)) N →
      E ⊆ Set.Ioc (τ-(Real.log N)^(1/16:ℝ)) (τ+(Real.log N)^(1/16:ℝ)) →
      (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
        C*(Real.log P/Real.log Q+Real.exp (-M)+(Real.log N)^(-1/16:ℝ)) := by
  obtain ⟨C,hC,hnear⟩ := halasz_band_near_actual_scale
  refine ⟨C,hC,?_⟩
  filter_upwards [hnear,halasz_center_window_room,eventually_ge_atTop 2] with N hnear hroom hN2
  intro P Q J hP hPQ hQ hmax F hF1 hFm hFb τ M hM hd hsmall E hEN hEt
  by_cases hE : E.Nonempty
  · obtain ⟨t,ht⟩ := hE
    have hN := hEN ht
    have hT := hEt ht
    have hτ : |τ| ≤ (N:ℝ)+(Real.log N)^(1/16:ℝ) := by
      apply abs_le.mpr
      constructor <;> linarith [hN.1,hN.2,hT.1,hT.2]
    have hroom' : |τ|+Real.log (2*N:ℕ)^8 ≤ 2*N := by linarith
    exact halasz_restricted_near_energy _ N τ ((Real.log N)^(1/16:ℝ)) _
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))) _)
      (hnear P Q J hP hPQ hQ hmax F hF1 hFm hFb τ M hM hroom' hd hsmall) E hEt
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simp only [MeasureTheory.setIntegral_empty]
    have hlogP : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
    positivity

end TwoPointCorrelations

end OAI
end U52_10

section U52_11
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

noncomputable def mrtLogPrimePolynomial (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (k : ℕ) : ℝ → ℂ :=
  mrtExponentialPolynomial (S.filter (fun p => mrtPrimeLogBin H p = k))
    (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ))

noncomputable def mrtLogSmallSet (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (K : Finset ℕ) (a : ℝ) : Set ℝ :=
  {t | ∀ k ∈ K, ‖mrtLogPrimePolynomial S F H k t‖ ≤
    Real.exp (-a*Real.log (mrtPrimeLogLower H k))}

noncomputable def mrtLogLargeSet (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (K : Finset ℕ) (a : ℝ) : Set ℝ :=
  {t | ∃ k ∈ K, Real.exp (-a*Real.log (mrtPrimeLogLower H k)) <
    ‖mrtLogPrimePolynomial S F H k t‖}

lemma mrt_log_prime_polynomial_continuous (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (k : ℕ) : Continuous (mrtLogPrimePolynomial S F H k) :=
  mrtExponentialPolynomial_continuous _ _ _

lemma mrt_log_small_set_measurable (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (K : Finset ℕ) (a : ℝ) :
    MeasurableSet (mrtLogSmallSet S F H K a) := by
  have he : mrtLogSmallSet S F H K a = ⋂ k ∈ K,
      {t | ‖mrtLogPrimePolynomial S F H k t‖ ≤
        Real.exp (-a*Real.log (mrtPrimeLogLower H k))} := by
    ext t
    simp [mrtLogSmallSet]
  rw [he]
  exact K.measurableSet_biInter (fun k _ =>
    (isClosed_le (mrt_log_prime_polynomial_continuous S F H k).norm continuous_const).measurableSet)

lemma mrt_log_large_set_measurable (S : Finset ℕ) (F : ℕ → ℂ)
    (H : ℝ) (K : Finset ℕ) (a : ℝ) :
    MeasurableSet (mrtLogLargeSet S F H K a) := by
  have he : mrtLogLargeSet S F H K a = ⋃ k ∈ K,
      {t | Real.exp (-a*Real.log (mrtPrimeLogLower H k)) <
        ‖mrtLogPrimePolynomial S F H k t‖} := by
    ext t
    simp [mrtLogLargeSet]
  rw [he]
  exact K.measurableSet_biUnion (fun k _ =>
    (isOpen_lt continuous_const (mrt_log_prime_polynomial_continuous S F H k).norm).measurableSet)

lemma mrt_log_bin_lower_gt_one {H P Q : ℝ} (hH : 2 ≤ H)
    (hP : 0 < P) (hlogP : 2 ≤ Real.log P) {k : ℕ}
    (hk : k ∈ mrtLogBins H P Q) : 1 < mrtPrimeLogLower H k := by
  have hl := mrt_log_bin_lower_endpoint (by linarith : 1 ≤ H) hP (mem_Icc.mp hk).1
  have he : Real.exp 1 ≤ Real.exp (-1)*P := by
    rw [show Real.exp (-1)*P = Real.exp (Real.log P-1) by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log hP]; ring]
    exact Real.exp_le_exp.mpr (by linarith)
  exact (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)).trans_le (he.trans hl)

lemma mrt_log_bin_prime_data (S : Finset ℕ) {H P Q : ℝ} (hH : 2 ≤ H)
    (hP : 0 < P) (hprime : ∀ p ∈ S, p.Prime)
    (hrange : ∀ p ∈ S, P ≤ (p:ℝ) ∧ (p:ℝ) ≤ Q) :
    (∀ p ∈ S, mrtPrimeLogBin H p ∈ mrtLogBins H P Q) ∧
    (∀ p ∈ S, mrtPrimeLogLower H (mrtPrimeLogBin H p) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ Real.exp (1/H)*mrtPrimeLogLower H (mrtPrimeLogBin H p)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    exact mrt_prime_log_bin_range (by linarith) hP (hrange p hp).1 (hrange p hp).2
  · intro p hp
    exact mrt_prime_log_bin_bounds (by linarith) (hprime p hp).one_le

end TwoPointCorrelations

end OAI
end U52_11

section U52_12
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Filter Asymptotics
open scoped FourierTransform

lemma halasz_triangle_decay (N u : ℝ) (hN : 0 < N) :
    (halaszTriangleFunction N u 0) =O[cocompact ℝ] (fun x : ℝ => |x|^(-2:ℝ)) := by
  apply IsBigO.of_bound 1
  filter_upwards [(isCompact_Icc : IsCompact (Set.Icc (N/2) (5*N/2))).compl_mem_cocompact] with x hx
  rw [halasz_triangle_function_zero N u 0 x hN hx, norm_zero]
  positivity

lemma halasz_triangle_fourier_decay (N u : ℝ) (hN : 0 < N) :
    (𝓕 (halaszTriangleFunction N u 0)) =O[cocompact ℝ] (fun x : ℝ => |x|^(-2:ℝ)) := by
  let R := max 1 (2*|u|/(Real.pi*N))
  apply IsBigO.of_bound (512/(N*(2*Real.pi)^2))
  filter_upwards [(isCompact_Icc : IsCompact (Set.Icc (-R) R)).compl_mem_cocompact] with ξ hx
  have hξ : R < |ξ| := by
    by_contra hn
    apply hx
    exact abs_le.mp (le_of_not_gt hn)
  have hξ0 : ξ ≠ 0 := by
    have h1 : 1 < |ξ| := (le_max_left _ _).trans_lt hξ
    exact abs_pos.mp (lt_trans zero_lt_one h1)
  have hpos : 0 < Real.pi*N := mul_pos Real.pi_pos hN
  have hlow : 2*|u| ≤ |ξ| *(Real.pi*N) :=
    (div_le_iff₀ hpos).mp ((le_max_right _ _).trans hξ.le)
  have hfar : 4*|u| ≤ N*|2*Real.pi*ξ| := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    nlinarith
  have hfreq : 2*Real.pi*ξ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ0
  rw [halasz_triangle_fourier N u ξ hN]
  apply (halasz_triangle_far N u (2*Real.pi*ξ) hN hfreq hfar).trans_eq
  have hg : ‖|ξ|^(-2:ℝ)‖ = 1/ξ^2 := by
    rw [Real.rpow_neg (abs_nonneg ξ) 2, Real.rpow_two, norm_inv, Real.norm_eq_abs,
      abs_pow, abs_abs, sq_abs]
    rw [one_div]
  rw [hg]
  ring

theorem halasz_triangle_poisson (N u : ℝ) (hN : 0 < N) :
    (∑' n : ℤ, halaszTriangleFunction N u 0 n) =
      ∑' k : ℤ, halaszTriangleIntegral N u (2*Real.pi*k) := by
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay
    (halasz_triangle_function_continuous N u 0 hN) (by norm_num : (1:ℝ)<2)
    (halasz_triangle_decay N u hN) (halasz_triangle_fourier_decay N u hN) 0
  simpa only [zero_add, fourier_coe_apply, mul_zero, neg_zero, Complex.ofReal_zero,
    zero_mul, zero_div, Complex.exp_zero, mul_one, halasz_triangle_fourier N u _ hN] using h

end TwoPointCorrelations

end OAI
end U52_12

section U52_13
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem halasz_sharp_near_actual_scale : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q → 1 ≤ J →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ τ M : ℝ, 0 ≤ M → |τ|+Real.log (2*N:ℕ)^8 ≤ 2*N →
      (∀ v:ℝ, |v| ≤ 2*N → M ≤ squaredDistance F (mrtArchimedeanTwist v) (2*N)) →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        Real.log (Real.log (2*N:ℕ))/10 →
      (∫ u in -((Real.log N)^(1/16:ℝ))..((Real.log N)^(1/16:ℝ)),
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F)
          N (τ+u)‖^2) ≤
        C*((Real.log P/Real.log Q)^2+Real.exp (-M)+(Real.log N)^(-1/32:ℝ)) := by
  obtain ⟨C₁,hC₁,hcenter⟩ := halasz_centered_prefix
  obtain ⟨C₂,hC₂,hprefix⟩ := mrt_typical_centered_prefix_density
  let D := 36*(halaszPrimePowerLogConstant+1)*Real.exp 8
  refine ⟨600*Real.pi*C₁^2+300*Real.pi*C₂^2+100*D^2,by positivity,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcenter,hprefix,mrt_band_near_renormalization,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop 2]
    with N hcenter hprefix hnear hL hN2
  intro P Q J hP hPQ hQ hJ hmax F hF1 hFm hFb τ M hM hτ hd hsmall
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let B := halaszTwistedFunction (mrtTypicalCoefficient (Icc 1 J) V F) τ
  have hcube : 2*N ≤ N^3 := by
    have hs : 2 ≤ N^2 := by nlinarith
    calc
      2*N ≤ N^2*N := Nat.mul_le_mul_right N hs
      _ = N^3 := by ring
  have hc := hcenter (2*N) (by omega) hcube F hF1 hFm hFb τ (2*N) M hM hτ hd
  have hp := hprefix P Q J hP hPQ hQ hmax F hFb τ
  have hR : 0 ≤ Real.log P/Real.log Q :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hD : 0 ≤ D := by dsimp [D,halaszPrimePowerLogConstant]; positivity
  have hn : ∀ u ∈ Set.Icc (-((Real.log N)^(1/16:ℝ))) ((Real.log N)^(1/16:ℝ)),
      ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean B u k -
        (halaszPowerPhase u k/(1+(-u:ℂ)*Complex.I))*halaszPhaseMean B 0 k‖ ≤
          (D*(Real.log N)^(-3/50:ℝ))*k := by
    intro u hu k hk
    exact hnear P Q J hQ hJ hmax F hF1 hFm hFb τ hsmall u (abs_le.mpr hu) k hk
  have hh := halasz_sharp_near_energy B (halaszTwistedFunction F τ) (by omega)
    C₁ C₂ D (Real.log N) M (Real.log P/Real.log Q) hC₁.le hC₂.le hD hL hR hc hp hn
  simpa only [B,halasz_twisted_dyadic] using hh

theorem halasz_sharp_near_restricted_actual_scale : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q → 1 ≤ J →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ τ M : ℝ, 0 ≤ M →
      (∀ v:ℝ, |v| ≤ 2*N → M ≤ squaredDistance F (mrtArchimedeanTwist v) (2*N)) →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        Real.log (Real.log (2*N:ℕ))/10 →
      ∀ E : Set ℝ, E ⊆ Set.Ioc (-(N:ℝ)) N →
      E ⊆ Set.Ioc (τ-(Real.log N)^(1/16:ℝ)) (τ+(Real.log N)^(1/16:ℝ)) →
      (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
        C*((Real.log P/Real.log Q)^2+Real.exp (-M)+(Real.log N)^(-1/32:ℝ)) := by
  obtain ⟨C,hC,hnear⟩ := halasz_sharp_near_actual_scale
  refine ⟨C,hC,?_⟩
  filter_upwards [hnear,halasz_center_window_room,eventually_ge_atTop 2] with N hnear hroom hN2
  intro P Q J hP hPQ hQ hJ hmax F hF1 hFm hFb τ M hM hd hsmall E hEN hEt
  by_cases hE : E.Nonempty
  · obtain ⟨t,ht⟩ := hE
    have hN := hEN ht
    have hT := hEt ht
    have hτ : |τ| ≤ (N:ℝ)+(Real.log N)^(1/16:ℝ) := by
      apply abs_le.mpr
      constructor <;> linarith [hN.1,hN.2,hT.1,hT.2]
    have hroom' : |τ|+Real.log (2*N:ℕ)^8 ≤ 2*N := by linarith
    exact halasz_restricted_near_energy _ N τ ((Real.log N)^(1/16:ℝ)) _
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))) _)
      (hnear P Q J hP hPQ hQ hJ hmax F hF1 hFm hFb τ M hM hroom' hd hsmall) E hEt
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simp only [MeasureTheory.setIntegral_empty]
    positivity

end TwoPointCorrelations

end OAI
end U52_13

section U52_14
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_finite_reciprocal_square_tail (S : Finset ℕ) {y : ℝ} (hy : 1 ≤ y)
    (hS : ∀ n ∈ S, y ≤ (n:ℝ)) : (∑ n ∈ S, 1/(n:ℝ)^2) ≤ 2/y := by
  let k := ⌈y⌉₊-1
  have hc : 1 ≤ ⌈y⌉₊ := by
    exact_mod_cast hy.trans (Nat.le_ceil y)
  have hk : k+1 = ⌈y⌉₊ := by dsimp [k]; omega
  have hsub : S ⊆ Ioo k (S.sup id+1) := by
    intro n hn
    have hcn : ⌈y⌉₊ ≤ n := Nat.ceil_le.mpr (hS n hn)
    exact mem_Ioo.mpr ⟨by dsimp [k]; omega, Nat.lt_succ_of_le (le_sup (f := id) hn)⟩
  calc
    _ ≤ ∑ n ∈ Ioo k (S.sup id+1), ((n:ℝ)^2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2/((k:ℝ)+1) := sum_Ioo_inv_sq_le (α := ℝ) k (S.sup id+1)
    _ = 2/(⌈y⌉₊:ℝ) := by
      have hkr : (k:ℝ)+1 = (⌈y⌉₊:ℝ) := by exact_mod_cast hk
      rw [hkr]
    _ ≤ 2/y := div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.le_ceil y)

lemma mrt_resolution_le_band_lower {P Q η : ℝ} (hP0 : 0 < P)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η)
    (j : ℕ) (hj : 1 ≤ j) : mrtResolution P Q η j ≤ mrtBandLower P Q j := by
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0:ℝ) < j := by linarith
  have hp1 : 1 ≤ P := by
    rw [← Real.exp_log hP0]
    exact Real.one_le_exp (by linarith)
  have hr := mrt_resolution_log_le hp1 hQ hη j hj
  have hl := mrt_log_band_lower_fourth P Q j hj (by linarith) hQ
  have hlogj := Real.log_le_sub_one_of_pos hj0
  have hj2 : 1 ≤ (j:ℝ)^2 := one_le_pow₀ hj1
  have hp := mul_nonneg (sub_nonneg.mpr hj2) (by linarith : 0 ≤ Real.log P-1)
  have hsq := sq_nonneg ((j:ℝ)-1)
  have hpow : (j:ℝ)^2 ≤ (j:ℝ)^4 := pow_le_pow_right₀ hj1 (by norm_num)
  have hprod := mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ Real.log P)
  have hlogs : Real.log (mrtResolution P Q η j) ≤ Real.log (mrtBandLower P Q j) := by
    nlinarith
  calc
    _ = Real.exp (Real.log (mrtResolution P Q η j)) :=
      (Real.exp_log (mrtResolution_pos P Q η hj)).symm
    _ ≤ Real.exp (Real.log (mrtBandLower P Q j)) := Real.exp_le_exp.mpr hlogs
    _ = _ := Real.exp_log (Real.exp_pos _)

lemma mrt_prime_extraction_error (S : Finset ℕ) {y H : ℝ} (hH : 2 ≤ H)
    (hHy : H ≤ y) (hS : ∀ n ∈ S, y ≤ (n:ℝ)) :
    (∑ n ∈ S, 1/(n:ℝ)^2)+(∑ n ∈ S, 1/(n:ℝ)^2)^2+2/H ≤ 6/H := by
  let A := ∑ n ∈ S, 1/(n:ℝ)^2
  have hA0 : 0 ≤ A := sum_nonneg (fun _ _ => by positivity)
  have hA : A ≤ 2/H := (mrt_finite_reciprocal_square_tail S (by linarith) hS).trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) hHy)
  have hA1 : A ≤ 1 := hA.trans ((div_le_one (by linarith : 0 < H)).mpr hH)
  have hs : A^2 ≤ A := by nlinarith
  change A+A^2+2/H ≤ 6/H
  have he : 6/H = 3*(2/H) := by ring
  rw [he]
  linarith

theorem mrt_prime_extraction_error_sum (V : ℕ → Finset ℕ) (J : ℕ)
    {P Q η : ℝ} (hP0 : 0 < P) (hP : 2 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) (hH : 2 ≤ mrtBaseResolution P Q η)
    (hrange : ∀ j ∈ Icc 1 J, ∀ p ∈ V j, mrtBandLower P Q j ≤ (p:ℝ)) :
    (∑ j ∈ Icc 1 J,
      ((∑ p ∈ V j, 1/(p:ℝ)^2)+(∑ p ∈ V j, 1/(p:ℝ)^2)^2+
        2/mrtResolution P Q η j)) ≤ 12*(mrtBaseResolution P Q η)⁻¹ := by
  have hres (j : ℕ) (hj : j ∈ Icc 1 J) : 2 ≤ mrtResolution P Q η j := by
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    have hs : 1 ≤ (j:ℝ)^2 := one_le_pow₀ hj1
    unfold mrtResolution
    nlinarith [mrtBaseResolution_pos P Q η]
  calc
    _ ≤ ∑ j ∈ Icc 1 J, 6/mrtResolution P Q η j := by
      apply sum_le_sum
      intro j hj
      exact mrt_prime_extraction_error (V j) (hres j hj)
        (mrt_resolution_le_band_lower hP0 hP hQ hη j (mem_Icc.mp hj).1) (hrange j hj)
    _ = 6*(∑ j ∈ Icc 1 J, (mrtResolution P Q η j)⁻¹) := by
      rw [mul_sum]
      simp only [div_eq_mul_inv]
    _ ≤ 6*(2*(mrtBaseResolution P Q η)⁻¹) :=
      mul_le_mul_of_nonneg_left (mrt_resolution_inverse_sum P Q η J) (by norm_num)
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U52_14

section U52_15
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

theorem mrt_first_log_class_energy {ι : Type*} (J : Finset ι) (V : ι → Finset ℕ)
    (hprime : ∀ j ∈ J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) V) {j : ι} (hj : j ∈ J)
    {P Q η : ℝ} (hP : 1 ≤ P) (hQ0 : 0 < Q) (hQ : 1 ≤ Real.log Q)
    (hη : 0 ≤ η) (hη' : η ≤ 1/12)
    (hH : 2 ≤ mrtBaseResolution P Q η)
    (hrange : ∀ p ∈ V j, P ≤ (p:ℝ) ∧ (p:ℝ) ≤ Q)
    {N : ℕ} (hN : 0 < N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in Ioc (-T) T ∩ mrtLogSmallSet (V j) F (mrtBaseResolution P Q η)
        (mrtLogBins (mrtBaseResolution P Q η) P Q) (mrtFrequencyExponent η 0),
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient J V F) N t‖^2) ≤
      2816*Real.exp 1*(T/N+1)*
        ((∑ p ∈ V j, 1/(p:ℝ)^2)+(∑ p ∈ V j, 1/(p:ℝ)^2)^2+
          2/mrtBaseResolution P Q η) +
      1024*Real.exp 2*(T*Q/N+1)*(mrtBaseResolution P Q η)⁻¹ := by
  let H := mrtBaseResolution P Q η
  let K := mrtLogBins H P Q
  let E := Ioc (-T) T ∩ mrtLogSmallSet (V j) F H K (mrtFrequencyExponent η 0)
  have hH0 : 0 < H := mrtBaseResolution_pos P Q η
  have hQ1 : 1 ≤ Q := by
    have hh := Real.one_le_exp (by linarith : 0 ≤ Real.log Q)
    simpa only [Real.exp_log hQ0] using hh
  have hdata := mrt_log_bin_prime_data (V j) hH (by linarith : 0 < P)
    (hprime j hj) hrange
  have hwidth := mrt_prime_log_width hH
  have hupper (k : ℕ) (hk : k ∈ K) : 2 ≤ (N:ℝ)/mrtPrimeLogLower H k := by
    have hkQ : mrtPrimeLogLower H k ≤ Q :=
      mrt_prime_log_lower_le_upper hH0 hQ1 (mem_Icc.mp hk).2
    exact (le_div_iff₀ (Real.exp_pos _)).mpr
      ((mul_le_mul_of_nonneg_left hkQ (by norm_num : (0:ℝ) ≤ 2)).trans hsize)
  have hb := mrt_general_typical_small_prime_energy J V hprime hdis hj K
    (mrtPrimeLogBin H) hdata.1 (mrtPrimeLogLower H) hN hwidth.1 hwidth.2.1 hdata.2
    (fun k _ => mrt_prime_log_lower_one hH0 k) hupper F hF hFb hT E
    inter_subset_left (fun k => Real.exp (-mrtFrequencyExponent η 0 *
      Real.log (mrtPrimeLogLower H k))) (fun k hk t ht => ht.2 k hk)
  have hs := mrt_first_bin_moment_sum (N := (N:ℝ)) (T := T) hη hη' hP hQ0 hQ hH
    (by exact_mod_cast hN) hT.le
  change (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient J V F) N t‖^2) ≤ _
  apply hb.trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by linarith [hwidth.2.2]) (by positivity)) hs

end TwoPointCorrelations

end OAI
end U52_15

section U52_16
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

noncomputable def mrtLaterLogClass (S₀ S₁ : Finset ℕ) (F : ℕ → ℂ)
    (P Q η : ℝ) (j : ℕ) (T : ℝ) : Set ℝ :=
  Ioc (-T) T ∩
    (mrtLogSmallSet S₁ F (mrtResolution P Q η (j+2))
      (mrtLogBins (mrtResolution P Q η (j+2))
        (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2)))
      (mrtFrequencyExponent η (j+1)) ∩
    mrtLogLargeSet S₀ F (mrtResolution P Q η (j+1))
      (mrtLogBins (mrtResolution P Q η (j+1))
        (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1)))
      (mrtFrequencyExponent η j))

theorem mrt_later_log_class_energy {ι : Type*} (J : Finset ι) (V : ι → Finset ℕ)
    (hprime : ∀ ν ∈ J, ∀ p ∈ V ν, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) V) {ν : ι} (hν : ν ∈ J)
    (S₀ : Finset ℕ) (hprime₀ : ∀ p ∈ S₀, p.Prime)
    {P Q η : ℝ} (hP0 : 0 < P) (hP : 2 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) (hPQ : Real.log P ≤ Real.log Q)
    (hη : 0 < η) (hη' : η ≤ 1/6)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (j : ℕ)
    (hrange₀ : ∀ p ∈ S₀, mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1))
    (hrange₁ : ∀ p ∈ V ν, mrtBandLower P Q (j+2) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+2))
    {N : ℕ} (hN : 0 < N) (F : ℕ → ℂ)
    (hF : Multiplicative F) (hFb : OneBounded F) {T : ℝ} (hT : 0 < T) :
    (∫ t in mrtLaterLogClass S₀ (V ν) F P Q η j T,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient J V F) N t‖^2) ≤
      2816*Real.exp 1*(T/N+1)*
        ((∑ p ∈ V ν, 1/(p:ℝ)^2)+(∑ p ∈ V ν, 1/(p:ℝ)^2)^2+
          2/mrtResolution P Q η (j+2)) +
      (T/N+1)*P⁻¹*(((j:ℝ)+2)^2)⁻¹ := by
  let H₀ := mrtResolution P Q η (j+1)
  let H₁ := mrtResolution P Q η (j+2)
  let B := mrtLogBins H₀ (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  let K := mrtLogBins H₁ (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2))
  let E := mrtLaterLogClass S₀ (V ν) F P Q η j T
  have hres (k : ℕ) (hk : 1 ≤ k) : 2 ≤ mrtResolution P Q η k := by
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hs : 1 ≤ (k:ℝ)^2 := one_le_pow₀ hk1
    unfold mrtResolution
    nlinarith [mrtBaseResolution_pos P Q η]
  have hH₀ : 2 ≤ H₀ := hres _ (by omega)
  have hH₁ : 2 ≤ H₁ := hres _ (by omega)
  have hlowlog (k : ℕ) (hk : 1 ≤ k) : 2 ≤ Real.log (mrtBandLower P Q k) := by
    have hh := mrt_log_band_lower_fourth P Q k hk (by linarith) hQ
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hp : 1 ≤ (k:ℝ)^4 := one_le_pow₀ hk1
    nlinarith
  have hd₁ := mrt_log_bin_prime_data (V ν) hH₁ (Real.exp_pos _)
    (hprime ν hν) hrange₁
  have hd₀ := mrt_log_bin_prime_data S₀ hH₀ (Real.exp_pos _) hprime₀ hrange₀
  have hwidth := mrt_prime_log_width hH₁
  have hY (b : ℕ) (hb : b ∈ B) : 1 < mrtPrimeLogLower H₀ b :=
    mrt_log_bin_lower_gt_one hH₀ (Real.exp_pos _) (hlowlog _ (by omega)) hb
  have hp₀ (b : ℕ) (_hb : b ∈ B) (p : ℕ)
      (hp : p ∈ S₀.filter (fun p => mrtPrimeLogBin H₀ p = b)) : p.Prime :=
    hprime₀ p (mem_filter.mp hp).1
  have hbin₀ (b : ℕ) (_hb : b ∈ B) (p : ℕ)
      (hp : p ∈ S₀.filter (fun p => mrtPrimeLogBin H₀ p = b)) :
      mrtPrimeLogLower H₀ b ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*mrtPrimeLogLower H₀ b := by
    have hx := hd₀.2 p (mem_filter.mp hp).1
    have hh := And.intro hx.1 (hx.2.trans (mul_le_mul_of_nonneg_right
      (mrt_prime_log_width hH₀).2.1 (Real.exp_pos _).le))
    simpa only [(mem_filter.mp hp).2] using hh
  have hEm : MeasurableSet E := measurableSet_Ioc.inter
    ((mrt_log_small_set_measurable _ _ _ _ _).inter
      (mrt_log_large_set_measurable _ _ _ _ _))
  have hb := mrt_general_typical_witnessed_energy J V hprime hdis hν K
    (mrtPrimeLogBin H₁) hd₁.1 (mrtPrimeLogLower H₁) hN hwidth.1 hwidth.2.1 hd₁.2
    (fun k _ => mrt_prime_log_lower_one (by linarith) k) F hF hFb B
    (fun b => S₀.filter (fun p => mrtPrimeLogBin H₀ p = b))
    (mrtPrimeLogLower H₀) hY hp₀ hbin₀
    (fun b => Real.exp (-mrtFrequencyExponent η j*Real.log (mrtPrimeLogLower H₀ b)))
    (fun _ _ => Real.exp_pos _) hT hEm inter_subset_left
    (fun k => Real.exp (-mrtFrequencyExponent η (j+1)*Real.log (mrtPrimeLogLower H₁ k)))
    (fun k hk t ht => ht.2.1 k hk) (fun t ht => by
      obtain ⟨b, hb, hl⟩ := ht.2.2
      exact ⟨b, hb, hl.le⟩)
  have hs := mrt_later_bin_moment_sum hη hη' j hP0 hP hQ hPQ hbudget hH
    (div_nonneg hT.le (Nat.cast_nonneg N))
  have hcost : (2 * ∑ b ∈ B, (K.card:ℝ) * ∑ k ∈ K,
      (Real.exp (-mrtFrequencyExponent η (j+1)*Real.log (mrtPrimeLogLower H₁ k)))^2 *
        ((16*Real.exp 10*(T/N+(2:ℝ)^(mrtAmplificationOrder ⌈mrtPrimeLogLower H₀ b⌉₊
          (mrtPrimeLogLower H₁ k)+1)*⌈mrtPrimeLogLower H₀ b⌉₊)*
          ((mrtAmplificationOrder ⌈mrtPrimeLogLower H₀ b⌉₊ (mrtPrimeLogLower H₁ k)).factorial:ℝ)^2)/
          (Real.exp (-mrtFrequencyExponent η j*Real.log (mrtPrimeLogLower H₀ b)))^
            (2*mrtAmplificationOrder ⌈mrtPrimeLogLower H₀ b⌉₊ (mrtPrimeLogLower H₁ k)))) ≤
      (T/N+1)*P⁻¹*(((j:ℝ)+2)^2)⁻¹ := hs
  change (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient J V F) N t‖^2) ≤ _
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith [hwidth.2.2]) (by positivity)) hcost)

end TwoPointCorrelations

end OAI
end U52_16

section U52_17
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszNearModes (R : ℝ) : Finset ℤ :=
  (Icc (-⌊R⌋) ⌊R⌋).erase 0

lemma halasz_mem_near_modes (R : ℝ) (k : ℤ) :
    k ∈ halaszNearModes R ↔ k ≠ 0 ∧ |(k:ℝ)| ≤ R := by
  unfold halaszNearModes
  simp only [mem_erase, mem_Icc]
  constructor
  · rintro ⟨hk,hlo,hhi⟩
    refine ⟨hk,abs_le.mpr ⟨?_,Int.le_floor.mp hhi⟩⟩
    have hh : -k ≤ ⌊R⌋ := by omega
    have hr := Int.le_floor.mp hh
    push_cast at hr
    linarith
  · rintro ⟨hk,hr⟩
    have hh := abs_le.mp hr
    refine ⟨hk,?_,Int.le_floor.mpr hh.2⟩
    have hneg : ((-k:ℤ):ℝ) ≤ R := by push_cast; linarith [hh.1]
    have hi := Int.le_floor.mpr hneg
    omega

lemma halasz_near_modes_card (R : ℝ) (hR : 0 ≤ R) :
    ((halaszNearModes R).card:ℝ) ≤ 2*R := by
  have hm : (0:ℤ) ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  have hz : (0:ℤ) ∈ Icc (-⌊R⌋) ⌊R⌋ := mem_Icc.mpr ⟨by omega,hm⟩
  have he := card_erase_add_one hz
  have hc := Int.card_Icc_of_le (a := -⌊R⌋) (b := ⌊R⌋) (by omega)
  have heR : ((halaszNearModes R).card:ℝ)+1 = ((Icc (-⌊R⌋) ⌊R⌋).card:ℝ) := by
    exact_mod_cast he
  have hcR : ((Icc (-⌊R⌋) ⌊R⌋).card:ℝ) = 2*(⌊R⌋:ℝ)+1 := by
    have hc' : ((Icc (-⌊R⌋) ⌊R⌋).card:ℤ) = 2*⌊R⌋+1 := by omega
    exact_mod_cast hc'
  have hf := Int.floor_le R
  linarith

end TwoPointCorrelations

end OAI
end U52_17

section U52_18
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem halasz_sharp_near_original_scale : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q → 1 ≤ J →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ X : ℕ, N ≤ 2*X → X ≤ N^3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ τ T M : ℝ, 0 ≤ M → |τ|+Real.log (2*N:ℕ)^8 ≤ T →
      (∀ v:ℝ, |v| ≤ T → M ≤ squaredDistance F (mrtArchimedeanTwist v) X) →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        Real.log (Real.log (2*N:ℕ))/10 →
      (∫ u in -((Real.log N)^(1/16:ℝ))..((Real.log N)^(1/16:ℝ)),
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F)
          N (τ+u)‖^2) ≤
        C*((Real.log P/Real.log Q)^2+Real.exp (-M)+(Real.log N)^(-1/32:ℝ)) := by
  obtain ⟨C₁,hC₁,hcenter⟩ := halasz_centered_prefix
  obtain ⟨C₂,hC₂,hprefix⟩ := mrt_typical_centered_prefix_density
  let D := 36*(halaszPrimePowerLogConstant+1)*Real.exp 8
  refine ⟨600*Real.pi*C₁^2+300*Real.pi*C₂^2+100*D^2,by positivity,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcenter,hprefix,mrt_band_near_renormalization,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop 2]
    with N hcenter hprefix hnear hL hN2
  intro P Q J hP hPQ hQ hJ hmax X hNX hXN F hF1 hFm hFb τ T M hM hτ hd hsmall
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let B := halaszTwistedFunction (mrtTypicalCoefficient (Icc 1 J) V F) τ
  have hc := hcenter X hNX hXN F hF1 hFm hFb τ T M hM hτ hd
  have hp := hprefix P Q J hP hPQ hQ hmax F hFb τ
  have hR : 0 ≤ Real.log P/Real.log Q :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hD : 0 ≤ D := by dsimp [D,halaszPrimePowerLogConstant]; positivity
  have hn : ∀ u ∈ Set.Icc (-((Real.log N)^(1/16:ℝ))) ((Real.log N)^(1/16:ℝ)),
      ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean B u k -
        (halaszPowerPhase u k/(1+(-u:ℂ)*Complex.I))*halaszPhaseMean B 0 k‖ ≤
          (D*(Real.log N)^(-3/50:ℝ))*k := by
    intro u hu k hk
    exact hnear P Q J hQ hJ hmax F hF1 hFm hFb τ hsmall u (abs_le.mpr hu) k hk
  have hh := halasz_sharp_near_energy B (halaszTwistedFunction F τ) (by omega)
    C₁ C₂ D (Real.log N) M (Real.log P/Real.log Q) hC₁.le hC₂.le hD hL hR hc hp hn
  simpa only [B,halasz_twisted_dyadic] using hh

end TwoPointCorrelations

end OAI
end U52_18

section U52_19
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

noncomputable def mrtLogFamilyBins (P Q η : ℝ) (r : ℕ) : Finset ℕ :=
  mrtLogBins (mrtResolution P Q η (r+1))
    (mrtBandLower P Q (r+1)) (mrtBandUpper Q (r+1))

noncomputable def mrtLogFamilyPolynomial (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    (P Q η : ℝ) (r k : ℕ) : ℝ → ℂ :=
  mrtLogPrimePolynomial (V (r+1)) F (mrtResolution P Q η (r+1)) k

noncomputable def mrtLogFamilyThreshold (P Q η : ℝ) (r k : ℕ) : ℝ :=
  Real.exp (-mrtFrequencyExponent η r *
    Real.log (mrtPrimeLogLower (mrtResolution P Q η (r+1)) k))

noncomputable def mrtFirstLogClass (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    (P Q η : ℝ) (r : ℕ) (T : ℝ) : Set ℝ :=
  Ioc (-T) T ∩ mrtFirstSmallBand (mrtLogFamilyBins P Q η)
    (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) r

lemma mrt_first_log_class_zero (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    {P Q η : ℝ} (hP : 0 < P) (hQ : 0 < Q) (T : ℝ) :
    mrtFirstLogClass V F P Q η 0 T =
      Ioc (-T) T ∩ mrtLogSmallSet (V 1) F (mrtBaseResolution P Q η)
        (mrtLogBins (mrtBaseResolution P Q η) P Q) (mrtFrequencyExponent η 0) := by
  ext t
  simp [mrtFirstLogClass, mrtFirstSmallBand, mrtSmallFrequencyBand, mrtLogFamilyBins,
    mrtLogFamilyPolynomial, mrtLogFamilyThreshold, mrtResolution_one,
    mrtBandLower_one _ _ hP, mrtBandUpper_one _ hQ, mrtLogSmallSet]

lemma mrt_first_log_class_succ_subset (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    (P Q η : ℝ) (j : ℕ) (T : ℝ) :
    mrtFirstLogClass V F P Q η (j+1) T ⊆
      mrtLaterLogClass (V (j+1)) (V (j+2)) F P Q η j T := by
  intro t ht
  obtain ⟨b, hb, hlarge⟩ := mrt_later_band_large_witness
    (mrtLogFamilyBins P Q η) (mrtLogFamilyPolynomial V F P Q η)
    (mrtLogFamilyThreshold P Q η) (by omega : 0 < j+1) ht.2
  have he : j+1-1 = j := by omega
  rw [he] at hb hlarge
  refine ⟨ht.1, ?_, b, hb, hlarge⟩
  intro k hk
  have hh := ht.2.1 k hk
  simpa only [mrtLogFamilyPolynomial, mrtLogFamilyThreshold, Nat.add_assoc] using hh

theorem mrt_log_partition_integral (V : ℕ → Finset ℕ) (J : ℕ)
    (F : ℕ → ℂ) (P Q η : ℝ) {N : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in -T..T, ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J) V F) N t‖^2) =
      (∫ t in Ioc (-T) T ∩ mrtNoSmallBand (mrtLogFamilyBins P Q η)
        (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) J,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J) V F) N t‖^2) +
      ∑ r ∈ range J, ∫ t in mrtFirstLogClass V F P Q η r T,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J) V F) N t‖^2 := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  exact mrt_frequency_partition_integral (mrtLogFamilyBins P Q η)
    (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η)
    (fun _ _ => mrt_log_prime_polynomial_continuous _ _ _ _) J measurableSet_Ioc
    (fun t => ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J) V F) N t‖^2)
    (mrt_continuous_square_integrable (mrtExponentialPolynomial_continuous _ _ _) hT
      (Subset.refl _))

end TwoPointCorrelations

end OAI
end U52_19

section U52_20
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def halaszIntegerSquareMass : ℝ := ∑' k : ℤ, 1/(k:ℝ)^2

lemma halasz_integer_square_mass_nonneg : 0 ≤ halaszIntegerSquareMass :=
  tsum_nonneg (fun _ => by positivity)

theorem halasz_triangle_poisson_bound (N u : ℝ) (hN : 0 < N) :
    ‖∑' n : ℤ, halaszTriangleFunction N u 0 n‖ ≤
      18600*N/(1+u^2) + (440/Real.pi)*Real.sqrt |u| +
        (512/(N*(2*Real.pi)^2))*halaszIntegerSquareMass := by
  let R := 2*|u|/(Real.pi*N)
  let S := halaszNearModes R
  let Z := 18600*N/(1+u^2)
  let B := 110*N/Real.sqrt |u|
  let C := 512/(N*(2*Real.pi)^2)
  let a : ℤ → ℝ := fun k => if k=0 then Z else 0
  let b : ℤ → ℝ := fun k => if k ∈ S then B else 0
  let c : ℤ → ℝ := fun k => C*(1/(k:ℝ)^2)
  have ha : Summable a := summable_of_ne_finset_zero (s := {0}) (by
    intro k hk
    dsimp [a]
    simp only [mem_singleton] at hk
    exact ite_eq_right hk)
  have hb : Summable b := summable_of_ne_finset_zero (s := S) (by
    intro k hk
    exact ite_eq_right hk)
  have hc : Summable c :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1<2)).mul_left C
  have hterm (k : ℤ) : ‖halaszTriangleIntegral N u (2*Real.pi*k)‖ ≤ a k+b k+c k := by
    by_cases hk : k=0
    · subst k
      simpa [a,b,c,Z,S,halasz_mem_near_modes] using halasz_triangle_zero N u hN
    have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    have hp : 0 < |(k:ℝ)| := abs_pos.mpr hkR
    have hv : 2*Real.pi*(k:ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hkR
    by_cases hs : k ∈ S
    · have hks := (halasz_mem_near_modes R k).mp hs
      have hu : u ≠ 0 := by
        intro hu
        subst u
        have hR : R=0 := by simp [R]
        rw [hR] at hks
        linarith [hks.2]
      have h := halasz_triangle_stationary_abs N u (2*Real.pi*k) hN hu
      have hcn : 0 ≤ c k := by dsimp [c,C]; positivity
      simpa only [a,b,ite_eq_right hk,ite_eq_left hs,zero_add] using h.trans (le_add_of_nonneg_right hcn)
    · have hout : R < |(k:ℝ)| := by
        by_contra hn
        exact hs ((halasz_mem_near_modes R k).mpr ⟨hk,le_of_not_gt hn⟩)
      have hfar : 4*|u| ≤ N*|2*Real.pi*(k:ℝ)| := by
        have hpN : 0 < Real.pi*N := mul_pos Real.pi_pos hN
        have hh := (div_lt_iff₀ hpN).mp hout
        rw [abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
        nlinarith
      have h := halasz_triangle_far N u (2*Real.pi*k) hN hv hfar
      have he : 512/(N*(2*Real.pi*(k:ℝ))^2) = c k := by dsimp [c,C]; ring
      simpa only [a,b,ite_eq_right hk,ite_eq_right hs,zero_add] using h.trans_eq he
  have hnorm : Summable (fun k : ℤ => ‖halaszTriangleIntegral N u (2*Real.pi*k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm ((ha.add hb).add hc)
  have hZA : (∑' k : ℤ, a k) = Z := by
    rw [tsum_eq_sum (s := {0}) (fun k hk => by
      dsimp [a]
      simp only [mem_singleton] at hk
      exact ite_eq_right hk)]
    simp [a]
  have hSB : (∑' k : ℤ, b k) = (S.card:ℝ)*B := by
    rw [tsum_eq_sum (s := S) (fun k hk => ite_eq_right hk)]
    simp
  have hTC : (∑' k : ℤ, c k) = C*halaszIntegerSquareMass := by
    exact tsum_mul_left
  have hcard : (S.card:ℝ) ≤ 2*R :=
    halasz_near_modes_card R (by dsimp [R]; positivity)
  have hmode : (2*R)*B = (440/Real.pi)*Real.sqrt |u| := by
    by_cases hu : u=0
    · subst u
      simp [R,B]
    have hsu : 0 < Real.sqrt |u| := Real.sqrt_pos.mpr (abs_pos.mpr hu)
    have he := Real.sq_sqrt (abs_nonneg u)
    dsimp [R,B]
    field_simp
    nlinarith
  rw [halasz_triangle_poisson N u hN]
  calc
    _ ≤ ∑' k : ℤ, ‖halaszTriangleIntegral N u (2*Real.pi*k)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℤ, (a k+b k+c k) := hnorm.tsum_le_tsum hterm ((ha.add hb).add hc)
    _ = Z+(S.card:ℝ)*B+C*halaszIntegerSquareMass := by
      rw [(ha.add hb).tsum_add hc,ha.tsum_add hb,hZA,hSB,hTC]
    _ ≤ Z+(2*R)*B+C*halaszIntegerSquareMass := by gcongr
    _ = _ := by rw [hmode]

end TwoPointCorrelations

end OAI
end U52_20

section U52_21
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

lemma halasz_center_window_quarter_room :
    ∀ᶠ N : ℕ in atTop,
      Real.log (2*N:ℕ)^8+(Real.log N)^(1/16:ℝ) ≤ (N:ℝ)/4 := by
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := (isLittleO_pow_exp_pos_mul_atTop 8 (b := 1) (by norm_num)).bound
    (show (0:ℝ)<1/2048 by norm_num)
  filter_upwards [hlog.eventually hb,hlog.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop 2] with N hb hLN hN
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hLN0 : 0 ≤ Real.log (N:ℝ) := by linarith
  have hL2 : 0 ≤ Real.log (2*N:ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤2*N by omega))
  have hup : Real.log (2*N:ℕ) ≤ 2*Real.log (N:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num : (2:ℝ)≠0) hN0.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hp := pow_le_pow_left₀ hL2 hup 8
  norm_num [mul_pow] at hp
  have hpow : Real.log (N:ℝ) ≤ Real.log (N:ℝ)^8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hLN (show 1≤8 by norm_num)
  have hr := Real.rpow_le_self_of_one_le hLN (show (1/16:ℝ)≤1 by norm_num)
  rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤Real.log (N:ℝ)^8),
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_log hN0] at hb
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at ⊢
  nlinarith

theorem halasz_sharp_near_original_restriction : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q → 1 ≤ J →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ X : ℕ, N ≤ 2*X → X ≤ N^3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ τ M : ℝ, 0 ≤ M →
      (∀ v:ℝ, |v| ≤ (N:ℝ)/2 → M ≤ squaredDistance F (mrtArchimedeanTwist v) X) →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        Real.log (Real.log (2*N:ℕ))/10 →
      ∀ E : Set ℝ, E ⊆ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4) →
      E ⊆ Set.Ioc (τ-(Real.log N)^(1/16:ℝ)) (τ+(Real.log N)^(1/16:ℝ)) →
      (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
        C*((Real.log P/Real.log Q)^2+Real.exp (-M)+(Real.log N)^(-1/32:ℝ)) := by
  obtain ⟨C,hC,hnear⟩ := halasz_sharp_near_original_scale
  refine ⟨C,hC,?_⟩
  filter_upwards [hnear,halasz_center_window_quarter_room,eventually_ge_atTop 2] with N hnear hroom hN2
  intro P Q J hP hPQ hQ hJ hmax X hNX hXN F hF1 hFm hFb τ M hM hd hsmall E hEN hEt
  by_cases hE : E.Nonempty
  · obtain ⟨t,ht⟩ := hE
    have hN := hEN ht
    have hT := hEt ht
    have hτ : |τ| ≤ (N:ℝ)/4+(Real.log N)^(1/16:ℝ) := by
      apply abs_le.mpr
      constructor <;> linarith [hN.1,hN.2,hT.1,hT.2]
    have hroom' : |τ|+Real.log (2*N:ℕ)^8 ≤ (N:ℝ)/2 := by linarith
    exact halasz_restricted_near_energy _ N τ ((Real.log N)^(1/16:ℝ)) _
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))) _)
      (hnear P Q J hP hPQ hQ hJ hmax X hNX hXN F hF1 hFm hFb τ ((N:ℝ)/2) M hM hroom' hd hsmall) E hEt
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simp only [MeasureTheory.setIntegral_empty]
    positivity

end TwoPointCorrelations

end OAI
end U52_21

section U52_22
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

noncomputable def mrtLogExtractionError (V : ℕ → Finset ℕ)
    (P Q η : ℝ) (j : ℕ) : ℝ :=
  (∑ p ∈ V j, 1/(p:ℝ)^2) + (∑ p ∈ V j, 1/(p:ℝ)^2)^2 +
    2/mrtResolution P Q η j

theorem mrt_log_class_energy (V : ℕ → Finset ℕ) (J : ℕ)
    (hprime : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) V)
    {P Q η : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η)
    (hrange : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j)
    {N : ℕ} (hN : 0 < N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) {r : ℕ} (hr : r ∈ range J) :
    (∫ t in mrtFirstLogClass V F P Q η r T,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) ≤
      2816*Real.exp 1*(T/N+1)*mrtLogExtractionError V P Q η (r+1) +
      (if r = 0 then
        1024*Real.exp 2*(T*Q/N+1)*(mrtBaseResolution P Q η)⁻¹ else 0) +
      (T/N+1)*P⁻¹*(((r:ℝ)+1)^2)⁻¹ := by
  have hp1 : 1 ≤ P := by
    rw [← Real.exp_log hP0]
    exact Real.one_le_exp (by linarith)
  have hlast : r+1 ∈ Finset.Icc 1 J := mem_Icc.mpr ⟨by omega, by have := mem_range.mp hr; omega⟩
  have hnon : 0 ≤ (T/N+1)*P⁻¹*(((r:ℝ)+1)^2)⁻¹ := by positivity
  by_cases hzero : r = 0
  · subst r
    have hrange1 : ∀ p ∈ V 1, P ≤ (p:ℝ) ∧ (p:ℝ) ≤ Q := by
      simpa only [mrtBandLower_one P Q hP0, mrtBandUpper_one Q hQ0] using hrange 1 hlast
    have hb := mrt_first_log_class_energy (Finset.Icc 1 J) V hprime hdis hlast hp1 hQ0 hQ
      hη.le hη' hH hrange1 hN hsize F hF hFb hT
    rw [mrt_first_log_class_zero V F hP0 hQ0]
    simp only [Nat.zero_add, ite_true, mrtLogExtractionError, mrtResolution_one]
    exact hb.trans (le_add_of_nonneg_right hnon)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have hprev : j+1 ∈ Finset.Icc 1 J := mem_Icc.mpr ⟨by omega, by have := mem_range.mp hr; omega⟩
    have hb := mrt_later_log_class_energy (Finset.Icc 1 J) V hprime hdis hlast
      (V (j+1)) (hprime (j+1) hprev) hP0 hP hQ hPQ hη (by linarith) hbudget hH j
      (hrange (j+1) hprev) (hrange (j+2) hlast) hN F hF hFb hT
    have hi : (∫ t in mrtFirstLogClass V F P Q η (j+1) T,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) ≤
        ∫ t in mrtLaterLogClass (V (j+1)) (V (j+2)) F P Q η j T,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2 :=
      setIntegral_mono_set
        (mrt_continuous_square_integrable (mrtExponentialPolynomial_continuous _ _ _)
          hT.le inter_subset_left)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (mrt_first_log_class_succ_subset V F P Q η j T))
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_one_ne_zero,
      ite_false, add_zero, mrtLogExtractionError, Nat.cast_add, Nat.cast_one, add_assoc, show (1:ℕ)+1 = 2 by decide,
      show (1:ℝ)+1 = 2 by norm_num] using hi.trans hb

end TwoPointCorrelations

end OAI
end U52_22

section U52_23
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtShortPrimeLargeCost (Y V T : ℝ) (r : ℕ) : ℝ :=
  (8*Real.exp 1*(T+((2*⌈Y⌉₊)^r:ℕ))*(r.factorial:ℝ)*(2/Y)^r)/V^(2*r)

theorem mrt_short_prime_large_measure (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) {Y V T : ℝ} (hY : 1 < Y)
    (hbin : ∀ p ∈ S, Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y)
    (F : ℕ → ℂ) (hF : OneBounded F) (r : ℕ) (hT : 0 < T) (hV : 0 < V)
    {E : Set ℝ} (hE : MeasurableSet E) (hET : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖mrtExponentialPolynomial S
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖) :
    (∫ _t in E, (1:ℝ)) ≤ mrtShortPrimeLargeCost Y V T r := by
  have hcap (p : ℕ) (hp : p ∈ S) : p ≤ 2*⌈Y⌉₊ := by
    have hh := (hbin p hp).2.trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil Y) (by norm_num : (0:ℝ) ≤ 2))
    exact_mod_cast hh
  have hmass : (∑ p ∈ S, ‖F p/(p:ℂ)‖^2) ≤ 2/Y := by
    calc
      _ ≤ ∑ p ∈ S, 1/(p:ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        rw [norm_div, Complex.norm_natCast, div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact (pow_le_pow_left₀ (norm_nonneg _) (hF p (hprime p hp).pos) 2).trans_eq
          (by norm_num)
      _ ≤ _ := mrt_finite_reciprocal_square_tail S hY.le (fun p hp => (hbin p hp).1)
  have hm := mrt_prime_large_set_measure S (fun p => F p/(p:ℂ)) (2*⌈Y⌉₊) r
    hprime hcap hT hV hE hET hlarge
  apply hm.trans
  unfold mrtShortPrimeLargeCost
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _)) hmass r) (by positivity)

theorem mrt_no_small_log_measure (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (J j : ℕ) (hj : j < J)
    {P Q η : ℝ} (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hres : 2 ≤ mrtBaseResolution P Q η)
    (hprime : ∀ p ∈ V (j+1), p.Prime)
    (hrange : ∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) (r : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ _t in Set.Ioc (-T) T ∩ mrtNoSmallBand (mrtLogFamilyBins P Q η)
      (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) J, (1:ℝ)) ≤
      ∑ k ∈ mrtLogFamilyBins P Q η j,
        mrtShortPrimeLargeCost (mrtPrimeLogLower (mrtResolution P Q η (j+1)) k)
          (mrtLogFamilyThreshold P Q η j k) T r := by
  let H := mrtResolution P Q η (j+1)
  let K := mrtLogFamilyBins P Q η j
  let E := Set.Ioc (-T) T ∩ mrtNoSmallBand (mrtLogFamilyBins P Q η)
    (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) J
  let B := fun k => {t | mrtLogFamilyThreshold P Q η j k <
    ‖mrtLogFamilyPolynomial V F P Q η j k t‖}
  have hH : 2 ≤ H := by
    have hj1 : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    have hs : 1 ≤ ((j+1:ℕ):ℝ)^2 := one_le_pow₀ hj1
    dsimp [H, mrtResolution]
    nlinarith [mrtBaseResolution_pos P Q η]
  have hd := mrt_log_bin_prime_data (V (j+1)) hH (Real.exp_pos _) hprime hrange
  have hl : 2 ≤ Real.log (mrtBandLower P Q (j+1)) := by
    have hp := mrt_log_band_lower_fourth P Q (j+1) (by omega) (by linarith) hQ
    have hj1 : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    have hs : 1 ≤ ((j+1:ℕ):ℝ)^4 := one_le_pow₀ hj1
    nlinarith
  have hE : MeasurableSet E := measurableSet_Ioc.inter
    (mrt_no_small_band_measurable _ _ _
      (fun _ _ => mrt_log_prime_polynomial_continuous _ _ _ _) _)
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) E := by
    have hh := mrt_continuous_square_integrable
      (F := fun _ : ℝ => (1:ℂ)) (E := E) continuous_const hT.le Set.inter_subset_left
    simpa only [norm_one, one_pow] using hh
  have hc := mrt_nonnegative_integral_cover K B
    (fun k _ => (isOpen_lt continuous_const
      (mrt_log_prime_polynomial_continuous _ _ _ _).norm).measurableSet)
    hE (fun _ => (1:ℝ)) hi (fun _ _ => by norm_num) (fun t ht =>
      mrt_no_small_band_large_witness (mrtLogFamilyBins P Q η)
        (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) hj ht.2)
  apply hc.trans
  apply sum_le_sum
  intro k hk
  have hY : 1 < mrtPrimeLogLower H k :=
    mrt_log_bin_lower_gt_one hH (Real.exp_pos _) hl hk
  apply mrt_short_prime_large_measure
    ((V (j+1)).filter (fun p => mrtPrimeLogBin H p = k))
    (fun p hp => hprime p (mem_filter.mp hp).1) hY
    (fun p hp => by
      have hh := hd.2 p (mem_filter.mp hp).1
      have hu := hh.2.trans (mul_le_mul_of_nonneg_right
        (mrt_prime_log_width hH).2.1 (Real.exp_pos _).le)
      simpa only [(mem_filter.mp hp).2] using And.intro hh.1 hu)
    F hF r hT (Real.exp_pos _) (hE.inter
      ((isOpen_lt continuous_const
        (mrt_log_prime_polynomial_continuous _ _ _ _).norm).measurableSet))
    (Set.inter_subset_left.trans Set.inter_subset_left) (fun t ht => ht.2.le)

end TwoPointCorrelations

end OAI
end U52_23

section U52_24
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszTriangleSupport (N : ℝ) : Finset ℕ :=
  range (⌈5*N/2⌉₊+1)

lemma halasz_triangle_nat_zero (N u : ℝ) (hN : 0 < N) (n : ℕ)
    (hn : n ∉ halaszTriangleSupport N) :
    halaszTriangleFunction N u 0 n = 0 := by
    have hnat : ⌈5*N/2⌉₊ < n := by simpa [halaszTriangleSupport] using hn
    have hreal : (⌈5*N/2⌉₊:ℝ) < n := by exact_mod_cast hnat
    unfold halaszTriangleFunction
    rw [halasz_triangle_weight_right_zero N n hN ((Nat.le_ceil _).trans hreal.le),
      Complex.ofReal_zero,zero_mul]
lemma halasz_triangle_neg_zero (N u : ℝ) (hN : 0 < N) (n : ℕ) :
    halaszTriangleFunction N u 0 (-(n+1:ℝ)) = 0 := by
    unfold halaszTriangleFunction
    rw [halasz_triangle_weight_left_zero N _ hN (by
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith),Complex.ofReal_zero,zero_mul]

lemma halasz_triangle_finite_sum (N u : ℝ) (hN : 0 < N) :
    (∑' n : ℤ, halaszTriangleFunction N u 0 n) =
      ∑ n ∈ halaszTriangleSupport N, halaszTriangleFunction N u 0 n := by
  have hn := halasz_triangle_nat_zero N u hN
  have hs : Summable (fun n : ℕ => halaszTriangleFunction N u 0 n) :=
    summable_of_ne_finset_zero hn
  have hneg : (fun n : ℕ => halaszTriangleFunction N u 0 (-(n+1:ℝ))) = 0 := by
    funext n
    exact halasz_triangle_neg_zero N u hN n
  have hsn : Summable (fun n : ℕ => halaszTriangleFunction N u 0 (-(n+1:ℝ))) := by
    rw [hneg]
    exact summable_zero
  have he := tsum_of_nat_of_neg_add_one (f := fun n : ℤ =>
    halaszTriangleFunction N u 0 n) (by simpa only [Int.cast_natCast] using hs)
    (by simpa only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one] using hsn)
  simp only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one] at he
  rw [hneg] at he
  simp only [Pi.zero_def,tsum_zero,add_zero] at he
  exact he.trans (tsum_eq_sum hn)

lemma halasz_triangle_polynomial (N t : ℝ) (hN : 0 < N) :
    mrtExponentialPolynomial (halaszTriangleSupport N)
      (fun n => (halaszTriangleWeight N n:ℂ)) (fun n => -Real.log n) t =
      ∑' n : ℤ, halaszTriangleFunction N (-t) 0 n := by
  rw [halasz_triangle_finite_sum N (-t) hN]
  unfold mrtExponentialPolynomial
  apply sum_congr rfl
  intro n _
  unfold halaszTriangleFunction halaszLogPhase
  congr 2
  push_cast
  ring

theorem halasz_integer_kernel (N t : ℝ) (hN : 0 < N) :
    ‖mrtExponentialPolynomial (halaszTriangleSupport N)
      (fun n => (halaszTriangleWeight N n:ℂ)) (fun n => -Real.log n) t‖ ≤
      18600*N/(1+t^2) + (440/Real.pi)*Real.sqrt |t| +
        (512/(N*(2*Real.pi)^2))*halaszIntegerSquareMass := by
  rw [halasz_triangle_polynomial N t hN]
  simpa only [neg_sq,abs_neg] using halasz_triangle_poisson_bound N (-t) hN

end TwoPointCorrelations

end OAI
end U52_24

section U52_25
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem halasz_typical_near_original_restriction : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 < Real.log P → 1 ≤ J →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ X : ℕ, N ≤ 2*X → X ≤ N^3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → (∀ a b, 0<a → 0<b → F (a*b)=F a*F b) → OneBounded F →
      ∀ τ M : ℝ, 0 ≤ M →
      (∀ v:ℝ, |v| ≤ (N:ℝ)/2 → M ≤ squaredDistance F (mrtArchimedeanTwist v) X) →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        Real.log (Real.log (2*N:ℕ))/10 →
      ∀ E : Set ℝ, E ⊆ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4) →
      E ⊆ Set.Ioc (τ-(Real.log N)^(1/16:ℝ)) (τ+(Real.log N)^(1/16:ℝ)) →
      (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
        C*(Real.exp (-4*M/5)+(Real.log N)^(-1/32:ℝ)) := by
  obtain ⟨C,hC,hnear⟩ := halasz_typical_near_actual
  refine ⟨C,hC,?_⟩
  filter_upwards [hnear,halasz_center_window_quarter_room,eventually_ge_atTop 2] with N hnear hroom hN2
  intro P Q J hP hPQ hlogP hJ hmax X _hNX hXN F hF1 hFm hFb τ M hM hd hsmall E hEN hEt
  by_cases hE : E.Nonempty
  · obtain ⟨t,ht⟩ := hE
    have hN := hEN ht
    have hT := hEt ht
    have hτ : |τ| ≤ (N:ℝ)/4+(Real.log N)^(1/16:ℝ) := by
      apply abs_le.mpr
      constructor <;> linarith [hN.1,hN.2,hT.1,hT.2]
    have hroom' : |τ|+Real.log (2*N:ℕ)^8 ≤ (N:ℝ)/2 := by linarith
    exact halasz_restricted_near_energy _ N τ ((Real.log N)^(1/16:ℝ)) _
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))) _)
      (hnear P Q J hP hPQ hlogP hJ hmax F hF1 hFm hFb X τ ((N:ℝ)/2) M hXN hM hroom' hd hsmall) E hEt
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simp only [MeasureTheory.setIntegral_empty]
    positivity

end TwoPointCorrelations

end OAI
end U52_25

section U52_26
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

lemma mrt_sum_range_succ (f : ℕ → ℝ) (J : ℕ) :
    (∑ r ∈ range J, f (r+1)) = ∑ j ∈ Finset.Icc 1 J, f j := by
  rw [range_eq_Ico, sum_Ico_add' f 0 J 1]
  simp only [Nat.zero_add, Finset.Ico_add_one_right_eq_Icc]

lemma mrt_shifted_inverse_square_sum (J : ℕ) :
    (∑ r ∈ range J, (((r:ℝ)+1)^2)⁻¹) ≤ 2 := by
  have he : Finset.Icc 1 J = Finset.Ioo 0 (J+1) := by ext j; simp; omega
  have hs := mrt_sum_range_succ (fun j => ((j:ℝ)^2)⁻¹) J
  simp only [Nat.cast_add, Nat.cast_one] at hs
  rw [hs, he]
  simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (J+1)

theorem mrt_small_log_class_sum (V : ℕ → Finset ℕ) (J : ℕ)
    (hprime : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) V)
    {P Q η : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η)
    (hrange : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j)
    {N : ℕ} (hN : 0 < N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) :
    (∑ r ∈ range J, ∫ t in mrtFirstLogClass V F P Q η r T,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) ≤
      33792*Real.exp 1*(T/N+1)*(mrtBaseResolution P Q η)⁻¹ +
      1024*Real.exp 2*(T*Q/N+1)*(mrtBaseResolution P Q η)⁻¹ +
      2*(T/N+1)*P⁻¹ := by
  let C := 2816*Real.exp 1*(T/N+1)
  let D := (T/N+1)*P⁻¹
  let B := 1024*Real.exp 2*(T*Q/N+1)*(mrtBaseResolution P Q η)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have herr : (∑ r ∈ range J, mrtLogExtractionError V P Q η (r+1)) ≤
      12*(mrtBaseResolution P Q η)⁻¹ := by
    rw [mrt_sum_range_succ]
    exact mrt_prime_extraction_error_sum V J hP0 hP hQ hη.le hH
      (fun j hj p hp => (hrange j hj p hp).1)
  have hone : (∑ r ∈ range J, if r = 0 then B else 0) ≤ B := by
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact hB
  calc
    _ ≤ ∑ r ∈ range J, (C*mrtLogExtractionError V P Q η (r+1) +
        (if r = 0 then B else 0) + D*(((r:ℝ)+1)^2)⁻¹) := by
      apply sum_le_sum
      intro r hr
      exact mrt_log_class_energy V J hprime hdis hP0 hQ0 hP hQ hPQ hη hη'
        hbudget hH hrange hN hsize F hF hFb hT hr
    _ = C*(∑ r ∈ range J, mrtLogExtractionError V P Q η (r+1)) +
        (∑ r ∈ range J, if r = 0 then B else 0) +
        D*(∑ r ∈ range J, (((r:ℝ)+1)^2)⁻¹) := by
      simp only [sum_add_distrib, mul_sum]
    _ ≤ C*(12*(mrtBaseResolution P Q η)⁻¹) + B + D*2 := add_le_add (add_le_add (mul_le_mul_of_nonneg_left herr hC) hone)
        (mul_le_mul_of_nonneg_left (mrt_shifted_inverse_square_sum J) hD)
    _ = _ := by dsimp [C, D, B]; ring

theorem mrt_log_energy_partition_bound (V : ℕ → Finset ℕ) (J : ℕ)
    (hprime : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) V)
    {P Q η : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η)
    (hrange : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j)
    {N : ℕ} (hN : 0 < N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) ≤
      (∫ t in Ioc (-T) T ∩ mrtNoSmallBand (mrtLogFamilyBins P Q η)
        (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) J,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) +
      (33792*Real.exp 1*(T/N+1)*(mrtBaseResolution P Q η)⁻¹ +
      1024*Real.exp 2*(T*Q/N+1)*(mrtBaseResolution P Q η)⁻¹ +
      2*(T/N+1)*P⁻¹) := by
  rw [mrt_log_partition_integral V J F P Q η hT.le]
  exact add_le_add le_rfl (mrt_small_log_class_sum V J hprime hdis hP0 hQ0 hP hQ hPQ
    hη hη' hbudget hH hrange hN hsize F hF hFb hT)

end TwoPointCorrelations

end OAI
end U52_26

section U52_27
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical

noncomputable def mrtShortPrimeSampleCost (Y V T : ℝ) (r : ℕ) : ℝ :=
  (8*Real.exp 1*(T+1+((2*⌈Y⌉₊)^r:ℕ)) *
    (2+(Real.log ((2*⌈Y⌉₊)^r:ℕ))^2) * (r.factorial:ℝ)*(2/Y)^r)/V^(2*r)

theorem mrt_short_prime_large_samples (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) {Y V T : ℝ} (hY : 1 < Y)
    (hbin : ∀ p ∈ P, Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y)
    (F : ℕ → ℂ) (hF : OneBounded F) (r : ℕ) (hT : 0 ≤ T) (hV : 0 < V)
    (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t ≠ s → 1 ≤ |t-s|)
    (hlarge : ∀ t ∈ S, V ≤ ‖mrtExponentialPolynomial P
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖) :
    (S.card:ℝ) ≤ mrtShortPrimeSampleCost Y V T r := by
  have hcap (p : ℕ) (hp : p ∈ P) : p ≤ 2*⌈Y⌉₊ := by
    have hh := (hbin p hp).2.trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil Y) (by norm_num : (0:ℝ) ≤ 2))
    exact_mod_cast hh
  have hmass : (∑ p ∈ P, ‖F p/(p:ℂ)‖^2) ≤ 2/Y := by
    calc
      _ ≤ ∑ p ∈ P, 1/(p:ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        rw [norm_div, Complex.norm_natCast, div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact (pow_le_pow_left₀ (norm_nonneg _) (hF p (hprime p hp).pos) 2).trans_eq
          (by norm_num)
      _ ≤ _ := mrt_finite_reciprocal_square_tail P hY.le (fun p hp => (hbin p hp).1)
  apply (mrt_prime_large_values P (fun p => F p/(p:ℂ)) (2*⌈Y⌉₊) r
    hprime hcap S hT hV hS hsep hlarge).trans
  unfold mrtShortPrimeSampleCost
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _)) hmass r) (by positivity)

theorem mrt_no_small_log_samples (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (J j : ℕ) (hj : j < J)
    {P Q η : ℝ} (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hres : 2 ≤ mrtBaseResolution P Q η)
    (hprime : ∀ p ∈ V (j+1), p.Prime)
    (hrange : ∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) (r : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t ≠ s → 1 ≤ |t-s|)
    (hno : ∀ t ∈ S, t ∈ mrtNoSmallBand (mrtLogFamilyBins P Q η)
      (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) J) :
    (S.card:ℝ) ≤ ∑ k ∈ mrtLogFamilyBins P Q η j,
      mrtShortPrimeSampleCost (mrtPrimeLogLower (mrtResolution P Q η (j+1)) k)
        (mrtLogFamilyThreshold P Q η j k) T r := by
  let H := mrtResolution P Q η (j+1)
  let K := mrtLogFamilyBins P Q η j
  let S' := fun k => S.filter (fun t => mrtLogFamilyThreshold P Q η j k <
    ‖mrtLogFamilyPolynomial V F P Q η j k t‖)
  have hH : 2 ≤ H := by
    have hj1 : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    have hs : 1 ≤ ((j+1:ℕ):ℝ)^2 := one_le_pow₀ hj1
    dsimp [H, mrtResolution]
    nlinarith [mrtBaseResolution_pos P Q η]
  have hd := mrt_log_bin_prime_data (V (j+1)) hH (Real.exp_pos _) hprime hrange
  have hl : 2 ≤ Real.log (mrtBandLower P Q (j+1)) := by
    have hp := mrt_log_band_lower_fourth P Q (j+1) (by omega) (by linarith) hQ
    have hj1 : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    have hs : 1 ≤ ((j+1:ℕ):ℝ)^4 := one_le_pow₀ hj1
    nlinarith
  have hcover : S ⊆ K.biUnion S' := by
    intro t ht
    obtain ⟨k,hk,htk⟩ := mrt_no_small_band_large_witness
      (mrtLogFamilyBins P Q η) (mrtLogFamilyPolynomial V F P Q η)
      (mrtLogFamilyThreshold P Q η) hj (hno t ht)
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨ht,htk⟩⟩
  have hcard : (S.card:ℝ) ≤ ∑ k ∈ K, ((S' k).card:ℝ) := by
    exact_mod_cast (card_le_card hcover).trans (card_biUnion_le)
  apply hcard.trans
  apply sum_le_sum
  intro k hk
  have hY : 1 < mrtPrimeLogLower H k :=
    mrt_log_bin_lower_gt_one hH (Real.exp_pos _) hl hk
  apply mrt_short_prime_large_samples
    ((V (j+1)).filter (fun p => mrtPrimeLogBin H p = k))
    (fun p hp => hprime p (mem_filter.mp hp).1) hY
    (fun p hp => by
      have hh := hd.2 p (mem_filter.mp hp).1
      have hu := hh.2.trans (mul_le_mul_of_nonneg_right
        (mrt_prime_log_width hH).2.1 (Real.exp_pos _).le)
      simpa only [(mem_filter.mp hp).2] using And.intro hh.1 hu)
    F hF r hT (Real.exp_pos _) (S' k)
    (fun t ht => hS t (mem_filter.mp ht).1)
    (fun t ht s hs hts => hsep t (mem_filter.mp ht).1 s (mem_filter.mp hs).1 hts)
    (fun _ ht => (mem_filter.mp ht).2.le)

end TwoPointCorrelations

end OAI
end U52_27

section U52_28
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszSparseKernelError (M T : ℝ) : ℝ :=
  (440/Real.pi)*Real.sqrt (2*T) +
    (512/(M*(2*Real.pi)^2))*halaszIntegerSquareMass

lemma halasz_triangle_dyadic_member (M : ℝ) (hM : 0 < M) (n : ℕ)
    (hn : n ∈ Ioc ⌊M⌋₊ ⌊2*M⌋₊) :
    n ∈ halaszTriangleSupport M ∧ 1 ≤ halaszTriangleWeight M n := by
  have hlow : M < n := (Nat.floor_lt hM.le).mp (mem_Ioc.mp hn).1
  have hu : (n:ℝ) ≤ 2*M :=
    (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
  refine ⟨?_,halasz_triangle_weight_dyadic M n hM ⟨hlow.le,hu⟩⟩
  apply mem_range.mpr
  change n < ⌈5*M/2⌉₊+1
  apply Nat.lt_succ_of_le
  exact_mod_cast (show (n:ℝ) ≤ (⌈5*M/2⌉₊:ℝ) from
    (hu.trans (by linarith)).trans (Nat.le_ceil (5*M/2)))

lemma halasz_integer_kernel_on_samples (M T : ℝ) (hM : 0 < M) (_hT : 0 ≤ T)
    (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T) :
    ∀ t ∈ S, ∀ s ∈ S,
      ‖mrtExponentialPolynomial (halaszTriangleSupport M)
        (fun n => (halaszTriangleWeight M n:ℂ)) (fun n => -Real.log n) (t-s)‖ ≤
      (18600*M)/(1+(t-s)^2)+halaszSparseKernelError M T := by
  intro t ht s hs
  apply (halasz_integer_kernel M (t-s) hM).trans
  have hts : |t-s| ≤ 2*T := by
    have hh := abs_sub t s
    linarith [hS t ht,hS s hs]
  have hroot := Real.sqrt_le_sqrt hts
  dsimp [halaszSparseKernelError]
  rw [← add_assoc]
  gcongr

theorem halasz_sparse_cofactor_energy (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) {T : ℝ} (hT : 0 ≤ T)
    (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) :
    (∑ t ∈ S, ‖mrtCofactorPolynomial P F N a t‖^2) ≤
      (148800*((N:ℝ)/a)+(S.card:ℝ)*halaszSparseKernelError ((N:ℝ)/a) T)*(2*a/N) := by
  have hM : 0 < (N:ℝ)/a := lt_of_lt_of_le (by norm_num) hx
  have he : (2*N:ℝ)/a = 2*((N:ℝ)/a) := by ring
  have hmem (n : ℕ) (hn : n ∈ Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊) :=
    halasz_triangle_dyadic_member ((N:ℝ)/a) hM n (by rwa [he] at hn)
  have h := mrt_sparse_cofactor_energy P F hF N ha hx
    (halaszTriangleSupport ((N:ℝ)/a)) (fun n hn => (hmem n hn).1)
    (fun n => halaszTriangleWeight ((N:ℝ)/a) n) (fun n _ => halasz_triangle_weight_nonneg _ n)
    (fun n hn => (hmem n hn).2) S hsep
    (by positivity : 0 ≤ 18600*((N:ℝ)/a))
    (by
      dsimp [halaszSparseKernelError]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) halasz_integer_square_mass_nonneg))
    (halasz_integer_kernel_on_samples ((N:ℝ)/a) T hM hT S hS)
  convert h using 1
  ring

end TwoPointCorrelations

end OAI
end U52_28
