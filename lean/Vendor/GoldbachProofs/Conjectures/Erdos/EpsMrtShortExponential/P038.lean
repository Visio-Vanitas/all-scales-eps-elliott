import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Deriv
import Conjectures.Erdos.EpsMrtShortExponential.P020
import Conjectures.Erdos.EpsMrtShortExponential.P024
import Conjectures.Erdos.EpsMrtShortExponential.P032
import Conjectures.Erdos.EpsMrtShortExponential.P033
import Conjectures.Erdos.EpsMrtShortExponential.P034
import Conjectures.Erdos.EpsMrtShortExponential.P036
import Conjectures.Erdos.EpsMrtShortExponential.P037

section U38_0
namespace OAI

namespace TwoPointCorrelations

open Filter

noncomputable def mrtWorkingCap (W : ℝ) : ℕ :=
  ⌊Real.exp (Real.sqrt W / 2)⌋₊

noncomputable def mrtWorkingLength (H : ℕ) (W : ℝ) : ℕ :=
  if (H : ℝ) ≤ Real.exp (Real.sqrt W) then H else mrtWorkingCap W

lemma mrt_working_cap_upper (W : ℝ) :
    (mrtWorkingCap W : ℝ) ≤ Real.exp (Real.sqrt W / 2) :=
  Nat.floor_le (Real.exp_pos _).le

theorem mrt_working_cap_power (a : ℕ) :
    ∀ᶠ W : ℝ in atTop, W ^ a ≤ (mrtWorkingCap W : ℝ) := by
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hlarge := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually
    (eventually_ge_atTop (8 * ((a : ℝ) + 1)))
  filter_upwards [hsmall, hlarge, eventually_ge_atTop (1 : ℝ)] with W hs ht hW
  have hW0 : 0 < W := by linarith
  have hlog : 0 ≤ Real.log W := Real.log_nonneg hW
  have ht0 : 0 ≤ W ^ (1 / 4 : ℝ) := Real.rpow_nonneg hW0.le _
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_nonneg ht0, one_mul] at hs
  have ht2 : (W ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt W := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW0.le, Real.sqrt_eq_rpow]
    norm_num
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have ham := mul_le_mul_of_nonneg_left hs ha
  have hl2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hmul := mul_nonneg ht0 (sub_nonneg.mpr ht)
  have he : Real.log 2 + (a : ℝ) * Real.log W ≤ Real.sqrt W / 2 := by
    nlinarith
  have hpow : 2 * W ^ a ≤ Real.exp (Real.sqrt W / 2) := by
    calc
      _ = Real.exp (Real.log 2 + (a : ℝ) * Real.log W) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.exp_nat_mul, Real.exp_log hW0]
      _ ≤ _ := Real.exp_le_exp.mpr he
  have hp : 1 ≤ W ^ a := one_le_pow₀ hW
  have hf := Nat.lt_floor_add_one (Real.exp (Real.sqrt W / 2))
  change Real.exp (Real.sqrt W / 2) < (mrtWorkingCap W : ℝ) + 1 at hf
  linarith

lemma mrt_working_length_upper {H : ℕ} {W : ℝ} :
    mrtWorkingLength H W ≤ H := by
  unfold mrtWorkingLength
  split_ifs with h
  · exact le_rfl
  · have hh : (mrtWorkingCap W : ℝ) ≤ H :=
      (mrt_working_cap_upper W).trans
        ((Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg W])).trans (le_of_not_ge h))
    exact_mod_cast hh

lemma mrt_working_length_exp_upper (H : ℕ) (W : ℝ) :
    (mrtWorkingLength H W : ℝ) ≤ Real.exp (Real.sqrt W) := by
  unfold mrtWorkingLength
  split_ifs with h
  · exact h
  · exact (mrt_working_cap_upper W).trans
      (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg W]))

lemma mrt_working_length_power {H a : ℕ} {W : ℝ}
    (hH : W ^ a ≤ (H : ℝ)) (hcap : W ^ a ≤ (mrtWorkingCap W : ℝ)) :
    W ^ a ≤ (mrtWorkingLength H W : ℝ) := by
  unfold mrtWorkingLength
  split_ifs <;> assumption

lemma mrt_working_tail_exp {W : ℝ} (hW : 0 < W) :
    Real.exp (-Real.sqrt W / 2) ≤ W ^ (-(1 / 4 : ℝ)) := by
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  have hlog := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hW.le] at hlog
  rw [Real.rpow_def_of_pos hW]
  exact Real.exp_le_exp.mpr (by nlinarith)

lemma mrt_working_length_remainder {H : ℕ} {W : ℝ} (hW : 0 < W) :
    mrtWorkingLength H W = H ∨
      (mrtWorkingLength H W : ℝ) / H ≤ W ^ (-(1 / 4 : ℝ)) := by
  unfold mrtWorkingLength
  split_ifs with h
  · exact Or.inl rfl
  · right
    have hH : Real.exp (Real.sqrt W) ≤ (H : ℝ) := le_of_not_ge h
    have hH0 : (0 : ℝ) < H := (Real.exp_pos _).trans_le hH
    calc
      (mrtWorkingCap W : ℝ) / H ≤ Real.exp (Real.sqrt W / 2) / H :=
        div_le_div_of_nonneg_right (mrt_working_cap_upper W) hH0.le
      _ ≤ Real.exp (Real.sqrt W / 2) / Real.exp (Real.sqrt W) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hH
      _ = Real.exp (-Real.sqrt W / 2) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      _ ≤ _ := mrt_working_tail_exp hW

lemma mrt_working_length_loglog {H : ℕ} {W : ℝ}
    (hW : 0 < W) (hH : (1 : ℝ) < mrtWorkingLength H W) :
    Real.log (Real.log (mrtWorkingLength H W : ℝ)) ≤ (1 / 2 : ℝ) * Real.log W := by
  have hpos : (0 : ℝ) < mrtWorkingLength H W := by linarith
  have hlpos := Real.log_pos hH
  have hlog := Real.log_le_log hpos (mrt_working_length_exp_upper H W)
  rw [Real.log_exp] at hlog
  have hh := Real.log_le_log hlpos hlog
  rw [Real.log_sqrt hW.le] at hh
  linarith

theorem mrt_working_cap_log :
    ∀ᶠ W : ℝ in atTop, Real.sqrt W / 4 ≤ Real.log (mrtWorkingCap W : ℝ) := by
  have hs := Real.tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (max (4 * Real.log 2) (2 * Real.log 2)))
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with W hs hW
  have hroot : 4 * Real.log 2 ≤ Real.sqrt W := (le_max_left _ _).trans hs
  have hroot' : 2 * Real.log 2 ≤ Real.sqrt W := (le_max_right _ _).trans hs
  have hexp : (2 : ℝ) ≤ Real.exp (Real.sqrt W / 2) := by
    calc
      _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hfloor := Nat.lt_floor_add_one (Real.exp (Real.sqrt W / 2))
  change Real.exp (Real.sqrt W / 2) < (mrtWorkingCap W : ℝ) + 1 at hfloor
  have hlo : Real.exp (Real.sqrt W / 2) / 2 ≤ (mrtWorkingCap W : ℝ) := by linarith
  have hh := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hlo
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp] at hh
  linarith

theorem mrt_working_original_power (a : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ H : ℝ, 0 < H → 1 ≤ Real.log H →
      W ≤ (Real.log H) ^ (5 : ℕ) → W ^ a ≤ H := by
  have hs := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
    (eventually_ge_atTop (a : ℝ))
  filter_upwards [hs, ht, eventually_ge_atTop (1 : ℝ)] with W hs ht hW
  have hW0 : 0 < W := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hW), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hW0.le _), one_mul] at hs
  intro H hH0 hlog hWH
  have hp : W ^ (1 / 5 : ℝ) ≤ Real.log H := by
    calc
      _ ≤ ((Real.log H) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow hW0.le hWH (by norm_num)
      _ = Real.log H := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log H)]
        norm_num
  have ha : (a : ℝ) * Real.log W ≤ W ^ (1 / 5 : ℝ) := by
    calc
      _ ≤ W ^ (1 / 10 : ℝ) * W ^ (1 / 10 : ℝ) :=
        mul_le_mul ht hs (Real.log_nonneg hW) (Real.rpow_nonneg hW0.le _)
      _ = _ := by rw [← Real.rpow_add hW0]; norm_num
  calc
    W ^ a = Real.exp ((a : ℝ) * Real.log W) := by
      rw [Real.exp_nat_mul, Real.exp_log hW0]
    _ ≤ Real.exp (Real.log H) := Real.exp_le_exp.mpr (ha.trans hp)
    _ = H := Real.exp_log hH0

end TwoPointCorrelations

end OAI
end U38_0

section U38_1
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma mrt_correction_divisor_le_window {W H : ℝ} {h d : ℕ}
    (hW : 1 ≤ W) (hH : W ^ (250 : ℕ) ≤ H)
    (hdW : (d : ℝ) ≤ W ^ (5 : ℕ)) (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) :
    d ≤ h := by
  have hW0 : 0 < W := by linarith
  have hp : W ^ (5 : ℕ) ≤ W ^ (248 : ℕ) := pow_le_pow_right₀ hW (by norm_num)
  have he : W ^ (248 : ℕ) = W ^ (250 : ℕ) / W ^ (2 : ℕ) := by
    rw [show (250 : ℕ) = 248 + 2 by decide, pow_add]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hW0.ne')).symm
  have hle : (d : ℝ) ≤ (h : ℝ) :=
    hdW.trans (hp.trans (he.le.trans ((div_le_div_of_nonneg_right hH (pow_nonneg hW0.le _)).trans hh)))
  exact_mod_cast hle

lemma mrt_correction_quotient_volume {X h d : ℕ}
    (hd : 0 < d) (hdh : d ≤ h) (hhX : h ≤ X) :
    (d : ℝ) * (X / d + 1 : ℕ) * (h / d + 1 : ℕ) ≤
      4 * (X : ℝ) * h / d := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hx := mrt_quotient_length_le_two hd (hdh.trans hhX)
  have hh := mrt_quotient_length_le_two hd hdh
  calc
    _ ≤ (d : ℝ) * (2 * ((X : ℝ) / d)) * (2 * ((h : ℝ) / d)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hx hdr.le
      · exact hh
      · positivity
      · positivity
    _ = _ := by field_simp; ring

lemma mrt_correction_phase_budget {W β : ℝ} {d H q : ℕ}
    (hd : 0 < d) (hdH : d ≤ H) (hq : 0 < q)
    (hβ : |β| ≤ W / ((H : ℝ) * q)) :
    |(d : ℝ) * β| ≤ (2 * W) / ((H / d + 1 : ℕ) * (q : ℝ)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hHr : (0 : ℝ) < H := by exact_mod_cast hd.trans_le hdH
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hH' : (0 : ℝ) < (H / d + 1 : ℕ) := by positivity
  have hbase : |β| * ((H : ℝ) * q) ≤ W := (le_div_iff₀ (mul_pos hHr hqr)).mp hβ
  have hlen : (d : ℝ) * (H / d + 1 : ℕ) ≤ 2 * H := by
    calc
      _ ≤ (d : ℝ) * (2 * ((H : ℝ) / d)) :=
        mul_le_mul_of_nonneg_left (mrt_quotient_length_le_two hd hdH) hdr.le
      _ = _ := by field_simp
  apply (le_div_iff₀ (mul_pos hH' hqr)).mpr
  calc
    _ = |β| * (((d : ℝ) * (H / d + 1 : ℕ)) * q) := by
      rw [abs_mul, abs_of_pos hdr]
      ring
    _ ≤ |β| * ((2 * H) * q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hqr.le) (abs_nonneg _)
    _ = 2 * (|β| * ((H : ℝ) * q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by norm_num)

lemma mrt_correction_log_power_saving {W L : ℝ} (hW : 0 < W)
    (hL : W ^ (5 : ℕ) / 2 ≤ L) :
    L ^ (-(1 / 4 : ℝ)) ≤ 2 * W ^ (-(5 / 4 : ℝ)) := by
  have htwo : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      _ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc
    _ ≤ (W ^ (5 : ℕ) / 2) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hL (by norm_num)
    _ = W ^ (-(5 / 4 : ℝ)) / (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.div_rpow (pow_nonneg hW.le _) (by norm_num), mrt_correction_fifth_tail hW.le]
    _ ≤ _ := by
      apply (div_le_iff₀ htwo).mpr
      nlinarith [Real.rpow_nonneg hW.le (-(5 / 4 : ℝ))]

theorem mrt_correction_outer_saving :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℝ, 1 ≤ W →
      W ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ d : ℕ, 0 < d → (d : ℝ) ≤ W ^ (5 : ℕ) →
        (Real.log (X / d + 1 : ℕ)) ^ (-(1 / 4 : ℝ)) ≤
          2 * W ^ (-(5 / 4 : ℝ)) ∧ (X : ℝ) ≤ ((X / d + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
  filter_upwards [mrt_correction_outer_log_scale, eventually_ge_atTop (1 : ℕ)] with X hs hX
  intro W hW hWX d hd hdW
  obtain ⟨hlo, _⟩ := hs.2 W hW hWX d hd hdW
  have hW0 : 0 < W := by linarith
  have hL0 : 0 < Real.log (X : ℝ) := by linarith [hs.1]
  have hpow : W ^ (5 : ℕ) ≤ Real.log (X : ℝ) := by
    calc
      _ ≤ ((Real.log (X : ℝ)) ^ (1 / 125 : ℝ)) ^ (5 : ℕ) :=
        pow_le_pow_left₀ hW0.le hWX 5
      _ = (Real.log (X : ℝ)) ^ (1 / 25 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        norm_num
      _ ≤ Real.log (X : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (show 1 ≤ Real.log (X : ℝ) by linarith [hs.1]) (show (1 / 25 : ℝ) ≤ 1 by norm_num)
  refine ⟨mrt_correction_log_power_saving hW0 ((div_le_div_of_nonneg_right hpow (by norm_num)).trans hlo), ?_⟩
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hq0 : (0 : ℝ) < (X / d + 1 : ℕ) := by positivity
  apply (Real.log_le_log_iff hX0 (pow_pos hq0 2)).mp
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith

end TwoPointCorrelations

end OAI
end U38_1

section U38_2
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrtTypicalCoefficient_outside_prime {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ q ∈ P j, q.Prime)
    (F : ℕ → ℂ) (hF : Multiplicative F) {p m : ℕ} (hp : p.Prime)
    (hpout : p ∉ J.biUnion P) (hm : 0 < m) (hpm : ¬p ∣ m) :
    mrtTypicalCoefficient J P F (p*m) = F p * mrtTypicalCoefficient J P F m := by
  have ha : mrtPrimeAvoids (J.biUnion P) p := by
    intro q hq hqp
    obtain ⟨j,hj,hqj⟩ := mem_biUnion.mp hq
    have he : q=p := (Nat.prime_dvd_prime_iff_eq (hP j hj q hqj) hp).mp hqp
    exact hpout (he ▸ mem_biUnion.mpr ⟨j,hj,hqj⟩)
  unfold mrtTypicalCoefficient
  rw [mrtTypical_mul_of_avoids J P hP ha m]
  split_ifs
  · exact hF p m hp.pos hm (hp.coprime_iff_not_dvd.mpr hpm)
  · simp

lemma mrt_extra_prime_missing (A : Finset ℕ) (C : ℕ → ℂ) (n : ℕ) :
    C n-mrtSupportedCoefficient A C n =
      if mrtPrimeAvoids A n then C n else 0 := by
  have hz : finitePrimeDivisorCount A n=0 ↔ mrtPrimeAvoids A n := by
    rw [finitePrimeDivisorCount_eq_card, card_eq_zero]
    simp only [eq_empty_iff_forall_notMem, mem_filter, not_and, mrtPrimeAvoids]
  unfold mrtSupportedCoefficient
  simp only [hz]
  split_ifs <;> simp

theorem mrt_extra_prime_mean_square {ι κ : Type*} [DecidableEq κ]
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime)
    (hout : Disjoint A (J.biUnion P))
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ A, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ A, lower (bin p) ≤ p ∧ (p:ℝ) ≤ δ*lower (bin p))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖mrtDyadicPolynomial (mrtSupportedCoefficient A (mrtTypicalCoefficient J P F)) N t -
        ∑ k ∈ K, mrtExponentialPolynomial (A.filter (fun p => bin p=k))
          (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t *
          mrtCofactorPolynomial A (mrtTypicalCoefficient J P F) N (lower k) t‖^2) ≤
      1408*Real.exp 1*(T/(N:ℝ)+1)*
        ((∑ p ∈ A, 1/(p:ℝ)^2)+(∑ p ∈ A, 1/(p:ℝ)^2)^2+(δ-1)) := by
  let C := mrtTypicalCoefficient J P F
  let D := mrtDyadicPolynomial (mrtSupportedCoefficient A C) N
  let G := mrtCoarsePolynomial A (fun p => lower (bin p)) N C
  let H := fun t => ∑ p ∈ A, mrtDirichletAtom F p t *
    mrtCofactorPolynomial A C N (lower (bin p)) t
  have hC : OneBounded C := mrtTypicalCoefficient_oneBounded J P F hFb
  have hD : Continuous D := mrtExponentialPolynomial_continuous _ _ _
  have hG : Continuous G := mrtExponentialPolynomial_continuous _ _ _
  have hH : Continuous H := by
    apply continuous_finsetSum
    intro p _
    apply Continuous.mul _ (mrtCofactorPolynomial_continuous A C N (lower (bin p)))
    unfold mrtDirichletAtom
    fun_prop
  have hb := mrt_coarse_error_mean_square A hA (fun p => lower (bin p))
    hN hδ hδ2 hL C hC hT
  have hp := mrt_general_prime_factorization_mean A hA (fun p => lower (bin p))
    hN hδ hδ2 hL C F C hC hFb hC
    (fun p hpa m hm hpm => mrtTypicalCoefficient_outside_prime J P hP F hF
      (hA p hpa) (fun hi => Finset.disjoint_left.mp hout hpa hi) hm hpm) hT
  have hpp : (∫ t in -T..T, ‖G t-H t‖^2) ≤
      512*Real.exp 1*(T/(N:ℝ)+1)*
        ((∑ p ∈ A, 1/(p:ℝ)^2)+(∑ p ∈ A, 1/(p:ℝ)^2)^2+(δ-1)) := by
    apply hp.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (sub_nonneg.mpr hδ)
  have hs := mrt_restricted_energy_split (fun t => D t-H t) (fun t => G t-H t)
    (hD.sub hH) (hG.sub hH) hT.le (Set.Subset.refl (Set.Ioc (-T) T))
  have he (t : ℝ) : (D t-H t)-(G t-H t)=D t-G t := by ring
  simp only [he, ← intervalIntegral.integral_of_le (show -T ≤ T by linarith)] at hs
  have hbb : (∫ t in -T..T, ‖D t-H t‖^2) ≤
      1408*Real.exp 1*(T/(N:ℝ)+1)*
        ((∑ p ∈ A, 1/(p:ℝ)^2)+(∑ p ∈ A, 1/(p:ℝ)^2)^2+(δ-1)) := by
    apply hs.trans
    have hh := add_le_add
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hpp (by norm_num : (0:ℝ) ≤ 2))
    convert hh using 1
    ring
  simpa only [D, H, C, mrt_extracted_prime_bins K A bin hbin lower N F
    (mrtTypicalCoefficient J P F)] using hbb

end TwoPointCorrelations

end OAI
end U38_2

section U38_3
namespace OAI

namespace TwoPointCorrelations

open Set
open scoped Classical 

lemma mrt_hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x≠0) :
    HasDerivAt (fun y => Real.log ‖f y‖) (f'/f x).re x := by
  have hre : HasDerivAt (fun y => (f y).re) f'.re x := by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him : HasDerivAt (fun y => (f y).im) f'.im x := by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hsq : HasDerivAt (fun y => Complex.normSq (f y))
      ((f'.re*(f x).re+(f x).re*f'.re)+(f'.im*(f x).im+(f x).im*f'.im)) x := by
    simpa only [Complex.normSq_apply, Pi.mul_apply, Pi.add_apply] using!
      (hre.mul hre).add (him.mul him)
  have hsq0 : Complex.normSq (f x)≠0 := by
    exact fun h => hne (Complex.normSq_eq_zero.mp h)
  have hh := (hsq.log hsq0).div_const 2
  have he : (fun y => Real.log (Complex.normSq (f y))/2) =
      (fun y => Real.log ‖f y‖) := by
    funext y
    rw [Complex.normSq_eq_norm_sq,Real.log_pow]
    ring
  rw [he] at hh
  convert hh using 1
  rw [Complex.div_re]
  ring

lemma mrt_log_norm_sigma_bound {f f' : ℝ → ℂ} {a b K : ℝ}
    (hab : a≤b) (hf : ∀x∈Icc a b,HasDerivAt f (f' x) x)
    (hne : ∀x∈Icc a b,f x≠0)
    (hbound : ∀x∈Ico a b,‖f' x/f x‖≤K) :
    |Real.log ‖f b‖-Real.log ‖f a‖|≤K*(b-a) := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x => Real.log ‖f x‖)
    (f' := fun x => (f' x/f x).re)
    (fun x hx => (mrt_hasDerivAt_log_norm (hf x hx) (hne x hx)).hasDerivWithinAt)
    (fun x hx => (by
      simpa only [Real.norm_eq_abs] using
        (Complex.abs_re_le_norm (f' x/f x)).trans (hbound x hx))) b (right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs] using hh

lemma mrt_log_norm_sigma_upper {f f' : ℝ → ℂ} {a b K : ℝ}
    (hab : a≤b) (hf : ∀x∈Icc a b,HasDerivAt f (f' x) x)
    (hne : ∀x∈Icc a b,f x≠0)
    (hbound : ∀x∈Ioo a b,(f' x/f x).re≤K) :
    Real.log ‖f b‖-Real.log ‖f a‖≤K*(b-a) := by
  by_cases heq : a=b
  · simp [heq]
  have hab' : a<b := lt_of_le_of_ne hab heq
  have hder (x : ℝ) (hx : x∈Icc a b) := mrt_hasDerivAt_log_norm (hf x hx) (hne x hx)
  have hc : ContinuousOn (fun x => Real.log ‖f x‖) (Icc a b) :=
    fun x hx => (hder x hx).continuousAt.continuousWithinAt
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x => Real.log ‖f x‖)
    (fun x => (f' x/f x).re) hab' hc
    (fun x hx => hder x (Ioo_subset_Icc_self hx))
  have hh := hbound c hc
  rw [he] at hh
  exact (div_le_iff₀ (sub_pos.mpr hab')).mp hh

lemma mrt_character_LSeries_real_deriv {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0<q) (t : ℝ) {σ : ℝ} (hσ : 1<σ) :
    HasDerivAt (fun x : ℝ => LSeries (fun n : ℕ => (χ n : ℂ)) ((x:ℂ)-(t:ℂ)*Complex.I))
      (deriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)) σ := by
  have hs : 1<((σ:ℂ)-(t:ℂ)*Complex.I).re := by simpa using hσ
  have hconv : LSeries.abscissaOfAbsConv (fun n : ℕ => (χ n : ℂ))<((σ:ℂ)-(t:ℂ)*Complex.I).re := by
    rw [χ.absicssaOfAbsConv_eq_one (Nat.ne_of_gt hq)]
    exact_mod_cast hs
  have hc := (LSeries_hasDerivAt hconv).differentiableAt.hasDerivAt
  have hh := hc.comp (σ:ℂ) ((hasDerivAt_id (σ:ℂ)).sub_const ((t:ℂ)*Complex.I))
  simpa only [mul_one, Function.comp_apply, id_eq] using! hh.comp_ofReal

theorem mrt_character_LSeries_sigma_ratio {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0<q) (t : ℝ) {Y X : ℕ} (hY : 1≤Real.log (Y:ℝ)) (hYX : Y≤X)
    {K : ℝ} (hK : 0≤K)
    (hbound : ∀ σ ∈ Ico (1+1/Real.log (X:ℝ)) (1+1/Real.log (Y:ℝ)),
      ‖logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)‖≤K*Real.log (Y:ℝ)) :
    |Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (Y:ℝ):ℝ)-(t:ℂ)*Complex.I)‖|≤K := by
  have hY0 : (0:ℝ)<Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hYXr : (Y:ℝ)≤X := by exact_mod_cast hYX
  have hlog : Real.log (Y:ℝ)≤Real.log (X:ℝ) := Real.log_le_log hY0 hYXr
  have hX : 1≤Real.log (X:ℝ) := hY.trans hlog
  have hLY : 0<Real.log (Y:ℝ) := by linarith
  have hLX : 0<Real.log (X:ℝ) := by linarith
  let a := 1+1/Real.log (X:ℝ)
  let b := 1+1/Real.log (Y:ℝ)
  have hab : a≤b := add_le_add_right (one_div_le_one_div_of_le hLY hlog) 1
  have ha : 1<a := by dsimp only [a]; linarith [one_div_pos.mpr hLX]
  have hf : ∀σ∈Icc a b,HasDerivAt
      (fun x : ℝ => LSeries (fun n : ℕ => (χ n : ℂ)) ((x:ℂ)-(t:ℂ)*Complex.I))
      (deriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)) σ :=
    fun σ hσ => mrt_character_LSeries_real_deriv χ hq t (ha.trans_le hσ.1)
  have hne : ∀σ∈Icc a b,LSeries (fun n : ℕ => (χ n : ℂ)) ((σ:ℂ)-(t:ℂ)*Complex.I)≠0 := by
    intro σ hσ
    apply χ.LSeries_ne_zero_of_one_lt_re
    simpa using ha.trans_le hσ.1
  have hbnd : ∀σ∈Ico a b,
      ‖deriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)/
        LSeries (fun n : ℕ => (χ n : ℂ)) ((σ:ℂ)-(t:ℂ)*Complex.I)‖≤K*Real.log (Y:ℝ) := by
    intro σ hσ
    exact hbound σ hσ
  have hh := mrt_log_norm_sigma_bound hab hf hne hbnd
  have hwidth : b-a≤1/Real.log (Y:ℝ) := by
    dsimp only [a,b]
    linarith [one_div_pos.mpr hLX]
  have hcost : (K*Real.log (Y:ℝ))*(b-a)≤K := by
    calc
      _ ≤ (K*Real.log (Y:ℝ))*(1/Real.log (Y:ℝ)) :=
        mul_le_mul_of_nonneg_left hwidth (mul_nonneg hK hLY.le)
      _ = K := by field_simp
  have hh' := hh.trans hcost
  rw [abs_sub_comm] at hh'
  simpa only [a,b,Complex.ofReal_add,Complex.ofReal_one] using hh'

theorem mrt_character_LSeries_sigma_lower {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0<q) (t : ℝ) {Y X : ℕ} (hY : 1≤Real.log (Y:ℝ)) (hYX : Y≤X)
    {K : ℝ} (hK : 0≤K)
    (hbound : ∀ σ ∈ Ioo (1+1/Real.log (X:ℝ)) (1+1/Real.log (Y:ℝ)),
      (logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)).re≤K*Real.log (Y:ℝ)) :
    -K≤Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (Y:ℝ):ℝ)-(t:ℂ)*Complex.I)‖ := by
  have hY0 : (0:ℝ)<Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hYXr : (Y:ℝ)≤X := by exact_mod_cast hYX
  have hlog : Real.log (Y:ℝ)≤Real.log (X:ℝ) := Real.log_le_log hY0 hYXr
  have hX : 1≤Real.log (X:ℝ) := hY.trans hlog
  have hLY : 0<Real.log (Y:ℝ) := by linarith
  have hLX : 0<Real.log (X:ℝ) := by linarith
  let a := 1+1/Real.log (X:ℝ)
  let b := 1+1/Real.log (Y:ℝ)
  have hab : a≤b := add_le_add_right (one_div_le_one_div_of_le hLY hlog) 1
  have ha : 1<a := by dsimp only [a]; linarith [one_div_pos.mpr hLX]
  have hf : ∀σ∈Icc a b,HasDerivAt
      (fun x : ℝ => LSeries (fun n : ℕ => (χ n : ℂ)) ((x:ℂ)-(t:ℂ)*Complex.I))
      (deriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)) σ :=
    fun σ hσ => mrt_character_LSeries_real_deriv χ hq t (ha.trans_le hσ.1)
  have hne : ∀σ∈Icc a b,LSeries (fun n : ℕ => (χ n : ℂ)) ((σ:ℂ)-(t:ℂ)*Complex.I)≠0 := by
    intro σ hσ
    apply χ.LSeries_ne_zero_of_one_lt_re
    simpa using ha.trans_le hσ.1
  have hbnd : ∀σ∈Ioo a b,
      (deriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)/
        LSeries (fun n : ℕ => (χ n : ℂ)) ((σ:ℂ)-(t:ℂ)*Complex.I)).re≤K*Real.log (Y:ℝ) := by
    intro σ hσ
    exact hbound σ hσ
  have hh := mrt_log_norm_sigma_upper hab hf hne hbnd
  have hwidth : b-a≤1/Real.log (Y:ℝ) := by
    dsimp only [a,b]
    linarith [one_div_pos.mpr hLX]
  have hcost : (K*Real.log (Y:ℝ))*(b-a)≤K := by
    calc
      _ ≤ (K*Real.log (Y:ℝ))*(1/Real.log (Y:ℝ)) :=
        mul_le_mul_of_nonneg_left hwidth (mul_nonneg hK hLY.le)
      _ = K := by field_simp
  have hh' := hh.trans hcost
  simp only [a,b,Complex.ofReal_add,Complex.ofReal_one] at hh'
  linarith

end TwoPointCorrelations

end OAI
end U38_3

section U38_4
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma minor_arc_dyadic_prime_bounds {p j : ℕ} (hp : 0 < p) (hj : Nat.log 2 p = j) :
    2 ^ j ≤ p ∧ p ≤ 2 * 2 ^ j := by
  have hl := Nat.pow_log_le_self 2 hp.ne'
  have hu := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  rw [hj] at hl hu
  rw [pow_succ] at hu
  exact ⟨hl, by omega⟩

lemma minor_arc_dyadic_index_pos {p : ℕ} (hp : 2 ≤ p) : 1 ≤ Nat.log 2 p := by
  apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
  simpa using hp

lemma minor_arc_dyadic_log_sum (J : Finset ℕ) (N : ℕ)
    (hJ : J ⊆ Icc 1 N) :
    (∑ j ∈ J, 1 / Real.log ((2 : ℝ) ^ j)) ≤
      (1 + Real.log (N : ℝ)) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfull : (∑ j ∈ Icc 1 N, 1 / Real.log ((2 : ℝ) ^ j)) =
      (harmonic N : ℝ) / Real.log 2 := by
    simp only [Real.log_pow]
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast, sum_div]
    apply sum_congr rfl
    intro j _
    simp only [mul_inv_rev, div_eq_mul_inv]
    ring
  calc
    _ ≤ ∑ j ∈ Icc 1 N, 1 / Real.log ((2 : ℝ) ^ j) := by
      apply sum_le_sum_of_subset_of_nonneg hJ
      intro j hj _
      rw [Real.log_pow]
      positivity
    _ = (harmonic N : ℝ) / Real.log 2 := hfull
    _ ≤ _ := div_le_div_of_nonneg_right (harmonic_le_one_add_log N) hlog2.le

lemma minor_arc_weighted_dyadic_log_sum (J : Finset ℕ) (N : ℕ)
    (hJ : J ⊆ Icc 1 N) (K : ℝ) (hK : 0 ≤ K) (S : ℕ → ℝ)
    (hS : ∀ j ∈ J, S j ≤ K / Real.log ((2 : ℝ) ^ j)) :
    (∑ j ∈ J, S j) ≤ K * (1 + Real.log (N : ℝ)) / Real.log 2 := by
  calc
    _ ≤ ∑ j ∈ J, K / Real.log ((2 : ℝ) ^ j) := sum_le_sum hS
    _ = K * ∑ j ∈ J, 1 / Real.log ((2 : ℝ) ^ j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ K * ((1 + Real.log (N : ℝ)) / Real.log 2) :=
      mul_le_mul_of_nonneg_left (minor_arc_dyadic_log_sum J N hJ) hK
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U38_4

section U38_5
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

theorem minor_arc_sieve_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (P : Finset ℕ) (N : ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ N) → (N : ℝ) ≤ 2 * R →
      ∀ H W V : ℝ, 1 ≤ W → W ≤ R →
      ∀ (a : ℤ) (q : ℕ), 2 ≤ q → W ≤ (q : ℝ) → (q : ℝ) ≤ H / W →
      R ≤ H / W → 0 ≤ V → V ≤ H / R →
      ∀ α : ℝ, IsCoprime (q : ℤ) a →
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        minorArcGeometricBound V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄))) ≤
          C * H * R ^ 3 * (1 + Real.log H) / (W * Real.log R ^ 4) := by
  obtain ⟨C, hC, henergy⟩ := sieve_prime_additive_energy
  refine ⟨192 * C, by positivity, ?_⟩
  filter_upwards [henergy, eventually_ge_atTop (1 : ℝ)] with R henergy hR
  intro P N hP hN H W V hW hWR a q hq hWq hqH hRH hV hVR α hcop happ
  have hE := henergy P (fun p hp =>
    ⟨(hP p hp).1, (hP p hp).2.1,
      (show (p : ℝ) ≤ N by exact_mod_cast (hP p hp).2.2).trans hN⟩)
  have hkernel := minor_arc_prime_kernel_rational P N (fun p hp => (hP p hp).2.2)
    α V hV a q hq hcop happ
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlogq : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hparam := minor_arc_parameter_bound R H W (q : ℝ) V hR hW hWR hWq hqH hRH hV hVR
  have hmon :
      2 * (3 * (2 * (N : ℝ) + 1) / q + 1) *
        (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
      2 * (3 * (4 * R + 1) / q + 1) *
        (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    have hnum : 3 * (2 * (N : ℝ) + 1) ≤ 3 * (4 * R + 1) := by linarith
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add (div_le_div_of_nonneg_right hnum hqpos.le) le_rfl
  have hparam0 : 0 ≤ 192 * H * (1 + Real.log H) / W :=
    (by positivity : 0 ≤
      2 * (3 * (2 * (N : ℝ) + 1) / q + 1) *
        (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)))) |>.trans (hmon.trans hparam)
  calc
    _ ≤ (Finset.addEnergy P P : ℝ) *
        (192 * H * (1 + Real.log H) / W) :=
      hkernel.trans (mul_le_mul_of_nonneg_left (hmon.trans hparam) (Nat.cast_nonneg _))
    _ ≤ (C * R ^ 3 / Real.log R ^ 4) *
        (192 * H * (1 + Real.log H) / W) := mul_le_mul_of_nonneg_right hE hparam0
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U38_5

section U38_6
namespace OAI

namespace J970

section

namespace ErdosRichLine
open ErdosCriticalGeometry

theorem exponent_sum_le_one_cases (m : Fin 2 →₀ ℕ) (hm : m.sum (fun _ n => n) ≤ 1) :
    m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
  have hs : m 0+m 1 ≤ 1 := by
    have he : m.sum (fun _ n => n) = m 0+m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Fin.sum_univ_two _
    rwa [he] at hm
  by_cases h0 : m 0 = 0
  · by_cases h1 : m 1 = 0
    · left
      ext i
      fin_cases i <;> simp [h0,h1]
    · right;right
      have h1' : m 1 = 1 := by omega
      ext i
      fin_cases i <;> simp [h0,h1']
  · right;left
    have h0' : m 0 = 1 := by omega
    have h1 : m 1 = 0 := by omega
    ext i
    fin_cases i <;> simp [h0',h1]

theorem linear_polynomial_form (F : MV ℂ) (hdeg : F.totalDegree ≤ 1) :
    F = MvPolynomial.C (F.coeff 0)+
      MvPolynomial.C (F.coeff (Finsupp.single 0 1))*MvPolynomial.X 0+
      MvPolynomial.C (F.coeff (Finsupp.single 1 1))*MvPolynomial.X 1 := by
  classical
  have he0 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h
    have hh := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simp at hh
  have he1 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h
    have hh := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    simp at hh
  have he01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h
    have hh := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simp at hh
  ext m
  by_cases hm : m.sum (fun _ n => n) ≤ 1
  · rcases exponent_sum_le_one_cases m hm with rfl | rfl | rfl <;>
      simp [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_C,
        MvPolynomial.coeff_X,he0,he1,he01,Ne.symm he0,Ne.symm he1,Ne.symm he01]
  · have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have hm1 : m ≠ Finsupp.single 0 1 := by rintro rfl; simp at hm
    have hm2 : m ≠ Finsupp.single 1 1 := by rintro rfl; simp at hm
    have hc : F.coeff m = 0 := by
      by_contra hn
      exact hm ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans hdeg)
    simp [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_C,
      MvPolynomial.coeff_X,Ne.symm hm0,Ne.symm hm1,Ne.symm hm2,hc]

theorem linear_polynomial_eval (F : MV ℂ) (hdeg : F.totalDegree ≤ 1) (x y : ℂ) :
    MvPolynomial.eval ![x,y] F = F.coeff 0+F.coeff (Finsupp.single 0 1)*x+
      F.coeff (Finsupp.single 1 1)*y := by
  conv_lhs => rw [linear_polynomial_form F hdeg]
  simp

end ErdosRichLine

end

end J970

end OAI
end U38_6

section U38_7
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

lemma modFive_principal_neg_logderiv_re {s : ℂ} (hs : 1 < s.re) :
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s).re ≤
        (-deriv riemannZeta s / riemannZeta s).re + Real.log 5 / 4 := by
  have h := (Complex.abs_re_le_norm _).trans (modFive_principal_logderiv_error hs)
  rw [Complex.sub_re] at h
  have := (abs_le.mp h).2
  linarith

lemma modFive_square_logderiv_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5) (t δ : ℝ), 2 < |t| → 0 < δ → δ < 1 →
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
          ((1 + δ : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((1 + δ : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ))).re ≤
            C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hchar⟩ := modFive_logderiv_growth_constant
  obtain ⟨Z, hZ, hzeta⟩ := Erdos970.lem_Z2bound
  let A := Real.log 5 / (4 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨2 * C + Z + A + 1, by linarith, ?_⟩
  intro χ t δ ht hδ hδ1
  have hH : 0 < Real.log (|t| + 2) := modFive_log_height_pos t
  by_cases hχ : χ ^ 2 = 1
  · rw [hχ]
    let s : ℂ := ((1 + δ : ℝ) : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)
    have hs : 1 < s.re := by dsimp [s]; norm_num; linarith
    have hp := modFive_principal_neg_logderiv_re hs
    have hz := hzeta t ht δ ⟨hδ, hδ1⟩
    have hpoint : s = (1 : ℂ) + (δ : ℂ) + 2 * (t : ℂ) * Complex.I := by
      dsimp [s]
      push_cast
      ring
    simp only [Erdos970.logDerivZeta, ← neg_div] at hz
    rw [← hpoint] at hz
    have ha : Real.log 5 / 4 ≤ A * Real.log (|t| + 2) := by
      have hl : Real.log 2 ≤ Real.log (|t| + 2) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      have hm := mul_le_mul_of_nonneg_left hl hA
      have he : A * Real.log 2 = Real.log 5 / 4 := by dsimp [A]; field_simp
      rw [he] at hm
      exact hm
    change _ ≤ (2 * C + Z + A + 1) * Real.log (|t| + 2)
    linarith [mul_pos hC hH]
  · have hc := (hchar (χ ^ 2) hχ (2 * t) (1 + δ) (by linarith) (by linarith)).1
    have hd := modFive_log_double_height t
    have hm := mul_le_mul_of_nonneg_left hd hC.le
    linarith [mul_pos (show 0 < Z by linarith) hH, mul_nonneg hA hH.le]

lemma modFive_zero_free_arithmetic {D H δ ε : ℝ} (hD : 0 < D) (hH : 0 < H)
    (hδ : δ = 1 / (10 * D * H)) (hε : 0 ≤ ε) (hεu : ε ≤ δ / 4) :
    3 / δ + D * H - 4 / (δ + ε) < 0 := by
  have hd : 0 < δ := by rw [hδ]; positivity
  have hde : 0 < δ + ε := by linarith
  have hinv : 16 / (5 * δ) ≤ 4 / (δ + ε) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 5 * δ) hde).mpr
    nlinarith
  have heq : 3 / δ + D * H - 16 / (5 * δ) = -(D * H) := by
    rw [hδ]
    field_simp [hD.ne', hH.ne']
    ring
  have hle : 3 / δ + D * H - 4 / (δ + ε) ≤ 3 / δ + D * H - 16 / (5 * δ) := by
    linarith
  rw [heq] at hle
  exact hle.trans_lt (neg_neg_of_pos (mul_pos hD hH))

theorem modFive_nonprincipal_high_zero_free : ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 2 < T ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ), T ≤ |t| →
      1 - c / Real.log (|t| + 2) ≤ β →
      DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := modFive_logderiv_growth_constant
  obtain ⟨S, hS, hsquare⟩ := modFive_square_logderiv_bound
  obtain ⟨δ0, hδ0, Z, hZ, hzeta⟩ := Erdos970.uniform_bound_Z0
  let D := 3 * Z + 4 * C + S + 1
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := zero_lt_one.trans_le hD1
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbsmall : b ≤ 1 / 10 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity : 0 < 10 * D)).mpr
    linarith
  let T := Real.exp (1 + b / δ0) + 3
  have hT : 2 < T := by dsimp [T]; linarith [Real.exp_pos (1 + b / δ0)]
  refine ⟨b / 4, by positivity, T, hT, ?_⟩
  intro χ hχ t β ht hβ hzero
  have ht2 : 2 < |t| := hT.trans_le ht
  let H := Real.log (|t| + 2)
  have hHlarge : 1 + b / δ0 < H := by
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < |t| + 2)).mpr
    dsimp [T] at ht
    linarith
  have hH1 : 1 < H := by have := div_pos hb hδ0; linarith
  have hH : 0 < H := zero_lt_one.trans hH1
  let δ := b / H
  have hd : 0 < δ := div_pos hb hH
  have hdsmall : δ ≤ b := by
    apply (div_le_iff₀ hH).mpr
    nlinarith
  have hd1 : δ < 1 := by linarith
  have hd0 : δ < δ0 := by
    apply (div_lt_iff₀ hH).mpr
    have hm := (div_lt_iff₀ hδ0).mp (show b / δ0 < H by linarith)
    simpa only [mul_comm] using hm
  have hβ1 : β < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let ε := 1 - β
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have hεu : ε ≤ δ / 4 := by
    dsimp [ε, δ, H] at *
    have he : (b / 4) / Real.log (|t| + 2) = (b / Real.log (|t| + 2)) / 4 := by ring
    rw [he] at hβ
    linarith
  have hβlow : 3 / 4 ≤ β := by dsimp [ε] at hεu; linarith
  have hc := (hchar χ hχ t (1 + δ) (by linarith) (by linarith)).2 β hβlow hβ1.le hzero
  have hs := hsquare χ t δ ht2 hd hd1
  have hz := hzeta δ hd hd0
  have hp := modFive_logderiv_positivity χ (σ := 1 + δ) (by linarith) t
  have hpoint : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + (δ : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz
  rw [← hpoint] at hz
  have hdist : 1 + δ - β = δ + ε := by dsimp [ε]; ring
  rw [hdist] at hc
  have hcost : 3 * Z + (4 * C + S) * H ≤ D * H := by
    dsimp [D]
    nlinarith [mul_nonneg hZ (show 0 ≤ H - 1 by linarith)]
  have hpos : 0 ≤ 3 / δ + D * H - 4 / (δ + ε) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have hexp : 3 * (1 / δ + Z) +
        4 * (C * Real.log (|t| + 2) - 1 / (δ + ε)) + S * Real.log (|t| + 2) =
        3 / δ + (3 * Z + (4 * C + S) * H) - 4 / (δ + ε) := by
      dsimp [H]
      ring
    rw [hexp] at hm
    have hh := hp.trans hm
    linarith only [hh, hcost]
  have hδeq : δ = 1 / (10 * D * H) := by
    change (1 / (10 * D)) / H = 1 / (10 * D * H)
    field_simp
  exact (not_lt_of_ge hpos) (modFive_zero_free_arithmetic hD hH hδeq hε hεu)

end TwoPointCorrelations

end OAI
end U38_7

section U38_8
namespace OAI

namespace TwoPointCorrelations

open Complex Filter
open scoped BigOperators Classical Topology

theorem modFive_normalized_zero_count (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) :
    (∑ ρ ∈ (modFiveNormalizedZeros_finite χ hχ t).toFinset,
      ((analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat : ℝ)) ≤
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) *
          Real.log (8 * modFiveInverseConstant * (|t| + 4)) := by
  let f := modFiveNormalizedLFunction χ t
  have hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z := by
    intro z _
    exact (modFiveNormalizedLFunction_differentiable χ hχ t).analyticAt z
  have hf0 : f 0 = 1 := modFiveNormalizedLFunction_zero χ t
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.lem_analytic_zero_factor
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [hf0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  let g : ℂ → ℂ → ℂ := fun ρ => Classical.choose (hfactor ρ)
  have hg : ∀ ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
    intro ρ hρ
    exact ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩
  have hK : 1 ≤ modFiveInverseConstant := by
    unfold modFiveInverseConstant
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
  have hB : 1 < 8 * modFiveInverseConstant * (|t| + 4) := by
    nlinarith [abs_nonneg t]
  exact Erdos970.lem_sum_m_rho_bound
    (8 * modFiveInverseConstant * (|t| + 4)) (15 / 16) (7 / 8) hB
    (by norm_num) (by norm_num) (by norm_num) f hf
    (by rw [hf0]; exact one_ne_zero) hf0 (modFiveNormalizedZeros_finite χ hχ t) g
    (fun z hz => modFiveNormalizedLFunction_norm χ hχ t (hz.trans (by norm_num))) hg

theorem modFive_normalized_logderiv_norm (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : modFiveNormalizedLFunction χ t z ≠ 0) {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ modFiveNormalizedZeros χ t, η ≤ ‖z - ρ‖) :
    ‖deriv (modFiveNormalizedLFunction χ t) z / modFiveNormalizedLFunction χ t z‖ ≤
      (modFiveLogDerivativeConstant +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) *
          Real.log (8 * modFiveInverseConstant * (|t| + 4)) := by
  let S := (modFiveNormalizedZeros_finite χ hχ t).toFinset
  let m : ℂ → ℕ := fun ρ => (analyticOrderAt (modFiveNormalizedLFunction χ t) ρ).toNat
  have hsum : ‖∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) / η := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / η := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
          (hd ρ ((modFiveNormalizedZeros_finite χ hχ t).mem_toFinset.mp hρ))
      _ = _ := by rw [Finset.sum_div]
  have hcount := div_le_div_of_nonneg_right (modFive_normalized_zero_count χ hχ t) hη.le
  have herr := modFiveNormalized_logderiv χ hχ t hz hn
  have htri := norm_add_le
    (deriv (modFiveNormalizedLFunction χ t) z / modFiveNormalizedLFunction χ t z -
      ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
    (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
  rw [sub_add_cancel] at htri
  calc
    _ ≤ modFiveLogDerivativeConstant *
        Real.log (8 * modFiveInverseConstant * (|t| + 4)) +
          ((1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) *
            Real.log (8 * modFiveInverseConstant * (|t| + 4))) / η := by
      exact htri.trans (add_le_add herr (hsum.trans hcount))
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U38_8

section U38_9
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma modFive_constant_absorption (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Real.exp (c ^ 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hsq := Real.sq_sqrt (Real.log_nonneg hx)
  have hn : 0 ≤ c ^ 2 + Real.log x - c * Real.sqrt (Real.log x) := by
    nlinarith [sq_nonneg (Real.sqrt (Real.log x) - c / 2), sq_nonneg c]
  have he : Real.exp (c ^ 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) =
      Real.exp (c ^ 2 + Real.log x - c * Real.sqrt (Real.log x)) := by
    calc
      _ = Real.exp (c ^ 2) * Real.exp (Real.log x) *
          Real.exp (-c * Real.sqrt (Real.log x)) := by rw [Real.exp_log hxp]
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [he]
  exact Real.one_le_exp hn

theorem modFive_zeta_psi_decay : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, |Chebyshev.psi x - x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hO⟩ := Erdos970.Strong_PNT
  obtain ⟨C, hC⟩ := hO.bound
  refine ⟨c, |C| + 1, hc, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with x h hx
  change ‖Erdos970.ChebyshevPsi x - x‖ ≤
    C * ‖x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))‖ at h
  rw [modFive_chebyshevPsi_eq (by linarith : 0 ≤ x), ← Real.sqrt_eq_rpow] at h
  change |Chebyshev.psi x - x| ≤ C * |x * Real.exp (-c * Real.sqrt (Real.log x))| at h
  have hp : 0 < x * Real.exp (-c * Real.sqrt (Real.log x)) :=
    mul_pos (by linarith) (Real.exp_pos _)
  rw [abs_of_pos hp] at h
  calc
    _ ≤ C * (x * Real.exp (-c * Real.sqrt (Real.log x))) := h
    _ ≤ (|C| + 1) * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
    _ = _ := by ring

theorem modFive_principal_psi_decay : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, ‖modFiveTwistedPsi 1 x - (x : ℂ)‖ ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := modFive_zeta_psi_decay
  let K := C + (Real.log 5 + 8) * Real.exp (c ^ 2)
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  refine ⟨c, K, hc, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x hb hx
  have herr := modFive_principal_psi_error hx
  have hp := sqrt_mul_log_le_exp_sqrt c hx
  have hone := mul_le_mul_of_nonneg_left (modFive_constant_absorption c hx) hlog5
  have hcast : ‖(Chebyshev.psi x : ℂ) - (x : ℂ)‖ = |Chebyshev.psi x - x| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = ‖(modFiveTwistedPsi 1 x - (Chebyshev.psi x : ℂ)) +
        ((Chebyshev.psi x : ℂ) - (x : ℂ))‖ := by congr 1; ring
    _ ≤ ‖modFiveTwistedPsi 1 x - (Chebyshev.psi x : ℂ)‖ +
        ‖(Chebyshev.psi x : ℂ) - (x : ℂ)‖ := norm_add_le _ _
    _ ≤ (Real.log 5 + 2 * Real.sqrt x * Real.log x) +
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [hcast]
      exact add_le_add herr hb
    _ ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      dsimp [K]
      nlinarith

end TwoPointCorrelations

end OAI
end U38_9

section U38_10
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped ComplexConjugate

lemma halasz_prime_cutoff_subset {n N : ℕ} (hn : n ≤ N) : primesUpTo n ⊆ primesUpTo N := by
  intro p hp
  obtain ⟨hp, hprime⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hp; omega), hprime⟩

theorem halasz_distance_cutoff_loss : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (f : ℕ → ℂ), OneBounded f → ∀ (n N : ℕ), 2 ≤ n → n ≤ N → N ≤ n ^ 3 →
    ∀ t : ℝ, squaredDistance f (mrtArchimedeanTwist t) N ≤
      squaredDistance f (mrtArchimedeanTwist t) n + K := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  let K := 2 * (Real.log 3 + 2 * |C|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro f hf n N hn hnN hNcube t
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlNn : Real.log (N : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have h := Real.log_le_log hN0 (show (N : ℝ) ≤ (n : ℝ) ^ 3 by exact_mod_cast hNcube)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hll : Real.log (Real.log (N : ℝ)) - Real.log (Real.log (n : ℝ)) ≤ Real.log 3 := by
    have h := Real.log_le_log hlN hlNn
    rw [Real.log_mul (by norm_num) hln.ne'] at h
    linarith
  have hmN := hC (N : ℝ) (by exact_mod_cast (show 2 ≤ N by omega))
  have hmn := hC (n : ℝ) (by exact_mod_cast hn)
  rw [mrt_sievePrimesUpTo_nat] at hmN hmn
  have hmass : (∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
      (∑ p ∈ primesUpTo n, (1 : ℝ) / p) ≤ Real.log 3 + 2 * |C| := by
    have ha := (abs_le.mp hmN).2
    have hb := (abs_le.mp hmn).1
    linarith [le_abs_self C]
  let P := primesUpTo N \ primesUpTo n
  have hsub := halasz_prime_cutoff_subset hnN
  have hterm (p : ℕ) (hp : p ∈ P) :
      (1 - (f p * conj (mrtArchimedeanTwist t p)).re) / (p : ℝ) ≤ 2 * (1 / (p : ℝ)) := by
    have hprime : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have hnrm : ‖f p * conj (mrtArchimedeanTwist t p)‖ ≤ 1 := by
      simpa only [norm_mul, norm_conj, mrtArchimedeanTwist_norm, mul_one] using hf p hprime.pos
    have hre := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnrm)
    have hnum : 1 - (f p * conj (mrtArchimedeanTwist t p)).re ≤ 2 := by linarith
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p)
  have hs := sum_le_sum (fun p hp => hterm p hp)
  rw [← mul_sum] at hs
  have heDist := sum_sdiff hsub (f := fun p : ℕ =>
    (1 - (f p * conj (mrtArchimedeanTwist t p)).re) / (p : ℝ))
  have heMass := sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / p)
  change (∑ p ∈ P, (1 - (f p * conj (mrtArchimedeanTwist t p)).re) / (p : ℝ)) +
    squaredDistance f (mrtArchimedeanTwist t) n = squaredDistance f (mrtArchimedeanTwist t) N at heDist
  change (∑ p ∈ P, (1 : ℝ) / p) + (∑ p ∈ primesUpTo n, (1 : ℝ) / p) =
    (∑ p ∈ primesUpTo N, (1 : ℝ) / p) at heMass
  dsimp [K]
  linarith

end TwoPointCorrelations

end OAI
end U38_10

section U38_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_bounded_smooth_summable (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (t : ℝ) :
    LSeriesSummable (halaszSmoothFunction f N) (1+(t:ℂ)*Complex.I) := by
  have hs := halasz_smooth_LSeries_summable (fun _ => (1:ℂ)) rfl
    (by intros; simp) (by intro n hn; simp) N t
  apply hs.norm.of_norm_bounded
  intro n
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term]
  by_cases hsm : n ∈ Nat.smoothNumbers (N+1)
  · simp only [LSeries.term, hn, ite_false, halaszSmoothFunction, hsm, ite_true,
      norm_div, norm_one]
    exact div_le_div_of_nonneg_right (hf n (Nat.pos_of_ne_zero hn)) (norm_nonneg _)
  · simp [LSeries.term, hn, halaszSmoothFunction, hsm]

end TwoPointCorrelations

end OAI
end U38_11

section U38_12
namespace OAI

namespace TwoPointCorrelations

open Complex MeasureTheory Erdos970 Finset

lemma halasz_LSeries_line_continuous (a : ℕ → ℂ) (ha : LSeriesSummable a 1) :
    Continuous (fun t : ℝ => LSeries a (1 + (t : ℂ) * Complex.I)) := by
  change Continuous (fun t : ℝ => ∑' n, LSeries.term a (1 + (t : ℂ) * Complex.I) n)
  refine continuous_tsum (u := fun n => ‖LSeries.term a 1 n‖) ?_ ha.norm ?_
  · intro n
    by_cases hn : n = 0
    · subst n
      simp only [LSeries.term_zero]
      exact continuous_const
    · simp_rw [LSeries.term_of_ne_zero hn]
      have hline : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (continuous_const (y := a n)).div
        (hline.const_cpow (Or.inl (by exact_mod_cast hn)))
        (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn)))
  · intro n t
    simp [LSeries.norm_term_eq]

lemma halasz_LSeries_line_bound (a : ℕ → ℂ) (ha : LSeriesSummable a 1) (t : ℝ) :
    ‖LSeries a (1 + (t : ℂ) * Complex.I)‖ ≤ ∑' n, ‖LSeries.term a 1 n‖ := by
  apply tsum_of_norm_bounded ha.norm.hasSum
  intro n
  simp [LSeries.norm_term_eq]

lemma halasz_LSeries_perron_integrable (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => LSeries a (1 + (t : ℂ) * Complex.I) *
      modFivePerronKernel x (1 + (t : ℂ) * Complex.I)) := by
  have hk := modFivePerronKernel_integrable hx (by norm_num : (1 / 2 : ℝ) ≤ 1)
  simp only [Complex.ofReal_one] at hk
  apply (hk.norm.const_mul (∑' n, ‖LSeries.term a 1 n‖)).mono'
    ((halasz_LSeries_line_continuous a ha).aestronglyMeasurable.mul hk.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  simp only [Pi.mul_apply]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (halasz_LSeries_line_bound a ha t) (norm_nonneg _)

lemma halasz_LSeries_window_integrable (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Integrable (fun t : ℝ => LSeries a (1 + (t : ℂ) * Complex.I) *
      halaszPerronWindowKernel x δ (1 + (t : ℂ) * Complex.I)) := by
  have hy : 0 < (1 + δ) * x := mul_pos (by linarith) hx
  have hi := (((halasz_LSeries_perron_integrable a ha hy).const_mul
    ((1 + δ : ℝ) : ℂ)).sub (halasz_LSeries_perron_integrable a ha hx)).div_const (δ : ℂ)
  apply hi.congr
  apply Filter.Eventually.of_forall
  intro t
  simp only [Pi.sub_apply]
  unfold halaszPerronWindowKernel
  ring

theorem halasz_window_perron (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ))
    (hynat : ∀ n : ℕ, (1 + δ) * x ≠ (n : ℝ)) :
    VerticalIntegral' (fun s => LSeries a s * halaszPerronWindowKernel x δ s) 1 =
      (((1 + δ : ℝ) : ℂ) * halaszTriangularSum a ((1 + δ) * x) -
        halaszTriangularSum a x) / (δ : ℂ) := by
  have hy : 0 < (1 + δ) * x := mul_pos (by linarith) hx
  have hxI := halasz_LSeries_perron_integrable a ha hx
  have hyI := halasz_LSeries_perron_integrable a ha hy
  have hxP := modFivePerron_finite_sum a hx (by norm_num : (1 / 2 : ℝ) ≤ 1) ha hxnat
  have hyP := modFivePerron_finite_sum a hy (by norm_num : (1 / 2 : ℝ) ≤ 1) ha hynat
  change _ = (((1 + δ : ℝ) : ℂ) * _ - _) / (δ : ℂ)
  rw [halaszTriangularSum, halaszTriangularSum, ← hxP, ← hyP]
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul, Complex.ofReal_one]
  have he (t : ℝ) : LSeries a (1 + (t : ℂ) * Complex.I) *
      halaszPerronWindowKernel x δ (1 + (t : ℂ) * Complex.I) =
      (((1 + δ : ℝ) : ℂ) * (LSeries a (1 + (t : ℂ) * Complex.I) *
        modFivePerronKernel ((1 + δ) * x) (1 + (t : ℂ) * Complex.I)) -
        LSeries a (1 + (t : ℂ) * Complex.I) * modFivePerronKernel x (1 + (t : ℂ) * Complex.I)) /
          (δ : ℂ) := by unfold halaszPerronWindowKernel; ring
  simp_rw [he]
  rw [integral_div, integral_sub (hyI.const_mul _) hxI, integral_const_mul]
  ring

theorem halasz_window_unsmoothing (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x B : ℝ} (hx : 0 < x) (m : ℕ) (hm : 0 < m)
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ))
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖VerticalIntegral' (fun s => LSeries a s * halaszPerronWindowKernel x (m / x) s) 1 -
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n‖ ≤ B * m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (1 + (m : ℝ) / x) * x = x + m := by field_simp
  have hynat (n : ℕ) : (1 + (m : ℝ) / x) * x ≠ (n : ℝ) := by
    rw [he]
    intro h
    by_cases hmn : m ≤ n
    · apply hxnat (n - m)
      rw [Nat.cast_sub hmn]
      linarith
    · have hnm : (n : ℝ) < m := by exact_mod_cast (Nat.lt_of_not_ge hmn)
      linarith
  rw [halasz_window_perron a ha hx (div_pos hmR hx) hxnat hynat, he]
  have hscale : (((1 + (m : ℝ) / x : ℝ) : ℂ) * halaszTriangularSum a (x + m) -
      halaszTriangularSum a x) / ((m : ℝ) / x : ℝ) =
      (((x + m : ℝ) : ℂ) * halaszTriangularSum a (x + m) -
        (x : ℂ) * halaszTriangularSum a x) / (m : ℂ) := by
    push_cast
    field_simp [hx.ne', Nat.ne_of_gt hm]
  rw [hscale]
  exact halasz_unsmoothing_error a hx m hm hB

end TwoPointCorrelations

end OAI
end U38_12

section U38_13
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszIntegerWindow (L : ℕ) (γ δ : ℝ) : Finset ℤ :=
  (Icc (-(L:ℤ)) L).filter (fun d => ‖((γ*(d:ℝ):ℝ):AddCircle (1:ℝ))‖≤δ)

lemma halasz_integer_window_size (L : ℕ) {γ δ : ℝ}
    (hγ : 0<γ) (hδ : 0≤δ) (hδhalf : δ≤1/2) :
    ((halaszIntegerWindow L γ δ).card:ℝ)≤4*(L:ℝ)*δ+2*L*γ+4*δ/γ+2 := by
  apply halasz_integer_window_card _ (Nat.cast_nonneg _) hγ hδ hδhalf
  intro d hd
  obtain ⟨hd,hn⟩ := mem_filter.mp hd
  refine ⟨?_,hn⟩
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  exact_mod_cast abs_le.mpr ⟨hl,hu⟩

lemma halasz_integer_window_trivial (L : ℕ) (γ δ : ℝ) :
    ((halaszIntegerWindow L γ δ).card:ℝ)≤2*(L:ℝ)+1 := by
  have h := card_filter_le (Icc (-(L:ℤ)) L)
    (fun d => ‖((γ*(d:ℝ):ℝ):AddCircle (1:ℝ))‖≤δ)
  have he : ((Icc (-(L:ℤ)) (L:ℤ)).card:ℤ)=2*(L:ℤ)+1 := by
    rw [Int.card_Icc_of_le]
    · ring
    · omega
  have heR : ((Icc (-(L:ℤ)) (L:ℤ)).card:ℝ)=2*(L:ℝ)+1 := by exact_mod_cast he
  change ((halaszIntegerWindow L γ δ).card:ℝ)≤_
  rw [← heR]
  exact_mod_cast h

theorem halasz_near_pair_count {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (L : Fin k → ℕ) (γ δ : Fin k → ℝ)
    (hγ : ∀ j,0<γ j) (hδ : ∀ j,0≤δ j) (hδquarter : ∀ j,δ j≤1/4)
    (hdiff : ∀ x y j, |f x j-f y j|≤(L j:ℤ)) :
    ((univ.filter (fun xy : ι×ι => HalaszWindowNear δ
      (halaszScaledFrequency γ (f xy.1)) (halaszScaledFrequency γ (f xy.2)))).card:ℝ)≤
      (halaszRepresentationCount f 0:ℝ)*
        ∏ j,min (2*(L j:ℝ)+1) (8*(L j:ℝ)*δ j+2*L j*γ j+8*δ j/γ j+2) := by
  let W := Fintype.piFinset (fun j => halaszIntegerWindow (L j) (γ j) (2*δ j))
  have hsub : univ.filter (fun xy : ι×ι => HalaszWindowNear δ
      (halaszScaledFrequency γ (f xy.1)) (halaszScaledFrequency γ (f xy.2))) ⊆
      univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W) := by
    intro xy hxy
    have hn := (mem_filter.mp hxy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr (abs_le.mp (hdiff xy.1 xy.2 j)),?_⟩
    have hh := hn j
    simpa only [halaszScaledFrequency,Pi.sub_apply,← AddCircle.coe_sub,
      ← mul_sub,← Int.cast_sub] using hh
  have hcount := (card_le_card hsub).trans (halasz_difference_set_count f W)
  have hW : (W.card:ℝ)≤∏ j,min (2*(L j:ℝ)+1) (8*(L j:ℝ)*δ j+2*L j*γ j+8*δ j/γ j+2) := by
    simp only [W,Fintype.card_piFinset,Nat.cast_prod]
    apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    intro j _
    have hh := halasz_integer_window_size (L j) (hγ j)
      (show 0≤2*δ j from mul_nonneg (by norm_num) (hδ j)) (show 2*δ j≤1/2 by linarith [hδquarter j])
    apply le_min (halasz_integer_window_trivial (L j) (γ j) (2*δ j))
    convert hh using 1; ring
  calc
    _ ≤ (W.card:ℝ)*(halaszRepresentationCount f 0:ℝ) := by exact_mod_cast hcount
    _ ≤ (∏ j,min (2*(L j:ℝ)+1) (8*(L j:ℝ)*δ j+2*L j*γ j+8*δ j/γ j+2))*
        (halaszRepresentationCount f 0:ℝ) :=
      mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

theorem halasz_near_pair_count_abs {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (L : Fin k → ℕ) (γ δ : Fin k → ℝ)
    (hγ : ∀ j,γ j≠0) (hδ : ∀ j,0≤δ j) (hδquarter : ∀ j,δ j≤1/4)
    (hdiff : ∀ x y j, |f x j-f y j|≤(L j:ℤ)) :
    ((univ.filter (fun xy : ι×ι => HalaszWindowNear δ
      (halaszScaledFrequency γ (f xy.1)) (halaszScaledFrequency γ (f xy.2)))).card:ℝ)≤
      (halaszRepresentationCount f 0:ℝ)*
        ∏ j,min (2*(L j:ℝ)+1)
          (8*(L j:ℝ)*δ j+2*L j* |γ j| +8*δ j/ |γ j| +2) := by
  have he : (univ.filter (fun xy : ι×ι => HalaszWindowNear δ
      (halaszScaledFrequency γ (f xy.1)) (halaszScaledFrequency γ (f xy.2)))) =
      univ.filter (fun xy : ι×ι => HalaszWindowNear δ
        (halaszScaledFrequency (fun j => |γ j|) (f xy.1))
        (halaszScaledFrequency (fun j => |γ j|) (f xy.2))) := by
    ext xy
    simp only [mem_filter,halasz_scaled_near_abs γ δ]
  rw [he]
  exact halasz_near_pair_count f L (fun j => |γ j|) δ
    (fun j => abs_pos.mpr (hγ j)) hδ hδquarter hdiff

end TwoPointCorrelations

end OAI
end U38_13

section U38_14
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_large_prime_divisors {L r m : ℕ} (hL : 0<L) (hm : 0<m)
    (hbound : m<L^r) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ L≤p) :
    (P.filter (fun p => p∣m)).card<r := by
  let D := P.filter (fun p => p∣m)
  have hsub : D⊆m.primeFactors := by
    intro p hp
    obtain ⟨hpP,hpm⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hpP).1,hpm,hm.ne'⟩
  have hdvd : (∏ p∈D, p)∣m :=
    (prod_dvd_prod_of_subset D m.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd m)
  have hprod : L^D.card≤∏ p∈D, p := by
    calc
      L^D.card = ∏ _p∈D, L := by simp
      _ ≤ ∏ p∈D, p := prod_le_prod (fun p hp => (hP p (mem_filter.mp hp).1).2)
  by_contra! hn
  change r≤D.card at hn
  have hpow : L^r≤L^D.card := Nat.pow_le_pow_right hL hn
  have hle := Nat.le_of_dvd hm hdvd
  exact (not_lt_of_ge (hpow.trans (hprod.trans hle))) hbound

lemma halasz_congruent_prime_count {L r N : ℕ} (hL : 0<L) (hN : N≤L^r)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ L≤p)
    (a b : Fin N) (hab : a≠b) :
    (P.filter (fun p => (((a.val+1:ℕ):ZMod p)=((b.val+1:ℕ):ZMod p)))).card≤r := by
  let m := Nat.dist (a.val+1) (b.val+1)
  have hm : 0<m := Nat.dist_pos_of_ne (fun h => hab (Fin.ext (by omega)))
  have hmN : m<N := by dsimp [m,Nat.dist]; have := a.isLt; have := b.isLt; omega
  have hd := halasz_large_prime_divisors hL hm (hmN.trans_le hN) P hP
  apply le_trans _ hd.le
  apply card_le_card
  intro p hp
  obtain ⟨hp,hcong⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,?_⟩
  have hmod := (ZMod.natCast_eq_natCast_iff (a.val+1) (b.val+1) p).mp hcong
  change p∣Nat.dist (a.val+1) (b.val+1)
  rcases le_total (a.val+1) (b.val+1) with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact (Nat.modEq_iff_dvd' h).mp hmod
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact (Nat.modEq_iff_dvd' h).mp hmod.symm

theorem halasz_bad_residue_prime_count {L r N ℓ : ℕ} (hL : 0<L) (hN : N≤L^r)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ L≤p)
    (x : Fin ℓ → Fin N) (hx : Function.Injective x) :
    (P.filter (fun p => ¬Function.Injective
      (fun i => (((x i).val+1:ℕ):ZMod p)))).card≤ℓ^2*r := by
  let I := (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun ij => ij.1≠ij.2)
  let B := fun ij : Fin ℓ × Fin ℓ => P.filter (fun p =>
    ((((x ij.1).val+1:ℕ):ZMod p)=(((x ij.2).val+1:ℕ):ZMod p)))
  have hsub : (P.filter (fun p => ¬Function.Injective
      (fun i => (((x i).val+1:ℕ):ZMod p))))⊆I.biUnion B := by
    intro p hp
    obtain ⟨hpP,hbad⟩ := mem_filter.mp hp
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hbad
    exact mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hne⟩,
      mem_filter.mpr ⟨hpP,hij⟩⟩
  have hI : I.card≤ℓ^2 := by
    calc
      I.card ≤ (univ : Finset (Fin ℓ × Fin ℓ)).card := card_filter_le _ _
      _ = ℓ^2 := by simp [pow_two]
  calc
    _ ≤ (I.biUnion B).card := card_le_card hsub
    _ ≤ I.card*r := card_biUnion_le_card_mul I B r (fun ij hij =>
      halasz_congruent_prime_count hL hN P hP _ _ (fun h => (mem_filter.mp hij).2 (hx h)))
    _ ≤ ℓ^2*r := Nat.mul_le_mul_right _ hI

theorem halasz_exists_good_prime {L r N ℓ : ℕ} (hL : 0<L) (hN : N≤L^r)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ L≤p) (hcard : 2*(ℓ^2*r)<P.card)
    (x y : Fin ℓ → Fin N) (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ p∈P, Function.Injective (fun i => (((x i).val+1:ℕ):ZMod p)) ∧
      Function.Injective (fun i => (((y i).val+1:ℕ):ZMod p)) := by
  let Bx := P.filter (fun p => ¬Function.Injective (fun i => (((x i).val+1:ℕ):ZMod p)))
  let By := P.filter (fun p => ¬Function.Injective (fun i => (((y i).val+1:ℕ):ZMod p)))
  by_contra! hn
  have hsub : P⊆Bx∪By := by
    intro p hp
    by_cases hxp : Function.Injective (fun i => (((x i).val+1:ℕ):ZMod p))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hn p hp hxp⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hxp⟩)
  have hbX := halasz_bad_residue_prime_count hL hN P hP x hx
  have hbY := halasz_bad_residue_prime_count hL hN P hP y hy
  have hbad := (card_le_card hsub).trans (card_union_le Bx By)
  change P.card≤Bx.card+By.card at hbad
  change Bx.card≤ℓ^2*r at hbX
  change By.card≤ℓ^2*r at hbY
  omega

end TwoPointCorrelations

end OAI
end U38_14

section U38_15
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem major_arc_typical_perturbed_sharp {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hFm : ∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) (hF : OneBounded F)
    (q : ℕ) (hq : 0 < q) (r : ℤ) (X H : ℕ) (hH : 0 < H)
    (A : ℝ) (hA : 0 ≤ A) (β : ℝ)
    (havoid : ∀ d ∈ q.divisors, mrtPrimeAvoids (J.biUnion P) d)
    (hshort : ∀ h : ℕ, 1 ≤ h → h ≤ H →
      ∀ d : {d : ℕ // d ∈ q.divisors}, ∀ χ : DirichletCharacter ℂ (q/d.val),
        (d.val:ℝ)*shortExponentialIntegral (mrtTypicalCoefficient J P (twistByCharacter F χ))
          (X/d.val+1) (h/d.val+1) 0 ≤ A/(d.val:ℝ)) :
    shortExponentialIntegral (mrtTypicalCoefficient J P F) X H ((r:ℝ)/q+β) ≤
      (1+2*Real.pi*|β| *H)*Real.sqrt (q:ℝ)*((1+Real.log q)*A+(q:ℝ)*X) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hK : 0 ≤ Real.sqrt (q:ℝ)*((1+Real.log q)*A+(q:ℝ)*X) := by
    have hl := Real.log_nonneg hq1
    positivity
  have hh := major_arc_integral_perturbation_uniform (mrtTypicalCoefficient J P F)
    X H hH ((r:ℝ)/q) β _ hK (fun h hh hhH =>
      major_arc_typical_rational_sharp J P hP F hFm hF q hq r X h A hA havoid (hshort h hh hhH))
  simpa only [mul_assoc] using hh

lemma major_arc_twist_complete {q : ℕ} (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b)
    (χ : DirichletCharacter ℂ q) :
    ∀ a b, 0 < a → 0 < b → twistByCharacter F χ (a*b)=twistByCharacter F χ a*twistByCharacter F χ b := by
  intro a b ha hb
  simp only [twistByCharacter,hF a b ha hb,Nat.cast_mul,map_mul]
  ring

lemma major_arc_divisor_distance {F : ℕ → ℂ} {X H : ℕ} {M : ℝ}
    (hd : MRTDistanceLowerBound F X H M) (q : ℕ) (hq : 0 < q)
    (hqmax : (q:ℝ) ≤ mrtModulusCutoff X H)
    (d : {d : ℕ // d ∈ q.divisors}) (χ : DirichletCharacter ℂ (q/d.val))
    (t : ℝ) (ht : |t| ≤ X) :
    M ≤ squaredDistance (twistByCharacter F χ) (mrtArchimedeanTwist t) X := by
  apply hd.major_arc_character (q/d.val) (major_arc_divisor_quotient_pos hq d) _ χ t ht
  exact (show ((q/d.val:ℕ):ℝ) ≤ q by exact_mod_cast Nat.div_le_self q d.val).trans hqmax

end TwoPointCorrelations

end OAI
end U38_15

section U38_16
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma mrt_arc_combined_divisor {W : ℝ} {d b : ℕ}
    (hW : 0 ≤ W) (hd : (d : ℝ) ≤ W ^ (5 : ℕ)) (hb : (b : ℝ) ≤ W) :
    ((d * b : ℕ) : ℝ) ≤ W ^ (6 : ℕ) := by
  push_cast
  calc
    (d : ℝ) * b ≤ W ^ (5 : ℕ) * W :=
      mul_le_mul hd hb (Nat.cast_nonneg b) (pow_nonneg hW _)
    _ = _ := by ring

lemma mrt_arc_quotient_window_lower {W H : ℝ} {h c : ℕ}
    (hW : 0 < W) (hc : 0 < c) (hcW : (c : ℝ) ≤ W ^ (6 : ℕ))
    (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) :
    H / W ^ (8 : ℕ) ≤ (h / c + 1 : ℕ) := by
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hquot : (h : ℝ) / c < (h / c + 1 : ℕ) := by
    apply (div_lt_iff₀ hcr).mpr
    have ht : (h : ℝ) < (c : ℝ) * (h / c + 1 : ℕ) := by
      exact_mod_cast Nat.lt_mul_div_succ h hc
    simpa only [mul_comm] using ht
  calc
    H / W ^ (8 : ℕ) = (H / W ^ (2 : ℕ)) / W ^ (6 : ℕ) := by
      rw [div_div, ← pow_add]
    _ ≤ (h : ℝ) / W ^ (6 : ℕ) := div_le_div_of_nonneg_right hh (pow_nonneg hW.le _)
    _ ≤ (h : ℝ) / c := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hcr hcW
    _ ≤ _ := hquot.le

lemma mrt_arc_quotient_window_power {W H : ℝ} {h c : ℕ}
    (hW : 1 ≤ W) (hH : W ^ (250 : ℕ) ≤ H)
    (hc : 0 < c) (hcW : (c : ℝ) ≤ W ^ (6 : ℕ))
    (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) :
    W ^ (242 : ℕ) ≤ (h / c + 1 : ℕ) := by
  have hW0 : 0 < W := by linarith
  calc
    W ^ (242 : ℕ) = W ^ (250 : ℕ) / W ^ (8 : ℕ) := by
      rw [show (250 : ℕ) = 242 + 8 by decide, pow_add]
      exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hW0.ne')).symm
    _ ≤ H / W ^ (8 : ℕ) := div_le_div_of_nonneg_right hH (pow_nonneg hW0.le _)
    _ ≤ _ := mrt_arc_quotient_window_lower hW0 hc hcW hh

lemma mrt_arc_quotient_window_log {W H : ℝ} {h c : ℕ}
    (hW : 1 ≤ W) (hH : W ^ (250 : ℕ) ≤ H)
    (hc : 0 < c) (hcW : (c : ℝ) ≤ W ^ (6 : ℕ))
    (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) :
    (121 / 125 : ℝ) * Real.log H ≤ Real.log (h / c + 1 : ℕ) := by
  have hW0 : 0 < W := by linarith
  have hH0 : 0 < H := (by positivity : (0 : ℝ) < W ^ (250 : ℕ)).trans_le hH
  have hpow := Real.log_le_log (by positivity : (0 : ℝ) < W ^ (250 : ℕ)) hH
  rw [Real.log_pow] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have hlo := Real.log_le_log (div_pos hH0 (pow_pos hW0 8))
    (mrt_arc_quotient_window_lower hW0 hc hcW hh)
  rw [Real.log_div hH0.ne' (pow_ne_zero 8 hW0.ne'), Real.log_pow] at hlo
  norm_num only [Nat.cast_ofNat] at hlo
  linarith

lemma mrt_arc_quotient_prime_ratio {W H Q : ℝ} {h c : ℕ}
    (hW : 0 < W) (hH : 0 < H) (hQ : Q ≤ H / W ^ (3 : ℕ))
    (hc : 0 < c) (hcW : (c : ℝ) ≤ W ^ (6 : ℕ))
    (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) :
    Q / (h / c + 1 : ℕ) ≤ W ^ (5 : ℕ) := by
  have hlen := mrt_arc_quotient_window_lower hW hc hcW hh
  have hlen0 : (0 : ℝ) < (h / c + 1 : ℕ) := by positivity
  apply (div_le_iff₀ hlen0).mpr
  calc
    Q ≤ H / W ^ (3 : ℕ) := hQ
    _ = W ^ (5 : ℕ) * (H / W ^ (8 : ℕ)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlen (pow_nonneg hW.le _)

theorem mrt_arc_quotient_outer_logs :
    ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log (X : ℝ) ∧
      ∀ W : ℝ, 1 ≤ W → W ≤ (Real.log (X : ℝ)) ^ (1 / 170 : ℝ) →
      ∀ c : ℕ, 0 < c → (c : ℝ) ≤ W ^ (6 : ℕ) →
        Real.log (X : ℝ) / 2 ≤ Real.log (X / c + 1 : ℕ) ∧
        Real.log (X / c + 1 : ℕ) ≤ 2 * Real.log (X : ℝ) := by
  filter_upwards [mrt_correction_outer_log_scale] with X hX
  refine ⟨hX.1, ?_⟩
  intro W hW hWX c hc hcW
  have hW0 : 0 < W := by linarith
  have hL0 : 0 < Real.log (X : ℝ) := by linarith [hX.1]
  have hv1 : 1 ≤ W ^ (6 / 5 : ℝ) := Real.one_le_rpow hW (by norm_num)
  have hv : W ^ (6 / 5 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) := by
    calc
      _ ≤ ((Real.log (X : ℝ)) ^ (1 / 170 : ℝ)) ^ (6 / 5 : ℝ) :=
        Real.rpow_le_rpow hW0.le hWX (by norm_num)
      _ = (Real.log (X : ℝ)) ^ (3 / 425 : ℝ) := by
        rw [← Real.rpow_mul hL0.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [hX.1]) (by norm_num)
  have hp : (W ^ (6 / 5 : ℝ)) ^ (5 : ℕ) = W ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW0.le]
    norm_num
  exact hX.2 _ hv1 hv c hc (by rwa [hp])

lemma mrt_arc_long_prefix_quotient_lower {W H : ℝ} {h c : ℕ}
    (hW : 0 < W) (hc : 0 < c) (hcW : (c:ℝ) ≤ W^6)
    (hh : H/W^4 ≤ (h:ℝ)) :
    H/W^10 ≤ (h/c+1:ℕ) := by
  have hcr : (0:ℝ) < c := by exact_mod_cast hc
  have hquot : (h:ℝ)/c < (h/c+1:ℕ) := by
    apply (div_lt_iff₀ hcr).mpr
    have ht : (h:ℝ) < (c:ℝ)*(h/c+1:ℕ) := by
      exact_mod_cast Nat.lt_mul_div_succ h hc
    simpa only [mul_comm] using ht
  calc
    H/W^10 = (H/W^4)/W^6 := by rw [div_div,← pow_add]
    _ ≤ (h:ℝ)/W^6 := div_le_div_of_nonneg_right hh (pow_nonneg hW.le _)
    _ ≤ (h:ℝ)/c := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hcr hcW
    _ ≤ _ := hquot.le

lemma mrt_arc_long_prefix_quotient_power {W H : ℝ} {h c : ℕ}
    (hW : 1 ≤ W) (hH : W^250 ≤ H)
    (hc : 0 < c) (hcW : (c:ℝ) ≤ W^6)
    (hh : H/W^4 ≤ (h:ℝ)) :
    W^240 ≤ (h/c+1:ℕ) := by
  have hW0 : 0 < W := by linarith
  calc
    W^240 = W^250/W^10 := by
      rw [show (250:ℕ)=240+10 by decide,pow_add]
      exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hW0.ne')).symm
    _ ≤ H/W^10 := div_le_div_of_nonneg_right hH (pow_nonneg hW0.le _)
    _ ≤ _ := mrt_arc_long_prefix_quotient_lower hW0 hc hcW hh

lemma mrt_arc_long_prefix_quotient_log {W H : ℝ} {h c : ℕ}
    (hW : 1 ≤ W) (hH : W^250 ≤ H)
    (hc : 0 < c) (hcW : (c:ℝ) ≤ W^6)
    (hh : H/W^4 ≤ (h:ℝ)) :
    (24/25:ℝ)*Real.log H ≤ Real.log (h/c+1:ℕ) := by
  have hW0 : 0 < W := by linarith
  have hH0 : 0 < H := (by positivity : (0 : ℝ) < W ^ (250 : ℕ)).trans_le hH
  have hpow := Real.log_le_log (by positivity : (0 : ℝ) < W ^ (250 : ℕ)) hH
  rw [Real.log_pow] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have hlo := Real.log_le_log (div_pos hH0 (pow_pos hW0 10))
    (mrt_arc_long_prefix_quotient_lower hW0 hc hcW hh)
  rw [Real.log_div hH0.ne' (pow_ne_zero 10 hW0.ne'),Real.log_pow] at hlo
  norm_num only [Nat.cast_ofNat] at hlo
  linarith

lemma mrt_arc_long_prefix_prime_ratio {W H Q : ℝ} {h c : ℕ}
    (hW : 0 < W) (hQ : Q ≤ H/W^3)
    (hc : 0 < c) (hcW : (c:ℝ) ≤ W^6)
    (hh : H/W^4 ≤ (h:ℝ)) :
    Q/(h/c+1:ℕ) ≤ W^7 := by
  have hlen := mrt_arc_long_prefix_quotient_lower hW hc hcW hh
  have hlen0 : (0:ℝ) < (h/c+1:ℕ) := by positivity
  apply (div_le_iff₀ hlen0).mpr
  calc
    Q ≤ H/W^3 := hQ
    _ = W^7*(H/W^10) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlen (pow_nonneg hW.le _)

end TwoPointCorrelations

end OAI
end U38_16

section U38_17
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma mrt_sqrt_modulus_power {W : ℝ} (hW : 0 < W) :
    Real.sqrt W * W ^ (1 / 100 : ℝ) = W ^ (51 / 100 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hW]
  norm_num

theorem mrt_sqrt_modulus_log_saving :
    ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, 1 ≤ W → W ≤ L ^ (1 / 170 : ℝ) →
      Real.sqrt W * W ^ (1 / 100 : ℝ) *
        Real.sqrt (Real.log L / L ^ (1 / 100 : ℝ)) ≤ L ^ (-(1 / 700 : ℝ)) := by
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with L hs hL
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hp : 0 ≤ L ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hL0.le _
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_nonneg hp, one_mul] at hs
  intro W hW hWL
  have hW0 : 0 < W := by linarith
  have hmod : Real.sqrt W * W ^ (1 / 100 : ℝ) ≤ L ^ (3 / 1000 : ℝ) := by
    rw [mrt_sqrt_modulus_power hW0]
    calc
      _ ≤ (L ^ (1 / 170 : ℝ)) ^ (51 / 100 : ℝ) :=
        Real.rpow_le_rpow hW0.le hWL (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hL0.le]; norm_num
  have hratio : Real.log L / L ^ (1 / 100 : ℝ) ≤ L ^ (-(9 / 1000 : ℝ)) := by
    calc
      _ ≤ L ^ (1 / 1000 : ℝ) / L ^ (1 / 100 : ℝ) :=
        div_le_div_of_nonneg_right hs (Real.rpow_nonneg hL0.le _)
      _ = _ := by rw [← Real.rpow_sub hL0]; norm_num
  have hsqrt : Real.sqrt (Real.log L / L ^ (1 / 100 : ℝ)) ≤
      L ^ (-(9 / 2000 : ℝ)) := by
    calc
      _ ≤ Real.sqrt (L ^ (-(9 / 1000 : ℝ))) := Real.sqrt_le_sqrt hratio
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]; norm_num
  calc
    _ ≤ L ^ (3 / 1000 : ℝ) * L ^ (-(9 / 2000 : ℝ)) :=
      mul_le_mul hmod hsqrt (Real.sqrt_nonneg _) (Real.rpow_nonneg hL0.le _)
    _ = L ^ (-(3 / 2000 : ℝ)) := by rw [← Real.rpow_add hL0]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

lemma mrt_arc_outer_quarter {L : ℝ} (hL : 1 ≤ L) :
    (L ^ (1 / 170 : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ L ^ (-(1 / 700 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  rw [← Real.rpow_mul hL0.le]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

lemma mrt_arc_short_quarter {H : ℝ} (hlog : 1 ≤ Real.log H)
    (hloglog : 1 ≤ Real.log (Real.log H)) :
    ((Real.log H) ^ (5 : ℕ)) ^ (-(1 / 4 : ℝ)) ≤
      Real.log (Real.log H) / Real.log H := by
  have hL0 : 0 < Real.log H := by linarith
  rw [mrt_correction_fifth_tail hL0.le]
  calc
    _ ≤ (Real.log H) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
    _ = 1 / Real.log H := by rw [Real.rpow_neg_one]; simp only [one_div]
    _ ≤ _ := div_le_div_of_nonneg_right hloglog hL0.le

lemma mrt_arc_exp_quarter (M : ℝ) :
    (Real.exp (M / 5)) ^ (-(1 / 4 : ℝ)) = Real.exp (-M / 20) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

lemma mrt_arc_exp_modulus {W M : ℝ} (hW : 0 < W) (hM : 0 ≤ M)
    (hWM : W ≤ Real.exp (M / 5)) :
    Real.sqrt W * W ^ (1 / 100 : ℝ) * Real.exp (-M / 5) ≤ Real.exp (-M / 20) := by
  rw [mrt_sqrt_modulus_power hW]
  calc
    _ ≤ (Real.exp (M / 5)) ^ (51 / 100 : ℝ) * Real.exp (-M / 5) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hW.le hWM (by norm_num)) (Real.exp_pos _).le
    _ = Real.exp (-(49 / 500 : ℝ) * M) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

noncomputable def mrtArcParameter (L H M : ℝ) : ℝ :=
  min ((Real.log H) ^ (5 : ℕ)) (min (L ^ (1 / 170 : ℝ)) (Real.exp (M / 5)))

lemma mrt_min_rpow_le_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ) :
    (min a b) ^ s ≤ a ^ s + b ^ s := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  · rw [min_eq_right hba]
    exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)

lemma mrt_arc_parameter_bounds {L H M : ℝ} (hL : 1 ≤ L)
    (hlog : 1 ≤ Real.log H) (hM : 0 ≤ M) :
    1 ≤ mrtArcParameter L H M ∧
      mrtArcParameter L H M ≤ (Real.log H) ^ (5 : ℕ) ∧
      mrtArcParameter L H M ≤ L ^ (1 / 170 : ℝ) ∧
      mrtArcParameter L H M ≤ Real.exp (M / 5) := by
  have ha : 1 ≤ (Real.log H) ^ (5 : ℕ) := one_le_pow₀ hlog
  have hb : 1 ≤ L ^ (1 / 170 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hc : 1 ≤ Real.exp (M / 5) := Real.one_le_exp (by positivity)
  exact ⟨le_min ha (le_min hb hc), min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

lemma mrt_arc_parameter_quarter {L H M : ℝ} (hL : 1 ≤ L)
    (hlog : 1 ≤ Real.log H) (hloglog : 1 ≤ Real.log (Real.log H)) :
    (mrtArcParameter L H M) ^ (-(1 / 4 : ℝ)) ≤
      Real.log (Real.log H) / Real.log H + L ^ (-(1 / 700 : ℝ)) + Real.exp (-M / 20) := by
  have hA : 0 ≤ (Real.log H) ^ (5 : ℕ) := pow_nonneg (by linarith) _
  have hB : 0 ≤ L ^ (1 / 170 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hC : 0 ≤ Real.exp (M / 5) := (Real.exp_pos _).le
  have hh := mrt_min_rpow_le_sum hA (le_min hB hC) (-(1 / 4 : ℝ))
  have hi := mrt_min_rpow_le_sum hB hC (-(1 / 4 : ℝ))
  change (min ((Real.log H) ^ (5 : ℕ)) (min (L ^ (1 / 170 : ℝ)) (Real.exp (M / 5)))) ^
    (-(1 / 4 : ℝ)) ≤ _
  have ht := mrt_arc_short_quarter hlog hloglog
  have hl := mrt_arc_outer_quarter hL
  rw [mrt_arc_exp_quarter] at hi
  linarith

end TwoPointCorrelations

end OAI
end U38_17

section U38_18
namespace OAI

namespace TwoPointCorrelations

open scoped Classical 

noncomputable def mrtCharacterPrimeLogTerm {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) : ℂ :=
  if n.Prime then χ n*(Real.log (n:ℝ):ℂ)/(n:ℂ)^s else 0

noncomputable def mrtCharacterPrimePowerCoefficient {q : ℕ}
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n*(halaszPrimePowerWeight n:ℂ)

lemma mrt_character_prime_power_term_bound {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1≤s.re) (n : ℕ) :
    ‖LSeries.term (mrtCharacterPrimePowerCoefficient χ) s n‖≤
      halaszPrimePowerWeight n/(n:ℝ) := by
  calc
    _ ≤ ‖LSeries.term (mrtCharacterPrimePowerCoefficient χ) (1:ℂ) n‖ :=
      LSeries.norm_term_le_of_re_le_re _ hs n
    _ ≤ ‖LSeries.term (fun n => (halaszPrimePowerWeight n:ℂ)) (1:ℂ) n‖ := by
      apply LSeries.norm_term_le
      rw [mrtCharacterPrimePowerCoefficient,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ = _ := by
      rw [LSeries.norm_term_eq]
      by_cases hn : n=0
      · simp [hn]
      · simp only [hn,ite_false,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (halaszPrimePowerWeight_nonneg n),Complex.one_re,Real.rpow_one]

lemma mrt_character_prime_power_summable {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1≤s.re) :
    LSeriesSummable (mrtCharacterPrimePowerCoefficient χ) s := by
  exact halaszPrimePowerWeight_summable.of_norm_bounded
    (mrt_character_prime_power_term_bound χ hs)

lemma mrt_character_prime_power_LSeries_bound {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1≤s.re) :
    ‖LSeries (mrtCharacterPrimePowerCoefficient χ) s‖≤halaszPrimePowerConstant := by
  apply (norm_tsum_le_tsum_norm (mrt_character_prime_power_summable χ hs).norm).trans
  exact (mrt_character_prime_power_summable χ hs).norm.tsum_le_tsum
    (mrt_character_prime_power_term_bound χ hs) halaszPrimePowerWeight_summable

lemma mrt_character_mangoldt_term_split {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    LSeries.term ((fun n : ℕ => (χ n : ℂ))*(fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s n =
      mrtCharacterPrimeLogTerm χ s n+
        LSeries.term (mrtCharacterPrimePowerCoefficient χ) s n := by
  by_cases hn : n=0
  · simp [hn,mrtCharacterPrimeLogTerm]
  · rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn]
    by_cases hp : n.Prime
    · simp [mrtCharacterPrimeLogTerm,hp,mrtCharacterPrimePowerCoefficient,
        halaszPrimePowerWeight,ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [mrtCharacterPrimeLogTerm,hp,mrtCharacterPrimePowerCoefficient,
        halaszPrimePowerWeight]

lemma mrt_character_prime_log_summable {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    Summable (mrtCharacterPrimeLogTerm χ s) := by
  have hm := χ.LSeriesSummable_twist_vonMangoldt hs
  have hp := mrt_character_prime_power_summable χ hs.le
  change Summable (LSeries.term ((fun n : ℕ => (χ n : ℂ))*(fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s) at hm
  change Summable (LSeries.term (mrtCharacterPrimePowerCoefficient χ) s) at hp
  refine (hm.sub hp).congr ?_
  intro n
  rw [mrt_character_mangoldt_term_split]
  ring

theorem mrt_character_logDerivative_prime_series {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    -logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) s =
      (∑' n : ℕ, mrtCharacterPrimeLogTerm χ s n)+
        LSeries (mrtCharacterPrimePowerCoefficient χ) s := by
  have hm := χ.LSeries_twist_vonMangoldt_eq hs
  rw [neg_div] at hm
  change LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s = -logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) s at hm
  rw [← hm]
  change (∑' n, LSeries.term ((fun n : ℕ => (χ n : ℂ))*(fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s n) = _
  simp_rw [mrt_character_mangoldt_term_split]
  exact (mrt_character_prime_log_summable χ hs).tsum_add
    (mrt_character_prime_power_summable χ hs.le)

theorem mrt_character_logDerivative_prime_error {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    ‖-logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) s-(∑' n : ℕ, mrtCharacterPrimeLogTerm χ s n)‖≤
      halaszPrimePowerConstant := by
  rw [mrt_character_logDerivative_prime_series χ hs,add_sub_cancel_left]
  exact mrt_character_prime_power_LSeries_bound χ hs.le

theorem mrt_character_logDerivative_real_prime_error {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    |-(logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) s).re-
      (∑' n : ℕ, mrtCharacterPrimeLogTerm χ s n).re|≤halaszPrimePowerConstant := by
  simpa only [Complex.sub_re,Complex.neg_re] using
    (Complex.abs_re_le_norm (-logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) s-
      (∑' n : ℕ, mrtCharacterPrimeLogTerm χ s n))).trans
      (mrt_character_logDerivative_prime_error χ hs)

lemma mrt_character_logDerivative_upper_of_prime_lower {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) {B : ℝ}
    (hprime : -B≤(∑' n : ℕ, mrtCharacterPrimeLogTerm χ s n).re) :
    (logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) s).re≤B+halaszPrimePowerConstant := by
  have he := (abs_le.mp (mrt_character_logDerivative_real_prime_error χ hs)).1
  linarith

theorem mrt_character_LSeries_sigma_lower_of_prime_sum {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hq : 0<q) (t : ℝ)
    {Y X : ℕ} (hY : 1≤Real.log (Y:ℝ)) (hYX : Y≤X)
    {K : ℝ} (hK : 0≤K)
    (hprime : ∀ σ ∈ Set.Ioo (1+1/Real.log (X:ℝ)) (1+1/Real.log (Y:ℝ)),
      -(K*Real.log (Y:ℝ))≤
        (∑' n : ℕ, mrtCharacterPrimeLogTerm χ ((σ:ℂ)-(t:ℂ)*Complex.I) n).re) :
    -K-halaszPrimePowerConstant≤
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (Y:ℝ):ℝ)-(t:ℂ)*Complex.I)‖ := by
  have hY0 : (0:ℝ)<Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hlog : Real.log (Y:ℝ)≤Real.log (X:ℝ) :=
    Real.log_le_log hY0 (by exact_mod_cast hYX)
  have hLX : 0<Real.log (X:ℝ) := by linarith
  have hh := mrt_character_LSeries_sigma_lower χ hq t hY hYX
    (add_nonneg hK halaszPrimePowerConstant_nonneg) (K := K+halaszPrimePowerConstant)
    (by
      intro σ hσ
      have hs : 1<((σ:ℂ)-(t:ℂ)*Complex.I).re := by
        have ha : 1<1+1/Real.log (X:ℝ) := by linarith [one_div_pos.mpr hLX]
        simpa using ha.trans hσ.1
      have hb := mrt_character_logDerivative_upper_of_prime_lower χ hs (hprime σ hσ)
      have hc := mul_le_mul_of_nonneg_left hY halaszPrimePowerConstant_nonneg
      nlinarith)
  linarith

end TwoPointCorrelations

end OAI
end U38_18

section U38_19
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

def minorArcDyadicPrimes (P : Finset ℕ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p => Nat.log 2 p = j)

lemma minor_arc_dyadic_primes_bounds (P : Finset ℕ) (j p : ℕ)
    (hp : p ∈ minorArcDyadicPrimes P j) (hp0 : 0 < p) :
    2 ^ j ≤ p ∧ p ≤ 2 * 2 ^ j :=
  minor_arc_dyadic_prime_bounds hp0 (mem_filter.mp hp).2

lemma minor_arc_bilinear_dyadic_partition (J P : Finset ℕ)
    (hJ : ∀ p ∈ P, Nat.log 2 p ∈ J) (M H d k : ℕ)
    (a c : ℕ → ℂ) (α : ℝ) :
    minorArcBilinearWindow P M H d a c α k =
      ∑ j ∈ J, minorArcBilinearWindow (minorArcDyadicPrimes P j) M H d a c α k := by
  unfold minorArcBilinearWindow
  have hp (m : ℕ) : (∑ j ∈ J, ∑ p ∈ minorArcDyadicPrimes P j,
      minorArcWindowTerm M (d * p) k H (c p) (α * p) m) =
      ∑ p ∈ P, minorArcWindowTerm M (d * p) k H (c p) (α * p) m :=
    sum_fiberwise_of_maps_to hJ _
  rw [sum_comm (s := J) (t := range M)]
  apply sum_congr rfl
  intro m _
  rw [← mul_sum, hp]

lemma minor_arc_bilinear_dyadic_cutoffs (J P : Finset ℕ)
    (hJ : ∀ p ∈ P, Nat.log 2 p ∈ J) (M H d k : ℕ) (N : ℕ → ℕ)
    (hM : ∀ p ∈ P, (k + H) / (d * p) < M)
    (hN : ∀ j ∈ J, ∀ p ∈ minorArcDyadicPrimes P j, (k + H) / (d * p) < N j)
    (a c : ℕ → ℂ) (α : ℝ) :
    minorArcBilinearWindow P M H d a c α k =
      ∑ j ∈ J, minorArcBilinearWindow (minorArcDyadicPrimes P j) (N j) H d a c α k := by
  rw [minor_arc_bilinear_dyadic_partition J P hJ]
  apply sum_congr rfl
  intro j hj
  exact minor_arc_bilinear_cutoff_eq (minorArcDyadicPrimes P j) M (N j) H d k
    (fun p hp => hM p (mem_filter.mp hp).1) (hN j hj) a c α

lemma minor_arc_bilinear_dyadic_sum_le (J P : Finset ℕ)
    (hJ : ∀ p ∈ P, Nat.log 2 p ∈ J) (X M H d : ℕ) (N : ℕ → ℕ)
    (hM : ∀ k ∈ range X, ∀ p ∈ P, (k + H) / (d * p) < M)
    (hN : ∀ j ∈ J, ∀ k ∈ range X, ∀ p ∈ minorArcDyadicPrimes P j,
      (k + H) / (d * p) < N j)
    (a c : ℕ → ℂ) (α : ℝ) :
    (∑ k ∈ range X, ‖minorArcBilinearWindow P M H d a c α k‖) ≤
      ∑ j ∈ J, ∑ k ∈ range X,
        ‖minorArcBilinearWindow (minorArcDyadicPrimes P j) (N j) H d a c α k‖ := by
  calc
    _ ≤ ∑ k ∈ range X, ∑ j ∈ J,
        ‖minorArcBilinearWindow (minorArcDyadicPrimes P j) (N j) H d a c α k‖ := by
      apply sum_le_sum
      intro k hk
      rw [minor_arc_bilinear_dyadic_cutoffs J P hJ M H d k N
        (hM k hk) (fun j hj => hN j hj k hk)]
      exact norm_sum_le _ _
    _ = _ := sum_comm

end TwoPointCorrelations

end OAI
end U38_19

section U38_20
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

theorem minor_arc_bilinear_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (P : Finset ℕ) (N X M H d : ℕ), 0 < d →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ R ≤ (p : ℝ) ∧ p ≤ N) → (N : ℝ) ≤ 2 * R →
      ∀ (a c : ℕ → ℂ), (∀ m ∈ range M, ‖a m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      ∀ W : ℝ, 1 ≤ W → W ≤ R → R ≤ (H : ℝ) / W →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q → W ≤ (q : ℝ) → (q : ℝ) ≤ (H : ℝ) / W →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ k ∈ range X, ‖minorArcBilinearWindow P M H d a c α k‖) ^ 4 ≤
        C * (M : ℝ) ^ 3 * (X * (3 * H + 1) ^ 3 : ℕ) * H * R ^ 3 *
          (1 + Real.log (2 * (H : ℝ))) / (W * Real.log R ^ 4) := by
  obtain ⟨C, hC, hk⟩ := minor_arc_sieve_saving
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hk, eventually_ge_atTop (1 : ℝ)] with R hk hR
  intro P N X M H d hd hP hN a c ha hc W hW hWR hRH r q hq hWq hqH α hcop happ
  have hW0 : 0 < W := by linarith
  have hR0 : 0 < R := by linarith
  have hHR : R ≤ (H : ℝ) := by
    exact (le_mul_of_one_le_right hR0.le hW).trans ((le_div_iff₀ hW0).mp hRH)
  have hH0 : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
  have hdouble : ∀ p ∈ P, 0 < p ∧ ∀ s ∈ P, s ≤ 2 * p := by
    intro p hp
    have hpR := (hP p hp).2.2.1
    constructor
    · have hp1 : (1 : ℝ) ≤ p := hR.trans hpR
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hp1)
    · intro s hs
      have hsN : (s : ℝ) ≤ N := by exact_mod_cast (hP s hs).2.2.2
      have hsp : (s : ℝ) ≤ 2 * (p : ℝ) := by linarith
      exact_mod_cast hsp
  have hV : ∀ p ∈ P, (H : ℝ) / (d * p : ℕ) + 1 ≤ 2 * (H : ℝ) / R := by
    intro p hp
    have hpR := (hP p hp).2.2.1
    have hd1 : 1 ≤ d := hd
    have hdp : R ≤ ((d * p : ℕ) : ℝ) := by
      have hpdp : p ≤ d * p := by nlinarith
      exact hpR.trans (by exact_mod_cast hpdp)
    have hdiv : (H : ℝ) / (d * p : ℕ) ≤ (H : ℝ) / R :=
      div_le_div_of_nonneg_left hH0 hR0 hdp
    have hone : 1 ≤ (H : ℝ) / R := (le_div_iff₀ hR0).mpr (by simpa using hHR)
    calc
      _ ≤ (H : ℝ) / R + (H : ℝ) / R := add_le_add hdiv hone
      _ = _ := by ring
  have hbilinear := minor_arc_bilinear_fourth P X M H d hd hdouble a c ha hc α
    (2 * (H : ℝ) / R) hV
  have hHdiv : (H : ℝ) / W ≤ (2 * (H : ℝ)) / W := by gcongr; linarith
  have hkernel := hk P N (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.2⟩)
    hN (2 * (H : ℝ)) W (2 * (H : ℝ) / R) hW hWR r q hq hWq
    (hqH.trans hHdiv) (hRH.trans hHdiv) (by positivity) (le_refl _) α hcop happ
  have hfactor : 0 ≤ (M : ℝ) ^ 3 * (X * (3 * H + 1) ^ 3 : ℕ) := by positivity
  apply hbilinear.trans
  convert mul_le_mul_of_nonneg_left hkernel hfactor using 1
  ring

end TwoPointCorrelations

end OAI
end U38_20
