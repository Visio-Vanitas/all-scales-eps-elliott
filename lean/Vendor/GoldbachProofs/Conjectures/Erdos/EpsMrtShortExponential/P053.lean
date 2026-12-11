import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Erdos.EpsMrtShortExponential.P035
import Conjectures.Erdos.EpsMrtShortExponential.P036
import Conjectures.Erdos.EpsMrtShortExponential.P037
import Conjectures.Erdos.EpsMrtShortExponential.P046
import Conjectures.Erdos.EpsMrtShortExponential.P050
import Conjectures.Erdos.EpsMrtShortExponential.P051
import Conjectures.Erdos.EpsMrtShortExponential.P052

section U53_0
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

theorem mrt_log_kernel_bound (V : ℕ → Finset ℕ) (J : ℕ)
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
    {T δ : ℝ} (hT : 0 < T) (hTN : T ≤ N) (hδ : 0 ≤ δ)
    (hnone : ∀ v : ℝ, T ≤ v → v ≤ N →
      (∫ t in Ioc (-v) v ∩ mrtNoSmallBand (mrtLogFamilyBins P Q η)
        (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) J,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) ≤
          δ*(v/N+1)) :
    (∫ t : ℝ, mrtShortKernel T t *
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) ≤
      6*(δ + 33792*Real.exp 1*(mrtBaseResolution P Q η)⁻¹ + 2*P⁻¹ +
        1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+T*Q/N)) +
        64*Real.exp 1*(T/N)^2 := by
  let A := δ + 33792*Real.exp 1*(mrtBaseResolution P Q η)⁻¹ + 2*P⁻¹
  let B := 1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hε : 0 ≤ A+B*(1+T*Q/N) := by positivity
  have hs (v : ℝ) (hv : T ≤ v) (hvN : v ≤ N) :
      (∫ t in -v..v,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) ≤
        (A+B*(1+T*Q/N))*(v/T+1) := by
    have hv0 : 0 < v := hT.trans_le hv
    have he := mrt_log_energy_partition_bound V J hprime hdis hP0 hQ0 hP hQ hPQ
      hη hη' hbudget hH hrange hN hsize F hF hFb hv0
    calc
      _ ≤ δ*(v/N+1) +
          (33792*Real.exp 1*(v/N+1)*(mrtBaseResolution P Q η)⁻¹ +
          1024*Real.exp 2*(v*Q/N+1)*(mrtBaseResolution P Q η)⁻¹ +
          2*(v/N+1)*P⁻¹) := he.trans (add_le_add (hnone v hv hvN) le_rfl)
      _ = A*(v/N+1)+B*(v*Q/N+1) := by dsimp [A, B]; ring
      _ ≤ _ := mrt_linear_prefix_two_slopes (by exact_mod_cast hN) hT hTN hQ0.le
        hv0.le hA hB
  exact mrt_dyadic_kernel_linear_height _ hN
    (fun n hn => mrtTypicalCoefficient_oneBounded _ _ _ hFb n
      (hN.trans (Finset.mem_Ioc.mp hn).1)) hT hTN hε hs

end TwoPointCorrelations

end OAI
end U53_0

section U53_1
namespace OAI

namespace TwoPointCorrelations

theorem mrt_short_prime_sample_cost_le {Y V T : ℝ} (hY : 1 ≤ Y)
    (hV : 0 < V) {r : ℕ} (hTr : T ≤ Y^r) :
    mrtShortPrimeSampleCost Y V T r ≤
      24*Real.exp 1*(2+((r:ℝ)*Real.log (4*Y))^2)*(8*(r:ℝ))^r/V^(2*r) := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hc : Y ≤ (⌈Y⌉₊:ℝ) := Nat.le_ceil Y
  have hc' := Nat.ceil_lt_add_one hY0.le
  have hn1 : (1:ℝ) ≤ ((2*⌈Y⌉₊:ℕ):ℝ) := by push_cast; linarith
  have hn0 : (0:ℝ) < ((2*⌈Y⌉₊:ℕ):ℝ) := by linarith
  have hnle : ((2*⌈Y⌉₊:ℕ):ℝ) ≤ 4*Y := by push_cast; linarith
  have hnpr : (((2*⌈Y⌉₊)^r:ℕ):ℝ) ≤ (4*Y)^r := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hn0.le hnle r
  have ht' : T ≤ (4*Y)^r := hTr.trans
    (pow_le_pow_left₀ hY0.le (by linarith) r)
  have hpow1 : (1:ℝ) ≤ (4*Y)^r := one_le_pow₀ (by linarith)
  have htime : T+1+(((2*⌈Y⌉₊)^r:ℕ):ℝ) ≤ 3*(4*Y)^r := by linarith
  have hlog : Real.log (((2*⌈Y⌉₊)^r:ℕ):ℝ) ≤ (r:ℝ)*Real.log (4*Y) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn0 hnle) (Nat.cast_nonneg _)
  have hlog0 : 0 ≤ Real.log (((2*⌈Y⌉₊)^r:ℕ):ℝ) := by
    apply Real.log_nonneg
    simpa only [Nat.cast_pow] using one_le_pow₀ hn1 (n := r)
  have hlog2 : 2+(Real.log (((2*⌈Y⌉₊)^r:ℕ):ℝ))^2 ≤
      2+((r:ℝ)*Real.log (4*Y))^2 := by
    have hh := pow_le_pow_left₀ hlog0 hlog 2
    linarith
  have hfac : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have hb : (4*Y)^r*(r:ℝ)^r*(2/Y)^r = (8*(r:ℝ))^r := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
    ring
  unfold mrtShortPrimeSampleCost
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 := mul_le_mul_of_nonneg_left htime (show 0 ≤ 8*Real.exp 1 by positivity)
  have h2 := mul_le_mul h1 hlog2 (by positivity) (by positivity)
  have h3 := mul_le_mul h2 hfac (by positivity) (by positivity)
  calc
    _ ≤ (8*Real.exp 1*(3*(4*Y)^r)*(2+((r:ℝ)*Real.log (4*Y))^2)*
        (r:ℝ)^r)*(2/Y)^r := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 24*Real.exp 1*(2+((r:ℝ)*Real.log (4*Y))^2)*
        ((4*Y)^r*(r:ℝ)^r*(2/Y)^r) := by ring
    _ = _ := by rw [hb]

theorem mrt_short_prime_sample_cost_chosen {Y V T : ℝ} (hY : 1 < Y)
    (hV : 0 < V) (hT : 1 ≤ T) :
    mrtShortPrimeSampleCost Y V T (mrtAmplificationOrder Y T) ≤
      24*Real.exp 1*
        (2+((mrtAmplificationOrder Y T:ℝ)*Real.log (4*Y))^2)*
        (8*(mrtAmplificationOrder Y T:ℝ))^(mrtAmplificationOrder Y T)/
        V^(2*mrtAmplificationOrder Y T) :=
  mrt_short_prime_sample_cost_le hY.le hV (mrt_amplification_order_bounds hY hT).1

theorem mrt_short_prime_sample_cost_exp {Y V T : ℝ} (hY : 1 < Y)
    (hV : 0 < V) (hT : 1 < T) :
    mrtShortPrimeSampleCost Y V T (mrtAmplificationOrder Y T) ≤
      24*Real.exp 1*
        (2+((mrtAmplificationOrder Y T:ℝ)*Real.log (4*Y))^2)*
        Real.exp ((mrtAmplificationOrder Y T:ℝ)*
          (Real.log (8*(mrtAmplificationOrder Y T:ℝ))-2*Real.log V)) := by
  let r := mrtAmplificationOrder Y T
  have hr : 0 < r := by
    dsimp [r, mrtAmplificationOrder]
    exact Nat.ceil_pos.mpr (div_pos (Real.log_pos hT) (Real.log_pos hY))
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have he : (8*(r:ℝ))^r/V^(2*r) =
      Real.exp ((r:ℝ)*(Real.log (8*(r:ℝ))-2*Real.log V)) := by
    rw [mrt_nat_pow_eq_exp (by positivity), mrt_nat_pow_eq_exp hV, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  have hh := mrt_short_prime_sample_cost_chosen hY hV hT.le
  change mrtShortPrimeSampleCost Y V T r ≤ _ at hh ⊢
  calc
    _ ≤ (24*Real.exp 1*(2+((r:ℝ)*Real.log (4*Y))^2))*
        ((8*(r:ℝ))^r/V^(2*r)) := by simpa only [mul_div_assoc] using hh
    _ = _ := by rw [he]

end TwoPointCorrelations

end OAI
end U53_1

section U53_2
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma halasz_sparse_cofactor_bounded (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) {T : ℝ} (hT : 0 ≤ T)
    (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    (hcost : (S.card:ℝ)*halaszSparseKernelError ((N:ℝ)/a) T ≤ (N:ℝ)/a) :
    (∑ t ∈ S, ‖mrtCofactorPolynomial P F N a t‖^2) ≤ 297602 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hN : (0:ℝ) < N := by
    have hh := (le_div_iff₀ ha0).mp hx
    linarith
  apply (halasz_sparse_cofactor_energy P F hF N ha hx hT S hS hsep).trans
  calc
    _ ≤ (148800*((N:ℝ)/a)+(N:ℝ)/a)*(2*a/N) :=
      mul_le_mul_of_nonneg_right (add_le_add_right hcost _) (by positivity)
    _ = 297602 := by field_simp; ring

theorem halasz_small_prime_samples (P : Finset ℕ) (F B : ℕ → ℂ)
    (hB : OneBounded B) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) {T θ : ℝ} (hT : 0 ≤ T)
    (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    (hcost : (S.card:ℝ)*halaszSparseKernelError ((N:ℝ)/a) T ≤ (N:ℝ)/a)
    (hsmall : ∀ t ∈ S, ‖mrtExponentialPolynomial P
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖ ≤ θ) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial P
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t *
      mrtCofactorPolynomial P B N a t‖^2) ≤ 297602*θ^2 := by
  calc
    _ ≤ ∑ t ∈ S, θ^2*‖mrtCofactorPolynomial P B N a t‖^2 := by
      apply sum_le_sum
      intro t ht
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hsmall t ht) 2) (sq_nonneg _)
    _ = θ^2*∑ t ∈ S, ‖mrtCofactorPolynomial P B N a t‖^2 :=
      (mul_sum _ _ _).symm
    _ ≤ θ^2*297602 := mul_le_mul_of_nonneg_left
      (halasz_sparse_cofactor_bounded P B hB N ha hx hT S hS hsep hcost) (sq_nonneg _)
    _ = _ := by ring

theorem halasz_small_prime_integral (P : Finset ℕ) (F B : ℕ → ℂ)
    (hB : OneBounded B) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) {T θ : ℝ} (hT : 0 ≤ T)
    {E : Set ℝ} (hE : MeasurableSet E) (hET : E ⊆ Set.Ioc (-T) T)
    (hcost : ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ E) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
      (S.card:ℝ)*halaszSparseKernelError ((N:ℝ)/a) T ≤ (N:ℝ)/a)
    (hsmall : ∀ t ∈ E, ‖mrtExponentialPolynomial P
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖ ≤ θ) :
    (∫ t in E, ‖mrtExponentialPolynomial P
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t *
      mrtCofactorPolynomial P B N a t‖^2) ≤ 1190408*θ^2 := by
  have hh := mrt_set_integral_of_samples
    (fun t => ‖mrtExponentialPolynomial P (fun p => F p/(p:ℂ))
      (fun p => -Real.log (p:ℝ)) t * mrtCofactorPolynomial P B N a t‖^2)
    (((mrtExponentialPolynomial_continuous _ _ _).mul
      (mrtCofactorPolynomial_continuous P B N a)).norm.pow 2)
    (fun _ => sq_nonneg _) hE hT hET (B := 297602*θ^2) (by
      intro S hS hsep
      apply halasz_small_prime_samples P F B hB N ha hx hT S
        (fun t ht => abs_le.mpr ⟨by linarith [(hET (hS t ht)).1],(hET (hS t ht)).2⟩)
        hsep (hcost S hS hsep) (fun t ht => hsmall t (hS t ht)))
  linarith

end TwoPointCorrelations

end OAI
end U53_2

section U53_3
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

theorem mrt_log_short_energy (V : ℕ → Finset ℕ) (J : ℕ)
    (hprime : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) V)
    {P Q η : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hres : 2 ≤ mrtBaseResolution P Q η)
    (hrange : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j)
    {N H : ℕ} (hH : 0 < H) (hHN : H ≤ N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hnone : ∀ k ∈ ({N, 2*N} : Finset ℕ), ∀ v : ℝ, (N:ℝ)/H ≤ v → v ≤ k →
      (∫ t in Ioc (-v) v ∩ mrtNoSmallBand (mrtLogFamilyBins P Q η)
        (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) J,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) k t‖^2) ≤
          δ*(v/k+1)) :
    (∫ x in (N:ℝ)..(2*N),
      ‖shortExponentialSum (mrtTypicalCoefficient (Finset.Icc 1 J) V F) H 0 x‖^2) /
        ((N:ℝ)*(H:ℝ)^2) ≤
      (139968/(2*Real.pi)) *
        (12*(δ + 33792*Real.exp 1*(mrtBaseResolution P Q η)⁻¹ + 2*P⁻¹ +
          1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+Q/H)) +
          128*Real.exp 1/(H:ℝ)^2) := by
  have hN : 0 < N := hH.trans_le hHN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hTN : (N:ℝ)/H ≤ N := (div_le_iff₀ hHr).mpr (by nlinarith)
  let ε := δ + 33792*Real.exp 1*(mrtBaseResolution P Q η)⁻¹ + 2*P⁻¹ +
    1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+Q/H)
  have hk (k : ℕ) (hkm : k ∈ ({N, 2*N} : Finset ℕ)) :
      (∫ t : ℝ, mrtShortKernel ((N:ℝ)/H) t *
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) k t‖^2) ≤
        6*ε+64*Real.exp 1/(H:ℝ)^2 := by
    have hNk : N ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
      omega
    have hNkr : (N:ℝ) ≤ k := by exact_mod_cast hNk
    have hkp : 0 < k := hN.trans_le hNk
    have hb := mrt_log_kernel_bound V J hprime hdis hP0 hQ0 hP hQ hPQ hη hη'
      hbudget hres hrange hkp (hsize.trans hNkr) F hF hFb (div_pos hNr hHr)
      (hTN.trans hNkr) hδ (hnone k hkm)
    have hq : ((N:ℝ)/H)*Q/k ≤ Q/H := by
      calc
        _ ≤ ((N:ℝ)/H)*Q/N :=
          div_le_div_of_nonneg_left (by positivity) hNr hNkr
        _ = _ := by field_simp
    have hratio : (((N:ℝ)/H)/k)^2 ≤ 1/(H:ℝ)^2 := by
      have hd : ((N:ℝ)/H)/k ≤ ((N:ℝ)/H)/N :=
        div_le_div_of_nonneg_left (by positivity) hNr hNkr
      have he : (((N:ℝ)/H)/N)^2 = 1/(H:ℝ)^2 := by field_simp
      exact (pow_le_pow_left₀ (by positivity) hd 2).trans_eq he
    have hc : 0 ≤ 1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹ := by positivity
    have he := mul_le_mul_of_nonneg_left hq hc
    have ht := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 64*Real.exp 1 by positivity)
    have hterm :
        1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+(N:ℝ)/H*Q/k) ≤
        1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+Q/H) := by
      nlinarith only [he]
    apply hb.trans
    calc
      _ ≤ 6*(δ + 33792*Real.exp 1*(mrtBaseResolution P Q η)⁻¹ + 2*P⁻¹ +
          1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+Q/H)) +
          64*Real.exp 1*(1/(H:ℝ)^2) := add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) (by norm_num)) ht
      _ = _ := by dsimp [ε]; ring
  have hs := add_le_add (hk N (by simp)) (hk (2*N) (by simp))
  have hb := mrt_literal_short_energy_dyadic
    (mrtTypicalCoefficient (Finset.Icc 1 J) V F) hH hHN
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ 12*ε+128*Real.exp 1/(H:ℝ)^2
  calc
    _ ≤ 6*ε+64*Real.exp 1/(H:ℝ)^2 + (6*ε+64*Real.exp 1/(H:ℝ)^2) := hs
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U53_3

section U53_4
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma mrt_extra_sample_cost_pointwise {L Y T : ℝ}
    (hL : 4 ≤ L) (hLL : 1 ≤ Real.log L)
    (hsmall : (|Real.log (432*Real.exp 1)|+436)*Real.log L ≤ L^(7/(400:ℝ)))
    (hY : 1 < Y) (hYL : L^(79/(80:ℝ)) ≤ Real.log Y)
    (hYU : Real.log Y ≤ L) (hT : 1 < T) (hTU : T ≤ Real.exp L) :
    mrtShortPrimeSampleCost Y (L^(-100:ℝ)) T (mrtAmplificationOrder Y T) ≤
      Real.exp (L^(3/(100:ℝ))) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hV : 0 < L^(-100:ℝ) := Real.rpow_pos_of_pos hL0 _
  let r := mrtAmplificationOrder Y T
  have hrpos : 0 < r := by
    dsimp [r,mrtAmplificationOrder]
    exact Nat.ceil_pos.mpr (div_pos (Real.log_pos hT) (Real.log_pos hY))
  have hr0 : (0:ℝ) < r := by exact_mod_cast hrpos
  have hlogT : Real.log T ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (by linarith : 0 < T) hTU
  have hpow1 : 1 ≤ L^(1/(80:ℝ)) := Real.one_le_rpow hL1 (by norm_num)
  have hpowL : L^(1/(80:ℝ)) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL1 (show (1/(80:ℝ)) ≤ 1 by norm_num)
  have hratio : L/L^(79/(80:ℝ)) = L^(1/(80:ℝ)) := by
    apply (div_eq_iff (Real.rpow_pos_of_pos hL0 _).ne').mpr
    rw [← Real.rpow_add hL0]
    norm_num
  have hr : (r:ℝ) ≤ 2*L^(1/(80:ℝ)) := by
    have hceil := (mrt_amplification_order_bounds hY hT.le).2.2.le
    change (r:ℝ) ≤ _ at hceil
    calc
      _ ≤ Real.log T/Real.log Y+1 := hceil
      _ ≤ L/L^(79/(80:ℝ))+1 := by
        have hd := (div_le_div_of_nonneg_right hlogT (Real.log_pos hY).le).trans
          (div_le_div_of_nonneg_left hL0.le (Real.rpow_pos_of_pos hL0 _) hYL)
        linarith
      _ ≤ _ := by rw [hratio]; linarith
  have hrL : (r:ℝ) ≤ 2*L := hr.trans (mul_le_mul_of_nonneg_left hpowL (by norm_num))
  have hlog4 : Real.log (4*Y) ≤ 2*L := by
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by linarith : Y ≠ 0)]
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have hrl : 0 ≤ (r:ℝ)*Real.log (4*Y) :=
    mul_nonneg hr0.le (Real.log_nonneg (by linarith))
  have hrlb : (r:ℝ)*Real.log (4*Y) ≤ 4*L^2 := by
    calc
      _ ≤ (2*L)*(2*L) := mul_le_mul hrL hlog4 (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  have hL4 : 1 ≤ L^4 := one_le_pow₀ hL1
  have hpref : 24*Real.exp 1*(2+((r:ℝ)*Real.log (4*Y))^2) ≤
      432*Real.exp 1*L^4 := by
    have hs := pow_le_pow_left₀ hrl hrlb 2
    have he : (4*L^2)^2 = 16*L^4 := by ring
    rw [he] at hs
    have ht : 2+((r:ℝ)*Real.log (4*Y))^2 ≤ 18*L^4 := by nlinarith
    calc
      _ ≤ 24*Real.exp 1*(18*L^4) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hlr : Real.log (8*(r:ℝ)) ≤ 16*Real.log L := by
    have hh := Real.log_le_log (by positivity : 0 < 8*(r:ℝ))
      (mul_le_mul_of_nonneg_left hrL (by norm_num : (0:ℝ) ≤ 8))
    have he : (8:ℝ)*(2*L)=16*L := by ring
    rw [he,Real.log_mul (by norm_num : (16:ℝ) ≠ 0) hL0.ne'] at hh
    have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
    linarith
  have hlogV : Real.log (L^(-100:ℝ)) = -100*Real.log L := by
    rw [Real.log_rpow hL0]
  have hexp : (r:ℝ)*(Real.log (8*(r:ℝ))-2*Real.log (L^(-100:ℝ))) ≤
      432*L^(1/(80:ℝ))*Real.log L := by
    rw [hlogV]
    calc
      _ ≤ (r:ℝ)*(216*Real.log L) := mul_le_mul_of_nonneg_left (by linarith) hr0.le
      _ ≤ (2*L^(1/(80:ℝ)))*(216*Real.log L) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by ring
  have hscalar : Real.log (432*Real.exp 1)+4*Real.log L+
      432*L^(1/(80:ℝ))*Real.log L ≤ L^(3/(100:ℝ)) := by
    have hbig : 1 ≤ L^(1/(80:ℝ))*Real.log L := one_le_mul_of_one_le_of_one_le hpow1 hLL
    have hc : Real.log (432*Real.exp 1) ≤
        |Real.log (432*Real.exp 1)| * (L^(1/(80:ℝ))*Real.log L) := by
      exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hbig)
    have hlog : Real.log L ≤ L^(1/(80:ℝ))*Real.log L :=
      le_mul_of_one_le_left (by positivity) hpow1
    calc
      _ ≤ L^(1/(80:ℝ))*((|Real.log (432*Real.exp 1)|+436)*Real.log L) := by nlinarith
      _ ≤ L^(1/(80:ℝ))*L^(7/(400:ℝ)) :=
        mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hL0.le _)
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num
  have he := mrt_short_prime_sample_cost_exp hY hV hT
  have hfour : Real.exp (4*Real.log L) = L^4 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hL0] using
      Real.exp_nat_mul (Real.log L) 4
  change mrtShortPrimeSampleCost Y (L^(-100:ℝ)) T r ≤ _ at he ⊢
  calc
    _ ≤ (432*Real.exp 1*L^4)*Real.exp (432*L^(1/(80:ℝ))*Real.log L) :=
      he.trans (mul_le_mul hpref (Real.exp_le_exp.mpr hexp) (by positivity) (by positivity))
    _ = Real.exp (Real.log (432*Real.exp 1)+4*Real.log L+
        432*L^(1/(80:ℝ))*Real.log L) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity : 0 < 432*Real.exp 1),
        hfour]
    _ ≤ _ := Real.exp_le_exp.mpr hscalar

theorem mrt_extra_prime_sample_cost :
    ∀ᶠ L : ℝ in atTop, ∀ Y T : ℝ, 1 < Y →
      L^(79/(80:ℝ)) ≤ Real.log Y → Real.log Y ≤ L →
      1 < T → T ≤ Real.exp L →
      mrtShortPrimeSampleCost Y (L^(-100:ℝ)) T (mrtAmplificationOrder Y T) ≤
        Real.exp (L^(3/(100:ℝ))) := by
  let C := |Real.log (432*Real.exp 1)|+436
  have hC : 0 < C := by dsimp [C]; positivity
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ) < 7/400 by norm_num)).bound
    (show 0 < 1/C by positivity)
  filter_upwards [hb,eventually_ge_atTop (4:ℝ),
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)))] with L hb hL hLL
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg hlog0,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
  have hs : C*Real.log L ≤ L^(7/(400:ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hb hC.le
    have he : C*((1/C)*L^(7/(400:ℝ)))=L^(7/(400:ℝ)) := by field_simp
    simpa only [he] using hh
  intro Y T hY hYL hYU hT hTU
  exact mrt_extra_sample_cost_pointwise hL hLL hs hY hYL hYU hT hTU

theorem mrt_extra_prime_large_samples :
    ∀ᶠ L : ℝ in atTop, ∀ Y T : ℝ, 1 < Y →
      L^(79/(80:ℝ)) ≤ Real.log Y → Real.log Y ≤ L →
      1 < T → T ≤ Real.exp L →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) →
      ∀ F : ℕ → ℂ, OneBounded F → ∀ S : Finset ℝ,
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
      (∀ t ∈ S, L^(-100:ℝ) ≤ ‖mrtExponentialPolynomial P
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖) →
      (S.card:ℝ) ≤ Real.exp (L^(3/(100:ℝ))) := by
  filter_upwards [mrt_extra_prime_sample_cost,eventually_gt_atTop (0:ℝ)] with L hL hL0
  intro Y T hY hYL hYU hT hTU P hP hbin F hF S hS hsep hlarge
  exact (mrt_short_prime_large_samples P hP hY hbin F hF
    (mrtAmplificationOrder Y T) (by linarith) (Real.rpow_pos_of_pos hL0 _)
    S hS hsep hlarge).trans (hL Y T hY hYL hYU hT hTU)

end TwoPointCorrelations

end OAI
end U53_4

section U53_5
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

noncomputable def halaszSparseErrorConstant : ℝ :=
  (440/Real.pi)*Real.sqrt 2 + (512/(2*Real.pi)^2)*halaszIntegerSquareMass

lemma halasz_sparse_error_constant_pos : 0 < halaszSparseErrorConstant := by
  unfold halaszSparseErrorConstant
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (by positivity) halasz_integer_square_mass_nonneg)

lemma halasz_extra_cofactor_length {L N a : ℝ} (hL : 0 ≤ L)
    (hlog : 1000 ≤ Real.log L) (ha : 0 < a)
    (haU : a ≤ Real.exp (L/Real.log L)) (hN : Real.exp L ≤ N) :
    Real.exp ((999/1000:ℝ)*L) ≤ N/a := by
  have hlog0 : 0 < Real.log L := by linarith
  have hq : L/Real.log L ≤ L/1000 :=
    div_le_div_of_nonneg_left hL (by norm_num) hlog
  apply (le_div_iff₀ ha).mpr
  calc
    _ ≤ Real.exp ((999/1000:ℝ)*L)*Real.exp (L/1000) :=
      mul_le_mul_of_nonneg_left (haU.trans (Real.exp_le_exp.mpr hq)) (Real.exp_pos _).le
    _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ N := hN

lemma halasz_no_small_card_budget {L R K : ℝ}
    (hcard : R ≤ K*Real.exp ((99/200:ℝ)*L))
    (hK : K ≤ Real.exp ((3/1000:ℝ)*L)) :
    R ≤ Real.exp ((249/500:ℝ)*L) := by
  calc
    _ ≤ K*Real.exp ((99/200:ℝ)*L) := hcard
    _ ≤ Real.exp ((3/1000:ℝ)*L)*Real.exp ((99/200:ℝ)*L) :=
      mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma halasz_sparse_error_exponential {L M T : ℝ} (hL : 0 ≤ L)
    (hM : 1 ≤ M) (_hT : 0 ≤ T) (hTU : T ≤ Real.exp L) :
    halaszSparseKernelError M T ≤ halaszSparseErrorConstant * Real.exp (L/2) := by
  have hM0 : 0 < M := by linarith
  have he1 : 1 ≤ Real.exp (L/2) := Real.one_le_exp (by positivity)
  have hroot : Real.sqrt (2*T) ≤ Real.sqrt 2 * Real.exp (L/2) := by
    calc
      _ ≤ Real.sqrt (2*Real.exp L) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num),← Real.exp_half]
  have htail : (512/(M*(2*Real.pi)^2))*halaszIntegerSquareMass ≤
      ((512/(2*Real.pi)^2)*halaszIntegerSquareMass)*Real.exp (L/2) := by
    calc
      _ ≤ (512/(2*Real.pi)^2)*halaszIntegerSquareMass := by
        apply mul_le_mul_of_nonneg_right _ halasz_integer_square_mass_nonneg
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith [sq_nonneg (2*Real.pi)]
      _ ≤ _ := le_mul_of_one_le_right
        (mul_nonneg (by positivity) halasz_integer_square_mass_nonneg) he1
  unfold halaszSparseKernelError halaszSparseErrorConstant
  nlinarith [mul_le_mul_of_nonneg_left hroot (show 0 ≤ 440/Real.pi by positivity)]

theorem halasz_sparse_sample_cost :
    ∀ᶠ L : ℝ in atTop, ∀ M T R : ℝ,
      Real.exp ((999/1000:ℝ)*L) ≤ M → 0 ≤ T → T ≤ Real.exp L →
      0 ≤ R → R ≤ Real.exp ((249/500:ℝ)*L) →
      R*halaszSparseKernelError M T ≤ M := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (1000*Real.log halaszSparseErrorConstant)] with L hL hc
  intro M T R hM hT hTU hR hRU
  have hM1 : 1 ≤ M := (Real.one_le_exp (by positivity)).trans hM
  have he := halasz_sparse_error_exponential hL hM1 hT hTU
  have hsmall : Real.log halaszSparseErrorConstant ≤ L/1000 := by linarith
  calc
    _ ≤ Real.exp ((249/500:ℝ)*L)*
        (halaszSparseErrorConstant*Real.exp (L/2)) :=
      mul_le_mul hRU he (by
        unfold halaszSparseKernelError
        exact add_nonneg (by positivity)
          (mul_nonneg (by positivity) halasz_integer_square_mass_nonneg)) (by positivity)
    _ = Real.exp (Real.log halaszSparseErrorConstant+(499/500:ℝ)*L) := by
      rw [Real.exp_add,Real.exp_log halasz_sparse_error_constant_pos]
      rw [show (499/500:ℝ)*L=(249/500:ℝ)*L+L/2 by ring,Real.exp_add]
      ring
    _ ≤ Real.exp ((999/1000:ℝ)*L) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ M := hM

theorem halasz_sparse_cofactor_at_scale :
    ∀ᶠ L : ℝ in atTop, ∀ (P : Finset ℕ) (F : ℕ → ℂ), OneBounded F →
    ∀ (N : ℕ) (a T : ℝ), 1 ≤ a → 2 ≤ (N:ℝ)/a →
      Real.exp ((999/1000:ℝ)*L) ≤ (N:ℝ)/a → 0 ≤ T → T ≤ Real.exp L →
    ∀ S : Finset ℝ, (S.card:ℝ) ≤ Real.exp ((249/500:ℝ)*L) →
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
      (∑ t ∈ S, ‖mrtCofactorPolynomial P F N a t‖^2) ≤ 297602 := by
  filter_upwards [halasz_sparse_sample_cost] with L hcost
  intro P F hF N a T ha hx hM hT hTU S hS hfreq hsep
  exact halasz_sparse_cofactor_bounded P F hF N ha hx hT S hfreq hsep
    (hcost ((N:ℝ)/a) T S.card hM hT hTU (Nat.cast_nonneg _) hS)

end TwoPointCorrelations

end OAI
end U53_5

section U53_6
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

theorem mrt_dyadic_kernel_quarter_height (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Finset.Ioc N (2*N), ‖b n‖ ≤ 1)
    {T ε : ℝ} (hT : 0 < T) (hTN : T ≤ (N:ℝ)/4) (hε : 0 ≤ ε)
    (hsmall : ∀ v, T ≤ v → v ≤ (N:ℝ)/4 →
      (∫ t in -v..v, ‖mrtDyadicPolynomial b N t‖^2) ≤ ε*(v/T+1)) :
    (∫ t : ℝ, mrtShortKernel T t * ‖mrtDyadicPolynomial b N t‖^2) ≤
      6*ε+1024*Real.exp 1*(T/N)^2 := by
  let C : ℝ := (∑ n ∈ Finset.Ioc N (2*N), ‖b n‖*Real.exp (-Real.log (n:ℝ)))^2
  have he (t : ℝ) : mrtLogDirichlet (Finset.Ioc N (2*N)) b t =
      mrtDyadicPolynomial b N t :=
    mrt_log_dirichlet_polynomial _ (fun n hn =>
      lt_trans hN (Finset.mem_Ioc.mp hn).1) b t
  have hFc : Continuous (fun t => ‖mrtDyadicPolynomial b N t‖^2) :=
    (mrtExponentialPolynomial_continuous _ _ _).norm.pow 2
  have hbound (t : ℝ) : ‖mrtDyadicPolynomial b N t‖^2 ≤ C := by
    rw [← he]
    exact pow_le_pow_left₀ (norm_nonneg _) (mrt_log_dirichlet_norm _ _ t) 2
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hquarter : 0 < (N:ℝ)/4 := by positivity
  have hglobal (v : ℝ) (hv : (N:ℝ)/4 ≤ v) :
      (∫ t in -v..v, ‖mrtDyadicPolynomial b N t‖^2) ≤
        (16*Real.exp 1)*(v/((N:ℝ)/4)+1) := by
    have hh := mrt_dyadic_mean_square b hN hb (hquarter.trans_le hv)
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (div_le_div_of_nonneg_left (hquarter.trans_le hv).le hquarter
      (by linarith)) le_rfl
  have hm := mrt_short_kernel_linear_height _ hFc (fun _ => sq_nonneg _)
    hbound hquarter hT hTN hε (by positivity : 0 ≤ 16*Real.exp 1) hsmall hglobal
  apply hm.trans_eq
  field_simp [hNr.ne']
  ring

theorem mrt_log_kernel_quarter_bound (V : ℕ → Finset ℕ) (J : ℕ)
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
    {T δ : ℝ} (hT : 0 < T) (hTN : T ≤ (N:ℝ)/4) (hδ : 0 ≤ δ)
    (hnone : ∀ v : ℝ, T ≤ v → v ≤ (N:ℝ)/4 →
      (∫ t in Ioc (-v) v ∩ mrtNoSmallBand (mrtLogFamilyBins P Q η)
        (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) J,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) ≤
          δ*(v/N+1)) :
    (∫ t : ℝ, mrtShortKernel T t *
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) ≤
      6*(δ + 33792*Real.exp 1*(mrtBaseResolution P Q η)⁻¹ + 2*P⁻¹ +
        1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+T*Q/N)) +
        1024*Real.exp 1*(T/N)^2 := by
  let A := δ + 33792*Real.exp 1*(mrtBaseResolution P Q η)⁻¹ + 2*P⁻¹
  let B := 1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hε : 0 ≤ A+B*(1+T*Q/N) := by positivity
  have hs (v : ℝ) (hv : T ≤ v) (hvN : v ≤ (N:ℝ)/4) :
      (∫ t in -v..v,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) N t‖^2) ≤
        (A+B*(1+T*Q/N))*(v/T+1) := by
    have hv0 : 0 < v := hT.trans_le hv
    have he := mrt_log_energy_partition_bound V J hprime hdis hP0 hQ0 hP hQ hPQ
      hη hη' hbudget hH hrange hN hsize F hF hFb hv0
    calc
      _ ≤ δ*(v/N+1) +
          (33792*Real.exp 1*(v/N+1)*(mrtBaseResolution P Q η)⁻¹ +
          1024*Real.exp 2*(v*Q/N+1)*(mrtBaseResolution P Q η)⁻¹ +
          2*(v/N+1)*P⁻¹) := he.trans (add_le_add (hnone v hv hvN) le_rfl)
      _ = A*(v/N+1)+B*(v*Q/N+1) := by dsimp [A, B]; ring
      _ ≤ _ := mrt_linear_prefix_two_slopes (by exact_mod_cast hN) hT (by linarith : T ≤ (N:ℝ)) hQ0.le
        hv0.le hA hB
  exact mrt_dyadic_kernel_quarter_height _ hN
    (fun n hn => mrtTypicalCoefficient_oneBounded _ _ _ hFb n
      (hN.trans (Finset.mem_Ioc.mp hn).1)) hT hTN hε hs

end TwoPointCorrelations

end OAI
end U53_6

section U53_7
namespace OAI

namespace TwoPointCorrelations

open Filter Finset MeasureTheory
open scoped Classical

theorem HalaszPrimeSparseInput.large_prime_product_energy
    (hprime : HalaszPrimeSparseInput) :
    ∃ C B₀ : ℝ, 0 < C ∧ 2 ≤ B₀ ∧ ∀ᶠ L : ℝ in atTop,
      ∀ H Y : ℝ, B₀ ≤ H → 2 ≤ Y → H^2 ≤ Y →
      L^(79/80:ℝ) ≤ Real.log Y → Real.log Y ≤ L → 1 ≤ Real.log Y →
      ∀ (P : Finset ℕ) (F : ℕ → ℂ),
      (∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) →
      (∀ p ∈ P, Real.log Y ≤ Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ Real.log Y+1/H) →
      OneBounded F →
      ∀ (A : Finset ℕ) (B : ℕ → ℂ) (N : ℕ) (a U : ℝ), 0 ≤ U →
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioc (-Real.exp L) (Real.exp L) →
      (∀ t ∈ E, L^(-100:ℝ) ≤ ‖mrtExponentialPolynomial P
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖ →
        ‖mrtCofactorPolynomial A B N a t‖ ≤ U) →
      (∫ t in E ∩ {t | L^(-100:ℝ) ≤ ‖mrtExponentialPolynomial P
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖},
        ‖mrtExponentialPolynomial P (fun p => F p/(p:ℂ))
          (fun p => -Real.log (p:ℝ)) t * mrtCofactorPolynomial A B N a t‖^2) ≤
        C*U^2/(H*(Real.log Y)^2) := by
  obtain ⟨C,B₀,hC,hB₀,hprime⟩ := hprime.short_prime_energy
  refine ⟨4*C,B₀,by positivity,hB₀,?_⟩
  filter_upwards [hprime,mrt_extra_prime_large_samples,eventually_ge_atTop (1:ℝ)]
    with L hprime hcount hL
  intro H Y hH hY hHY hYL hYU hlogY P F hP hwindow hF A B N a U _hU E hE hET hpoint
  let Q := mrtExponentialPolynomial P (fun p => F p/(p:ℂ))
    (fun p => -Real.log (p:ℝ))
  let R := mrtCofactorPolynomial A B N a
  let D := E ∩ {t | L^(-100:ℝ) ≤ ‖Q t‖}
  have hQc : Continuous Q := mrtExponentialPolynomial_continuous _ _ _
  have hRc : Continuous R := mrtCofactorPolynomial_continuous _ _ _ _
  have hD : MeasurableSet D := hE.inter (isClosed_le continuous_const hQc.norm).measurableSet
  have hDT : D ⊆ Set.Ioc (-Real.exp L) (Real.exp L) :=
    fun _ ht => hET ht.1
  have hsamples (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ D)
      (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) :
      (∑ t ∈ S, ‖Q t*R t‖^2) ≤ U^2*(C/(H*(Real.log Y)^2)) := by
    have hheight : ∀ t ∈ S, |t| ≤ Real.exp L := by
      intro t ht
      exact abs_le.mpr ⟨(hDT (hS t ht)).1.le,(hDT (hS t ht)).2⟩
    have hcard := hcount Y (Real.exp L) (by linarith) hYL hYU
      (Real.one_lt_exp_iff.mpr (by linarith)) le_rfl P
      (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2) F hF S hheight hsep
      (fun t ht => (hS t ht).2)
    have hp := hprime H Y hH hY hHY hYL hlogY P F hP hwindow hF S hheight hsep hcard
    calc
      _ = ∑ t ∈ S, ‖Q t‖^2*‖R t‖^2 := by
        apply sum_congr rfl
        intro t _
        rw [norm_mul,mul_pow]
      _ ≤ ∑ t ∈ S, ‖Q t‖^2*U^2 := by
        apply sum_le_sum
        intro t ht
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact pow_le_pow_left₀ (norm_nonneg _) (hpoint t (hS t ht).1 (hS t ht).2) 2
      _ = U^2*∑ t ∈ S, ‖Q t‖^2 := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro t _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (sq_nonneg U)
  have hi := mrt_set_integral_of_samples (fun t => ‖Q t*R t‖^2)
    ((hQc.mul hRc).norm.pow 2) (fun _ => sq_nonneg _) hD
    (Real.exp_pos L).le hDT hsamples
  change (∫ t in D, ‖Q t*R t‖^2) ≤ _
  apply hi.trans_eq
  ring

end TwoPointCorrelations

end OAI
end U53_7

section U53_8
namespace OAI

namespace TwoPointCorrelations

open Filter Finset
open scoped Classical

noncomputable def mrtExtraPrimeLower (L : ℝ) : ℝ :=
  Real.exp (2*L^(79/80:ℝ))

noncomputable def mrtExtraPrimeUpper (L : ℝ) : ℝ :=
  Real.exp (L/Real.log L)

noncomputable def mrtExtraPrimeResolution (L : ℝ) : ℝ := L^(1/80:ℝ)

theorem mrt_extra_band_geometry :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ mrtExtraPrimeResolution L ∧
      Real.exp (Real.sqrt L) < mrtExtraPrimeLower L ∧
      mrtExtraPrimeLower L ≤ mrtExtraPrimeUpper L ∧
      mrtExtraPrimeUpper L ≤ Real.exp (L/1000) ∧
      ∀ k ∈ mrtLogBins (mrtExtraPrimeResolution L)
        (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L),
      1 < mrtPrimeLogLower (mrtExtraPrimeResolution L) k ∧
      L^(79/80:ℝ) ≤ Real.log (mrtPrimeLogLower (mrtExtraPrimeResolution L) k) ∧
      Real.log (mrtPrimeLogLower (mrtExtraPrimeResolution L) k) ≤ L := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/80 by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num)
  have hres := (tendsto_rpow_atTop (show (0:ℝ)<1/80 by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hb,hres,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1000:ℝ))]
    with L hb hres hL hLL
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg hlogL.le,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
  have hsmall : 2*Real.log L ≤ L^(1/80:ℝ) := by linarith
  have hpow : 1 ≤ L^(79/80:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hmul : L^(79/80:ℝ)*L^(1/80:ℝ)=L := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hPQ : mrtExtraPrimeLower L ≤ mrtExtraPrimeUpper L := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hlogL).mpr
    have hh := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hL0.le (79/80))
    rw [hmul] at hh
    nlinarith
  have hsep : Real.exp (Real.sqrt L) < mrtExtraPrimeLower L := by
    apply Real.exp_lt_exp.mpr
    have hh : Real.sqrt L ≤ L^(79/80:ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    linarith
  have hupper : mrtExtraPrimeUpper L ≤ Real.exp (L/1000) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hL0.le (by norm_num) hLL
  refine ⟨hres,hsep,hPQ,hupper,?_⟩
  intro k hk
  let Y := mrtPrimeLogLower (mrtExtraPrimeResolution L) k
  have hYlow : L^(79/80:ℝ) ≤ Real.log Y := by
    have hh := mrt_log_bin_lower_endpoint (show 1 ≤ mrtExtraPrimeResolution L by
      change 1 ≤ L^(1/80:ℝ)
      linarith)
      (Real.exp_pos _) (mem_Icc.mp hk).1
    have hh' := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hh
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp] at hh'
    simp only [Real.log_exp] at hh'
    change -1+2*L^(79/80:ℝ) ≤ Real.log Y at hh'
    linarith
  have hY : 1 < Y := by
    change 1 < Real.exp ((k:ℝ)/mrtExtraPrimeResolution L)
    apply Real.one_lt_exp_iff.mpr
    have hh : 0 < Real.log Y := by linarith
    simpa only [Y,mrtPrimeLogLower,Real.log_exp] using hh
  have hQ1 : 1 ≤ mrtExtraPrimeUpper L := Real.one_le_exp (by positivity)
  have hYhi := mrt_prime_log_lower_le_upper (show 0 < mrtExtraPrimeResolution L by
    change 0 < L^(1/80:ℝ)
    linarith)
    hQ1 (mem_Icc.mp hk).2
  have hl : Real.log Y ≤ L/Real.log L := by
    simpa only [mrtExtraPrimeUpper,Real.log_exp] using
      Real.log_le_log (show 0 < Y by linarith) hYhi
  exact ⟨hY,hYlow,hl.trans (div_le_self hL0.le (by linarith))⟩

theorem mrt_extra_band_disjoint :
    ∀ᶠ L : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, (p:ℝ) ≤ Real.exp (Real.sqrt L)) →
      Disjoint S (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)) := by
  filter_upwards [mrt_extra_band_geometry] with L hL
  intro S hS
  apply disjoint_left.mpr
  intro p hp hq
  have hh := (mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hq).1
  have hs := hS p hp
  have hsep : Real.exp (Real.sqrt L) < Real.exp (2*L^(79/80:ℝ)) := hL.2.1
  linarith

end TwoPointCorrelations

end OAI
end U53_8

section U53_9
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma mrt_final_sample_cost_pointwise {L Y T α : ℝ}
    (hL : 4 ≤ L) (hLL : 16 ≤ Real.log L)
    (hsmall : |Real.log (432*Real.exp 1)|+6*Real.log L+Real.sqrt L ≤ L/200)
    (hY : 1 < Y) (hYL : 200*Real.log L ≤ Real.log Y)
    (hYU : Real.log Y ≤ Real.sqrt L) (hT : 1 < T) (hTU : T ≤ Real.exp L)
    (hα : 0 ≤ α) (hαu : α ≤ 6/25) :
    mrtShortPrimeSampleCost Y (Real.exp (-α*Real.log Y)) T
      (mrtAmplificationOrder Y T) ≤ Real.exp ((99/200:ℝ)*L) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL0 : 0 ≤ Real.log L := by linarith
  have hlogY : 1 ≤ Real.log Y := by linarith
  have hlogY0 : 0 < Real.log Y := Real.log_pos hY
  have hlogT : Real.log T ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (by linarith : 0 < T) hTU
  have hsqrt : Real.sqrt L ≤ L := Real.sqrt_le_self_iff.mpr (Or.inr hL1)
  have hYU' : Real.log Y ≤ L := hYU.trans hsqrt
  let r := mrtAmplificationOrder Y T
  have hrpos : 0 < r := by
    dsimp [r,mrtAmplificationOrder]
    exact Nat.ceil_pos.mpr (div_pos (Real.log_pos hT) hlogY0)
  have hr0 : (0:ℝ) < r := by exact_mod_cast hrpos
  have hr : (r:ℝ) ≤ Real.log T/Real.log Y+1 :=
    (mrt_amplification_order_bounds hY hT.le).2.2.le
  have hrL : (r:ℝ) ≤ 2*L := by
    have hd : Real.log T/Real.log Y ≤ L :=
      (div_le_div_of_nonneg_right hlogT hlogY0.le).trans
        (div_le_self hL0.le hlogY)
    linarith
  have hlog4 : Real.log (4*Y) ≤ 2*L := by
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by linarith : Y ≠ 0)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hrl : 0 ≤ (r:ℝ)*Real.log (4*Y) :=
    mul_nonneg hr0.le (Real.log_nonneg (by linarith))
  have hrlb : (r:ℝ)*Real.log (4*Y) ≤ 4*L^2 := by
    calc
      _ ≤ (2*L)*(2*L) := mul_le_mul hrL hlog4
        (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  have hpref : 24*Real.exp 1*(2+((r:ℝ)*Real.log (4*Y))^2) ≤
      432*Real.exp 1*L^4 := by
    have hs := pow_le_pow_left₀ hrl hrlb 2
    have hL4 : 1 ≤ L^4 := one_le_pow₀ hL1
    have he : (4*L^2)^2 = 16*L^4 := by ring
    rw [he] at hs
    have ht : 2+((r:ℝ)*Real.log (4*Y))^2 ≤ 18*L^4 := by nlinarith
    calc
      _ ≤ 24*Real.exp 1*(18*L^4) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hlr : Real.log (8*(r:ℝ)) ≤ 2*Real.log L := by
    have hh := Real.log_le_log (by positivity : 0 < 8*(r:ℝ))
      (mul_le_mul_of_nonneg_left hrL (by norm_num : (0:ℝ) ≤ 8))
    rw [show (8:ℝ)*(2*L)=16*L by ring,
      Real.log_mul (by norm_num : (16:ℝ) ≠ 0) hL0.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  have hratio : (L/Real.log Y)*(2*Real.log L) ≤ L/100 := by
    have hh := mul_le_mul_of_nonneg_left hYL (show 0 ≤ L/100 by positivity)
    calc
      _ = (L*(2*Real.log L))/Real.log Y := by ring
      _ ≤ L/100 := (div_le_iff₀ hlogY0).mpr (by nlinarith)
  have hentropy : (r:ℝ)*Real.log (8*(r:ℝ)) ≤ L/100+2*Real.log L := by
    have hrr : (r:ℝ) ≤ L/Real.log Y+1 :=
      hr.trans (add_le_add (div_le_div_of_nonneg_right hlogT hlogY0.le) le_rfl)
    calc
      _ ≤ (L/Real.log Y+1)*(2*Real.log L) :=
        mul_le_mul hrr hlr (Real.log_nonneg (by exact_mod_cast
          (show 1 ≤ 8*r by omega))) (by positivity)
      _ = (L/Real.log Y)*(2*Real.log L)+2*Real.log L := by ring
      _ ≤ _ := by linarith
  have horder : (r:ℝ)*Real.log Y ≤ L+Real.sqrt L := by
    have hh := mul_le_mul_of_nonneg_right hr hlogY0.le
    have he : (Real.log T/Real.log Y+1)*Real.log Y = Real.log T+Real.log Y := by
      rw [add_mul,div_mul_cancel₀ _ hlogY0.ne',one_mul]
    rw [he] at hh
    linarith
  have hthreshold : (r:ℝ)*(2*α*Real.log Y) ≤ (12/25:ℝ)*(L+Real.sqrt L) := by
    calc
      _ = (2*α)*((r:ℝ)*Real.log Y) := by ring
      _ ≤ (2*α)*(L+Real.sqrt L) := mul_le_mul_of_nonneg_left horder (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hexp : (r:ℝ)*(Real.log (8*(r:ℝ))-
      2*Real.log (Real.exp (-α*Real.log Y))) ≤
      L/100+2*Real.log L+(12/25:ℝ)*(L+Real.sqrt L) := by
    rw [Real.log_exp]
    nlinarith
  have hscalar : Real.log (432*Real.exp 1)+4*Real.log L+
      (L/100+2*Real.log L+(12/25:ℝ)*(L+Real.sqrt L)) ≤ (99/200:ℝ)*L := by
    have ha := le_abs_self (Real.log (432*Real.exp 1))
    have hs := Real.sqrt_nonneg L
    linarith
  have hfour : Real.exp (4*Real.log L)=L^4 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hL0] using Real.exp_nat_mul (Real.log L) 4
  have hc := mrt_short_prime_sample_cost_exp hY (Real.exp_pos (-α*Real.log Y)) hT
  change mrtShortPrimeSampleCost Y (Real.exp (-α*Real.log Y)) T r ≤ _ at hc ⊢
  calc
    _ ≤ (432*Real.exp 1*L^4)*Real.exp
        (L/100+2*Real.log L+(12/25:ℝ)*(L+Real.sqrt L)) :=
      hc.trans (mul_le_mul hpref (Real.exp_le_exp.mpr hexp) (by positivity) (by positivity))
    _ = Real.exp (Real.log (432*Real.exp 1)+4*Real.log L+
        (L/100+2*Real.log L+(12/25:ℝ)*(L+Real.sqrt L))) := by
      conv_rhs =>
        rw [Real.exp_add,Real.exp_add,
          Real.exp_log (by positivity : 0 < 432*Real.exp 1),hfour]
    _ ≤ _ := Real.exp_le_exp.mpr hscalar

theorem mrt_final_prime_sample_cost :
    ∀ᶠ L : ℝ in atTop, ∀ Y T α : ℝ, 1 < Y →
      200*Real.log L ≤ Real.log Y → Real.log Y ≤ Real.sqrt L →
      1 < T → T ≤ Real.exp L → 0 ≤ α → α ≤ 6/25 →
      mrtShortPrimeSampleCost Y (Real.exp (-α*Real.log Y)) T
        (mrtAmplificationOrder Y T) ≤ Real.exp ((99/200:ℝ)*L) := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1/3600 by norm_num)
  filter_upwards [hb,eventually_ge_atTop (360000:ℝ),
    eventually_ge_atTop (600*|Real.log (432*Real.exp 1)|),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16:ℝ))]
    with L hb hL hC hLL
  have hL0 : 0 < L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ Real.log L),
    Real.norm_eq_abs,Real.rpow_one,abs_of_pos hL0] at hb
  have hsqrt : Real.sqrt L ≤ L/600 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · have hh := mul_nonneg (show 0 ≤ L-360000 by linarith) hL0.le
      nlinarith
  have hsmall : |Real.log (432*Real.exp 1)|+6*Real.log L+Real.sqrt L ≤ L/200 := by
    linarith
  intro Y T α hY hYL hYU hT hTU hα hαu
  exact mrt_final_sample_cost_pointwise (by linarith) hLL hsmall hY hYL hYU hT hTU hα hαu

theorem mrt_final_prime_large_samples :
    ∀ᶠ L : ℝ in atTop, ∀ Y T α : ℝ, 1 < Y →
      200*Real.log L ≤ Real.log Y → Real.log Y ≤ Real.sqrt L →
      1 < T → T ≤ Real.exp L → 0 ≤ α → α ≤ 6/25 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) →
      ∀ F : ℕ → ℂ, OneBounded F → ∀ S : Finset ℝ,
      (∀ t ∈ S, |t| ≤ T) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
      (∀ t ∈ S, Real.exp (-α*Real.log Y) ≤ ‖mrtExponentialPolynomial P
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖) →
      (S.card:ℝ) ≤ Real.exp ((99/200:ℝ)*L) := by
  filter_upwards [mrt_final_prime_sample_cost] with L hL
  intro Y T α hY hYL hYU hT hTU hα hαu P hP hbin F hF S hS hsep hlarge
  exact (mrt_short_prime_large_samples P hP hY hbin F hF
    (mrtAmplificationOrder Y T) (by linarith) (Real.exp_pos _)
    S hS hsep hlarge).trans (hL Y T α hY hYL hYU hT hTU hα hαu)

end TwoPointCorrelations

end OAI
end U53_9

section U53_10
namespace OAI

namespace TwoPointCorrelations

open Filter

theorem halasz_cofactor_floor_scale (X₀ : ℝ) (n₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℝ, 1 ≤ a →
      a ≤ Real.exp (Real.log N/Real.log (Real.log N)) →
      let m := ⌊(N:ℝ)/a⌋₊
      let n := ⌊(2*N:ℝ)/a⌋₊
      X₀ ≤ (m:ℝ) ∧ n₀ ≤ n ∧ n ≤ 2*N ∧ 2*N ≤ n^3 ∧
      Real.log N/2 ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) ≤ 2*Real.log N ∧
      Real.log (n:ℝ)^8 ≤ N := by
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := (isLittleO_pow_exp_pos_mul_atTop 8 (b := 1) (by norm_num)).bound
    (show (0:ℝ)<1/256 by norm_num)
  filter_upwards [hlog.eventually hb,
    hlog.eventually (eventually_ge_atTop (10+2*|X₀|+2*(n₀:ℝ))),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1000:ℝ)),
    eventually_ge_atTop 2] with N hb hL hLL hN
  intro a ha haU
  let L := Real.log (N:ℝ)
  let m := ⌊(N:ℝ)/a⌋₊
  let n := ⌊(2*N:ℝ)/a⌋₊
  have hL0 : 0 < L := by dsimp [L]; nlinarith [abs_nonneg X₀,Nat.cast_nonneg (α:=ℝ) n₀]
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ha0 : 0 < a := by linarith
  have hlen := halasz_extra_cofactor_length hL0.le hLL ha0 haU
    (show Real.exp L ≤ N by rw [Real.exp_log hN0])
  have hbig : X₀+1 ≤ Real.exp ((999/1000:ℝ)*L) ∧
      (n₀:ℝ) ≤ Real.exp ((999/1000:ℝ)*L) ∧ 2 ≤ Real.exp ((999/1000:ℝ)*L) := by
    have he := Real.add_one_le_exp ((999/1000:ℝ)*L)
    have hx := le_abs_self X₀
    dsimp [L] at he
    constructor
    · nlinarith [abs_nonneg X₀,Nat.cast_nonneg (α:=ℝ) n₀]
    · constructor <;> nlinarith [abs_nonneg X₀,Nat.cast_nonneg (α:=ℝ) n₀]
  have hx : 2 ≤ (N:ℝ)/a := hbig.2.2.trans hlen
  have hmX : X₀ ≤ (m:ℝ) := by
    have hf := Nat.lt_floor_add_one ((N:ℝ)/a)
    change (N:ℝ)/a < (m:ℝ)+1 at hf
    linarith [hbig.1.trans hlen]
  have hnlow : (N:ℝ)/a ≤ (n:ℝ) := by
    have hf := Nat.lt_floor_add_one ((2*N:ℝ)/a)
    change (2*N:ℝ)/a < (n:ℝ)+1 at hf
    have he : (2*N:ℝ)/a=2*((N:ℝ)/a) := by ring
    rw [he] at hf
    linarith [abs_nonneg X₀,Nat.cast_nonneg (α:=ℝ) n₀]
  have hnscale := hlen.trans hnlow
  have hnlarge : n₀ ≤ n := by exact_mod_cast hbig.2.1.trans hnscale
  have hnupper : n ≤ 2*N := by
    apply Nat.floor_le_of_le
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      div_le_self (show (0:ℝ) ≤ 2*N by positivity) ha
  have hn0 : 0 < (n:ℝ) := (Real.exp_pos _).trans_le hnscale
  have hloglow : (999/1000:ℝ)*L ≤ Real.log (n:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hnscale
  have hlogupper : Real.log (n:ℝ) ≤ 2*L := by
    have hh := Real.log_le_log hn0
      (show (n:ℝ) ≤ 2*(N:ℝ) by exact_mod_cast hnupper)
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hN0.ne'] at hh
    have htwo := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    dsimp [L]
    linarith [abs_nonneg X₀,Nat.cast_nonneg (α:=ℝ) n₀]
  have hncube : 2*N ≤ n^3 := by
    have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hpow := pow_le_pow_left₀ (Real.exp_pos ((999/1000:ℝ)*L)).le hnscale 3
    have hNexp : (N:ℝ)^2=Real.exp (2*L) := by
      rw [show 2*L=L+L by ring,Real.exp_add,Real.exp_log hN0]
      ring
    have hexp : Real.exp (2*L) ≤ (Real.exp ((999/1000:ℝ)*L))^3 := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      norm_num
      nlinarith
    have hh : 2*(N:ℝ) ≤ (n:ℝ)^3 := by nlinarith
    exact_mod_cast hh
  have hwidth : Real.log (n:ℝ)^8 ≤ N := by
    have hnlog0 : 0 ≤ Real.log (n:ℝ) := by nlinarith
    have hp := pow_le_pow_left₀ hnlog0 hlogupper 8
    change ‖L^8‖ ≤ (1/256:ℝ)*‖Real.exp (1*L)‖ at hb
    rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ L^8),
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos L),Real.exp_log hN0] at hb
    norm_num [mul_pow] at hp
    nlinarith
  exact ⟨hmX,hnlarge,hnupper,hncube,by nlinarith,hlogupper,hwidth⟩

lemma halasz_cofactor_scale_decay {L l : ℝ} (hL : 0 < L)
    (hlow : L/2 ≤ l) (hupp : l ≤ 2*L) :
    l^(1/16:ℝ)/2 ≤ L^(1/16:ℝ) ∧ l^(-1/40:ℝ) ≤ 2*L^(-1/40:ℝ) := by
  have hl : 0 < l := by linarith
  have hp1 : (2:ℝ)^(1/16:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ)≤2 by norm_num) (show (1/16:ℝ)≤1 by norm_num)
  have hp2 : (2:ℝ)^(1/40:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ)≤2 by norm_num) (show (1/40:ℝ)≤1 by norm_num)
  constructor
  · have hh := Real.rpow_le_rpow hl.le hupp (show (0:ℝ)≤1/16 by norm_num)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hL.le] at hh
    nlinarith [mul_le_mul_of_nonneg_right hp1 (Real.rpow_nonneg hL.le (1/16))]
  · have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0<L/2) hlow
      (show (-1/40:ℝ)≤0 by norm_num)
    have he : (2:ℝ)^(-1/40:ℝ)=((2:ℝ)^(1/40:ℝ))⁻¹ := by
      rw [show (-1/40:ℝ)=-(1/40:ℝ) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    rw [Real.div_rpow hL.le (by norm_num : (0:ℝ)≤2),he,div_inv_eq_mul] at hh
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hp2 (Real.rpow_nonneg hL.le (-1/40))])

end TwoPointCorrelations

end OAI
end U53_10

section U53_11
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory Set
open scoped Classical

theorem mrt_log_short_energy_quarter (V : ℕ → Finset ℕ) (J : ℕ)
    (hprime : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j, p.Prime)
    (hdis : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) V)
    {P Q η : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hres : 2 ≤ mrtBaseResolution P Q η)
    (hrange : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j)
    {N H : ℕ} (hH4 : 4 ≤ H) (hHN : H ≤ N) (hsize : 2*Q ≤ (N:ℝ))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hnone : ∀ k ∈ ({N, 2*N} : Finset ℕ), ∀ v : ℝ, (N:ℝ)/H ≤ v → v ≤ (k:ℝ)/4 →
      (∫ t in Ioc (-v) v ∩ mrtNoSmallBand (mrtLogFamilyBins P Q η)
        (mrtLogFamilyPolynomial V F P Q η) (mrtLogFamilyThreshold P Q η) J,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) k t‖^2) ≤
          δ*(v/k+1)) :
    (∫ x in (N:ℝ)..(2*N),
      ‖shortExponentialSum (mrtTypicalCoefficient (Finset.Icc 1 J) V F) H 0 x‖^2) /
        ((N:ℝ)*(H:ℝ)^2) ≤
      (139968/(2*Real.pi)) *
        (12*(δ + 33792*Real.exp 1*(mrtBaseResolution P Q η)⁻¹ + 2*P⁻¹ +
          1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+Q/H)) +
          2048*Real.exp 1/(H:ℝ)^2) := by
  have hH : 0 < H := by omega
  have hN : 0 < N := hH.trans_le hHN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hH1 : (4:ℝ) ≤ H := by exact_mod_cast hH4
  have hTN : (N:ℝ)/H ≤ (N:ℝ)/4 := (div_le_iff₀ hHr).mpr (by nlinarith)
  let ε := δ + 33792*Real.exp 1*(mrtBaseResolution P Q η)⁻¹ + 2*P⁻¹ +
    1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+Q/H)
  have hk (k : ℕ) (hkm : k ∈ ({N, 2*N} : Finset ℕ)) :
      (∫ t : ℝ, mrtShortKernel ((N:ℝ)/H) t *
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Finset.Icc 1 J) V F) k t‖^2) ≤
        6*ε+1024*Real.exp 1/(H:ℝ)^2 := by
    have hNk : N ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
      omega
    have hNkr : (N:ℝ) ≤ k := by exact_mod_cast hNk
    have hkp : 0 < k := hN.trans_le hNk
    have hb := mrt_log_kernel_quarter_bound V J hprime hdis hP0 hQ0 hP hQ hPQ hη hη'
      hbudget hres hrange hkp (hsize.trans hNkr) F hF hFb (div_pos hNr hHr)
      (hTN.trans (by linarith : (N:ℝ)/4 ≤ (k:ℝ)/4)) hδ (hnone k hkm)
    have hq : ((N:ℝ)/H)*Q/k ≤ Q/H := by
      calc
        _ ≤ ((N:ℝ)/H)*Q/N :=
          div_le_div_of_nonneg_left (by positivity) hNr hNkr
        _ = _ := by field_simp
    have hratio : (((N:ℝ)/H)/k)^2 ≤ 1/(H:ℝ)^2 := by
      have hd : ((N:ℝ)/H)/k ≤ ((N:ℝ)/H)/N :=
        div_le_div_of_nonneg_left (by positivity) hNr hNkr
      have he : (((N:ℝ)/H)/N)^2 = 1/(H:ℝ)^2 := by field_simp
      exact (pow_le_pow_left₀ (by positivity) hd 2).trans_eq he
    have hc : 0 ≤ 1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹ := by positivity
    have he := mul_le_mul_of_nonneg_left hq hc
    have ht := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 1024*Real.exp 1 by positivity)
    have hterm :
        1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+(N:ℝ)/H*Q/k) ≤
        1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+Q/H) := by
      nlinarith only [he]
    apply hb.trans
    calc
      _ ≤ 6*(δ + 33792*Real.exp 1*(mrtBaseResolution P Q η)⁻¹ + 2*P⁻¹ +
          1024*Real.exp 2*(mrtBaseResolution P Q η)⁻¹*(1+Q/H)) +
          1024*Real.exp 1*(1/(H:ℝ)^2) := add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) (by norm_num)) ht
      _ = _ := by dsimp [ε]; ring
  have hs := add_le_add (hk N (by simp)) (hk (2*N) (by simp))
  have hb := mrt_literal_short_energy_dyadic
    (mrtTypicalCoefficient (Finset.Icc 1 J) V F) hH hHN
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ 12*ε+2048*Real.exp 1/(H:ℝ)^2
  calc
    _ ≤ 6*ε+1024*Real.exp 1/(H:ℝ)^2 + (6*ε+1024*Real.exp 1/(H:ℝ)^2) := hs
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U53_11

section U53_12
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma mrt_extra_bin_card {L : ℝ} (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) :
    ((mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
      (mrtExtraPrimeUpper L)).card:ℝ) ≤
      2*mrtExtraPrimeResolution L*L/Real.log L := by
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 < Real.log L := by linarith
  have hH : 1 ≤ mrtExtraPrimeResolution L := Real.one_le_rpow hL (by norm_num)
  have hq : 1 ≤ L/Real.log L := (le_div_iff₀ hlog0).mpr (by
    linarith [Real.log_le_sub_one_of_pos hL0])
  have hQ : 1 ≤ mrtExtraPrimeUpper L := Real.one_le_exp (by positivity)
  have hh := mrt_log_bin_card (P := mrtExtraPrimeLower L) (by linarith :
    0 ≤ mrtExtraPrimeResolution L) hQ
  have hprod := one_le_mul_of_one_le_of_one_le hH hq
  calc
    _ ≤ mrtExtraPrimeResolution L*Real.log (mrtExtraPrimeUpper L)+1 := hh
    _ = mrtExtraPrimeResolution L*(L/Real.log L)+1 := by
      rw [mrtExtraPrimeUpper,Real.log_exp]
    _ ≤ 2*(mrtExtraPrimeResolution L*(L/Real.log L)) := by linarith
    _ = _ := by ring

theorem mrt_extra_bin_cofactor_cost {L : ℝ} (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) :
    (((mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
      (mrtExtraPrimeUpper L)).card:ℝ)^2) /
      (mrtExtraPrimeResolution L*(L^(79/80:ℝ))^2) ≤ 4*L^(3/80:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hH0 : 0 < mrtExtraPrimeResolution L := Real.rpow_pos_of_pos hL0 _
  have hcard := mrt_extra_bin_card hL hlog
  have hratio : L/Real.log L ≤ L := div_le_self hL0.le hlog
  have hc : ((mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
      (mrtExtraPrimeUpper L)).card:ℝ) ≤ 2*mrtExtraPrimeResolution L*L := by
    have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2*mrtExtraPrimeResolution L by positivity)
    exact hcard.trans (by simpa only [mul_div_assoc] using hh)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
  have hp : (L^(79/80:ℝ))^2=L^(79/40:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
    norm_num
  have he : (2*mrtExtraPrimeResolution L*L)^2 /
      (mrtExtraPrimeResolution L*(L^(79/80:ℝ))^2) = 4*L^(3/80:ℝ) := by
    calc
      _ = 4*(mrtExtraPrimeResolution L*L^2)/(L^(79/80:ℝ))^2 := by
        field_simp [hH0.ne']
        ring
      _ = 4*(L^(1/80:ℝ)*L^(2:ℝ))/L^(79/40:ℝ) := by
        rw [hp,Real.rpow_two]
        rfl
      _ = 4*L^(161/80:ℝ)/L^(79/40:ℝ) := by
        rw [← Real.rpow_add hL0]
        norm_num
      _ = _ := by
        rw [mul_div_assoc,← Real.rpow_sub hL0]
        norm_num
  exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq he

theorem mrt_extra_bin_saved_cost {L : ℝ} (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) :
    (L^(-1/40:ℝ))^2 *
      ((((mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
        (mrtExtraPrimeUpper L)).card:ℝ)^2) /
        (mrtExtraPrimeResolution L*(L^(79/80:ℝ))^2)) ≤ 4*L^(-1/80:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hh := mul_le_mul_of_nonneg_left (mrt_extra_bin_cofactor_cost hL hlog)
    (sq_nonneg (L^(-1/40:ℝ)))
  apply hh.trans_eq
  have he : (L^(-1/40:ℝ))^2=L^(-1/20:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
    norm_num
  rw [he]
  calc
    _ = 4*(L^(-1/20:ℝ)*L^(3/80:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hL0]; norm_num

end TwoPointCorrelations

end OAI
end U53_12

section U53_13
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

lemma mrt_extra_prime_ratio {L : ℝ} (hL : 1 < L) :
    Real.log (mrtExtraPrimeLower L)/Real.log (mrtExtraPrimeUpper L) =
      2*Real.log L/L^(1/80:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hp := Real.rpow_pos_of_pos hL0 (1/80)
  have he : L^(79/80:ℝ)*L^(1/80:ℝ)=L := by
    rw [← Real.rpow_add hL0]
    norm_num
  simp only [mrtExtraPrimeLower,mrtExtraPrimeUpper,Real.log_exp]
  field_simp [hL0.ne',hlog.ne',hp.ne']
  nlinarith [congrArg (fun x : ℝ => 2*Real.log L*x) he]

theorem mrt_extra_prime_mass :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ mrtExtraPrimeLower L ∧
      (∑ p ∈ mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L),
        1/(p:ℝ)) ≤ (1/50:ℝ)*Real.log L := by
  obtain ⟨C,hC,hM⟩ := mrt_prime_band_mertens
  filter_upwards [mrt_extra_band_geometry,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (200*C)))]
    with L hg hL hlog
  have hL0 : 0 < L := by linarith
  have hlog1 : 1 ≤ Real.log L := (le_max_left _ _).trans hlog
  have hlog0 : 0 < Real.log L := by linarith
  have hLC : 200*C ≤ Real.log L := (le_max_right _ _).trans hlog
  have hpow : 1 ≤ L^(79/80:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hP : 2 ≤ mrtExtraPrimeLower L := by
    have hh := Real.add_one_le_exp (2*L^(79/80:ℝ))
    change 2 ≤ Real.exp (2*L^(79/80:ℝ))
    linarith
  refine ⟨hP,?_⟩
  have hm := (abs_le.mp (hM (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
    hP hg.2.2.1)).2
  have hmain : Real.log (Real.log (mrtExtraPrimeUpper L))-
      Real.log (Real.log (mrtExtraPrimeLower L)) ≤ (1/80:ℝ)*Real.log L := by
    simp only [mrtExtraPrimeUpper,mrtExtraPrimeLower,Real.log_exp]
    rw [Real.log_div hL0.ne' hlog0.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.rpow_pos_of_pos hL0 _).ne',
      Real.log_rpow hL0]
    have hll := Real.log_nonneg hlog1
    have htwo := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    linarith
  linarith

end TwoPointCorrelations

end OAI
end U53_13

section U53_14
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

lemma mrt_eventually_final_band_target :
    ∀ᶠ L : ℝ in atTop, (200*Real.log L+1)^3 ≤ Real.sqrt L := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).bound
    (show (0:ℝ)<1/400 by norm_num)
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hb,hp,eventually_ge_atTop (1:ℝ)] with L hb hp hL
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
  have hh : 200*Real.log L+1 ≤ L^(1/6:ℝ) := by linarith
  calc
    _ ≤ (L^(1/6:ℝ))^3 := pow_le_pow_left₀ (by positivity) hh 3
    _ = Real.sqrt L := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le,Real.sqrt_eq_rpow]
      norm_num

theorem mrt_final_band_geometry :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : ℝ,
    1 ≤ Real.log P → 1 ≤ Real.log Q → Real.log Q ≤ Real.sqrt L →
    (200*Real.log L+1 ≤ Real.log P ∨
      Real.log (mrtBandUpper Q 2) ≤ Real.sqrt L) →
    ∃ J : ℕ, 1 ≤ J ∧
      200*Real.log L+1 ≤ Real.log (mrtBandLower P Q J) ∧
      Real.sqrt L < Real.log (mrtBandUpper Q (J+1)) ∧
      ∀ j ∈ Icc 1 J, Real.log (mrtBandUpper Q j) ≤ Real.sqrt L := by
  filter_upwards [mrt_eventually_final_band_target] with L hL
  intro P Q hP hQ hQupper hfirst
  exact mrt_maximal_band_lower hP hQ hQupper hL hfirst

theorem mrt_final_band_geometry_fixed (P Q : ℝ)
    (hP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) :
    ∀ᶠ L : ℝ in atTop, ∃ J : ℕ, 1 ≤ J ∧
      200*Real.log L+1 ≤ Real.log (mrtBandLower P Q J) ∧
      Real.sqrt L < Real.log (mrtBandUpper Q (J+1)) ∧
      ∀ j ∈ Icc 1 J, Real.log (mrtBandUpper Q j) ≤ Real.sqrt L := by
  have hs := Real.tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (max (Real.log Q) (Real.log (mrtBandUpper Q 2))))
  filter_upwards [mrt_final_band_geometry,hs] with L hL hs
  exact hL P Q hP hQ ((le_max_left _ _).trans hs)
    (Or.inr ((le_max_right _ _).trans hs))

end TwoPointCorrelations

end OAI
end U53_14

section U53_15
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem mrt_no_small_final_samples :
    ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), OneBounded F →
    ∀ J j : ℕ, j < J → ∀ P Q : ℝ, 1 ≤ Real.log Q →
    2 ≤ mrtBaseResolution P Q (1/100) →
    (∀ p ∈ V (j+1), p.Prime) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ T : ℝ, 1 < T → T ≤ Real.exp L → ∀ S : Finset ℝ,
    (∀ t ∈ S, |t| ≤ T) →
    (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
    (∀ t ∈ S, t ∈ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
      (mrtLogFamilyPolynomial V F P Q (1/100))
      (mrtLogFamilyThreshold P Q (1/100)) J) →
    (S.card:ℝ) ≤ (mrtLogFamilyBins P Q (1/100) j).card *
      Real.exp ((99/200:ℝ)*L) := by
  filter_upwards [mrt_final_prime_large_samples,
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with L hfinal hLL
  intro V F hF J j hj P Q hQ hres hprime hrange hlo hhi T hT hTU S hS hsep hno
  let H := mrtResolution P Q (1/100) (j+1)
  let K := mrtLogFamilyBins P Q (1/100) j
  let S' := fun k => S.filter (fun t => mrtLogFamilyThreshold P Q (1/100) j k <
    ‖mrtLogFamilyPolynomial V F P Q (1/100) j k t‖)
  have hH : 2 ≤ H := by
    have hj1 : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    have hs : 1 ≤ ((j+1:ℕ):ℝ)^2 := one_le_pow₀ hj1
    dsimp [H,mrtResolution]
    nlinarith [mrtBaseResolution_pos P Q (1/100)]
  have hH0 : 0 < H := by linarith
  have hBU : 1 ≤ mrtBandUpper Q (j+1) := by
    have hlogQ : 0 ≤ Real.log Q := by linarith
    unfold mrtBandUpper
    exact Real.one_le_exp (by positivity)
  have hd := mrt_log_bin_prime_data (V (j+1)) hH (Real.exp_pos _) hprime hrange
  have hcover : S ⊆ K.biUnion S' := by
    intro t ht
    obtain ⟨k,hk,htk⟩ := mrt_no_small_band_large_witness
      (mrtLogFamilyBins P Q (1/100)) (mrtLogFamilyPolynomial V F P Q (1/100))
      (mrtLogFamilyThreshold P Q (1/100)) hj (hno t ht)
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨ht,htk⟩⟩
  have hcard : (S.card:ℝ) ≤ ∑ k ∈ K, ((S' k).card:ℝ) := by
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  apply hcard.trans
  calc
    _ ≤ ∑ _k ∈ K, Real.exp ((99/200:ℝ)*L) := by
      apply sum_le_sum
      intro k hk
      let Y := mrtPrimeLogLower H k
      have hYlow : 200*Real.log L ≤ Real.log Y := by
        have hh := mrt_log_bin_lower_endpoint (by linarith : 1 ≤ H)
          (Real.exp_pos _) (mem_Icc.mp hk).1
        have hh' := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hh
        rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp] at hh'
        change -1+Real.log (mrtBandLower P Q (j+1)) ≤ Real.log Y at hh'
        linarith
      have hY : 1 < Y := (Real.one_lt_exp_iff.mpr
        (show 0 < (k:ℝ)/H by
          have hh : 0 < Real.log Y := by linarith
          simpa only [Y,mrtPrimeLogLower,Real.log_exp] using hh))
      have hYhi : Real.log Y ≤ Real.sqrt L :=
        (Real.log_le_log (by linarith : 0 < Y)
          (mrt_prime_log_lower_le_upper hH0 hBU (mem_Icc.mp hk).2)).trans hhi
      let α := mrtFrequencyExponent (1/100) j
      have hα : 0 ≤ α := mrtFrequencyExponent_nonneg (by norm_num) (by norm_num) j
      have hαu : α ≤ 6/25 := by
        have hh := (mrtFrequencyExponent_bounds (show (0:ℝ) ≤ 1/100 by norm_num) j).2
        exact hh.trans_eq (by norm_num)
      apply hfinal Y T α hY hYlow hYhi hT hTU hα hαu
        ((V (j+1)).filter (fun p => mrtPrimeLogBin H p = k))
        (fun p hp => hprime p (mem_filter.mp hp).1)
        (fun p hp => ?_) F hF (S' k)
        (fun t ht => hS t (mem_filter.mp ht).1)
        (fun t ht s hs hts => hsep t (mem_filter.mp ht).1 s (mem_filter.mp hs).1 hts)
        (fun t ht => ?_)
      · have hh := hd.2 p (mem_filter.mp hp).1
        have hu := hh.2.trans (mul_le_mul_of_nonneg_right
          (mrt_prime_log_width hH).2.1 (Real.exp_pos _).le)
        simpa only [(mem_filter.mp hp).2] using And.intro hh.1 hu
      · exact (mem_filter.mp ht).2.le
    _ = _ := by simp [K]

end TwoPointCorrelations

end OAI
end U53_15

section U53_16
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

theorem HalaszHighPrimeInput.extra_cofactor (hhigh : HalaszHighPrimeInput) :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (P Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
      ∀ (A : Finset ℕ), (∀ p ∈ A, p.Prime) →
      ∀ a : ℝ, 1 ≤ a → a ≤ Real.exp (Real.log N/Real.log (Real.log N)) →
      ∀ t τ : ℝ, |t| ≤ N → |τ| ≤ 2*N →
      (∀ v : ℝ, |v| ≤ 2*N → squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        squaredDistance F (mrtArchimedeanTwist v) (2*N)) →
      (Real.log N)^(1/16:ℝ) ≤ |t-τ| →
      ‖mrtCofactorPolynomial A (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        2*(Real.log N)^(-1/40:ℝ) := by
  obtain ⟨X₀,hcofactor⟩ := hhigh.actual_cofactor
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hcofactor
  filter_upwards [halasz_cofactor_floor_scale X₀ n₀,eventually_ge_atTop 2]
    with N hscale hN
  intro F hF1 hFm hFb P Q J hQ hband A hA a ha haU t τ ht hτ hmin haway
  let n := ⌊(2*N:ℝ)/a⌋₊
  obtain ⟨hbase,hnlarge,hnupper,hncube,hloglow,hlogupper,hwidth⟩ := hscale a ha haU
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hLN : 0 < Real.log (N:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hdec := halasz_cofactor_scale_decay hLN hloglow hlogupper
  have hband' : mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log (2*N:ℕ))) := by
    apply hband.trans
    apply Real.exp_le_exp.mpr
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log hN0
    exact_mod_cast (show N≤2*N by omega)
  have ht' : |t|+Real.log (n:ℝ)^8 ≤ (2*N:ℕ) := by
    push_cast
    linarith
  have hτ' : |τ| ≤ (2*N:ℕ) := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hτ
  have hmin' : ∀ v:ℝ, |v| ≤ (2*N:ℕ) →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        squaredDistance F (mrtArchimedeanTwist v) (2*N) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hmin
  have hh := hn₀ n hnlarge N a ha hbase rfl (2*N) hnupper hncube
    F hF1 hFm hFb P Q J hQ hband' A hA t τ hτ' hmin' ht' (hdec.1.trans haway)
  exact hh.trans hdec.2

end TwoPointCorrelations

end OAI
end U53_16

section U53_17
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

lemma halasz_large_minimum_cutoff (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (F : ℕ → ℂ), OneBounded F → ∀ v : ℝ,
      (1/10:ℝ)*Real.log (Real.log X) ≤ squaredDistance F (mrtArchimedeanTwist v) X →
      2*((3/100:ℝ)*Real.log (Real.log n))+K ≤
        squaredDistance F (mrtArchimedeanTwist v) n := by
  obtain ⟨K₀,hK₀,hcut⟩ := halasz_distance_cutoff_loss
  have hll := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (25*(K+K₀)))
  filter_upwards [eventually_ge_atTop 2,hll] with n hn2 hlln
  intro X hnX hX F hF v hv
  have hlogn : 0 < Real.log (n:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hlog : Real.log (n:ℝ) ≤ Real.log (X:ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hnX)
  have hllmono := Real.log_le_log hlogn hlog
  have hc := hcut F hF n X hn2 hnX hX v
  dsimp only [Function.comp_def] at hlln
  linarith

theorem halasz_large_minimum_actual_cofactor :
    ∃ X₀ : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (N : ℕ) (a : ℝ), 1 ≤ a → X₀ ≤ (⌊(N:ℝ)/a⌋₊:ℝ) →
      n = ⌊(2*N:ℝ)/a⌋₊ → ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ v : ℝ, |v| ≤ X → (1/10:ℝ)*Real.log (Real.log X) ≤
        squaredDistance F (mrtArchimedeanTwist v) X) →
      ∀ (P Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) → ∀ t : ℝ,
      |t|+(Real.log n)^8 ≤ X →
      ‖mrtCofactorPolynomial A (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        (Real.log n)^(-1/40:ℝ) := by
  obtain ⟨C,K,X₀,hC,hK,hcofactor⟩ := halasz_exceptional_typical_window
  refine ⟨X₀,?_⟩
  have hlog : Tendsto (fun n:ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [halasz_large_minimum_cutoff K,halasz_cofactor_band_count,
    hlog.eventually (halasz_exceptional_decay C hC.le),
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with n hcut hcount hdec hln
  intro N a ha hbase hn X hnX hX F hF1 hFm hFb hmin P Q J hQ hband A hA t ht
  let R := (Real.log n)^(1/16:ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg (by linarith) _
  have hM : 0 ≤ (3/100:ℝ)*Real.log (Real.log n) :=
    mul_nonneg (by norm_num) (Real.log_nonneg hln)
  have hd : ∀ v:ℝ, |v-t| ≤ (Real.log n)^8 → 1/2 ≤ |v-(t+R)| →
      2*((3/100:ℝ)*Real.log (Real.log n))+K ≤
        squaredDistance F (mrtArchimedeanTwist v) n := by
    intro v hv _
    have hvX : |v| ≤ X := by
      have hh := abs_add_le (v-t) t
      rw [sub_add_cancel] at hh
      linarith
    exact hcut X hnX hX F hFb v (hmin v hvX)
  have hb := hcofactor N a ha hbase F hF1 hFm hFb ℕ (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) A
    (fun _ _ _ hp => mrtPrimeBand_prime hp) hA t (t+R)
    ((3/100:ℝ)*Real.log (Real.log n)) hM (by simpa only [← hn] using hd)
  have haway : (Real.log n)^(1/16:ℝ)/2 ≤ |(t+R)-t| := by
    rw [add_sub_cancel_left,abs_of_nonneg hR]
    change R/2 ≤ R
    linarith
  have hsave := hdec ((2:ℝ)^(Icc 1 J).card) ((t+R)-t) (by positivity)
    (hcount X hnX hX Q J hQ hband) haway
  apply hb.trans
  simpa only [← hn,mul_comm C] using hsave

theorem halasz_large_minimum_extra_cofactor :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ v : ℝ, |v| ≤ 2*N → (1/10:ℝ)*Real.log (Real.log (2*N:ℕ)) ≤
        squaredDistance F (mrtArchimedeanTwist v) (2*N)) →
      ∀ (P Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
      ∀ (A : Finset ℕ), (∀ p ∈ A, p.Prime) →
      ∀ a : ℝ, 1 ≤ a → a ≤ Real.exp (Real.log N/Real.log (Real.log N)) →
      ∀ t : ℝ, |t| ≤ N →
      ‖mrtCofactorPolynomial A (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        2*(Real.log N)^(-1/40:ℝ) := by
  obtain ⟨X₀,hcofactor⟩ := halasz_large_minimum_actual_cofactor
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hcofactor
  filter_upwards [halasz_cofactor_floor_scale X₀ n₀,eventually_ge_atTop 2]
    with N hscale hN
  intro F hF1 hFm hFb hmin P Q J hQ hband A hA a ha haU t ht
  let n := ⌊(2*N:ℝ)/a⌋₊
  obtain ⟨hbase,hnlarge,hnupper,hncube,hloglow,hlogupper,hwidth⟩ := hscale a ha haU
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hLN : 0 < Real.log (N:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hdec := halasz_cofactor_scale_decay hLN hloglow hlogupper
  have hband' : mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log (2*N:ℕ))) := by
    apply hband.trans
    apply Real.exp_le_exp.mpr
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log hN0
    exact_mod_cast (show N≤2*N by omega)
  have ht' : |t|+Real.log (n:ℝ)^8 ≤ (2*N:ℕ) := by
    push_cast
    linarith
  have hmin' : ∀ v:ℝ, |v| ≤ (2*N:ℕ) →
      (1/10:ℝ)*Real.log (Real.log (2*N:ℕ)) ≤
        squaredDistance F (mrtArchimedeanTwist v) (2*N) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hmin
  have hh := hn₀ n hnlarge N a ha hbase rfl (2*N) hnupper hncube
    F hF1 hFm hFb hmin' P Q J hQ hband' A hA t ht'
  exact hh.trans hdec.2

end TwoPointCorrelations

end OAI
end U53_17

section U53_18
namespace OAI

namespace TwoPointCorrelations

lemma mrt_extra_sieve_tail {M L : ℝ} {j : ℕ} (hL : 1 ≤ L)
    (hM : M ≤ Real.log L/50) (hj : Real.log L/5 ≤ (j:ℝ)) :
    Real.exp (2*M)/(2:ℝ)^j ≤ L^(-3/50:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at hh
    linarith
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),
    ← Real.exp_sub,Real.rpow_def_of_pos hL0]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right hj (show (0:ℝ) ≤ 1/2 by norm_num)
  have hn := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)
  nlinarith

lemma mrt_extra_sieve_boundary {L Q C : ℝ} (N r : ℕ)
    (hL : 1 ≤ L) (hLL : 100 ≤ Real.log L)
    (hsmall : Real.log L/5+3 ≤ L/20)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.exp (L/Real.log L))
    (hC0 : 0 ≤ C) (hC : C ≤ Q) (hN : Real.exp L ≤ N)
    (hr : ((2*r+1:ℕ):ℝ) ≤ Real.log L/5+3) :
    (1/(N:ℝ))*((2*r+1:ℕ):ℝ)*(C*Q+1)^(2*r) ≤ Real.exp (-L/4) := by
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := by linarith
  have hN0 : (0:ℝ) < N := (Real.exp_pos L).trans_le hN
  have hbase : 1 ≤ C*Q+1 := by nlinarith [mul_nonneg hC0 hQ0]
  have hbase0 : 0 < C*Q+1 := by linarith
  have hb : C*Q+1 ≤ 2*Real.exp (2*L/Real.log L) := by
    have hcq : C*Q ≤ Q^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hC hQ0]
    have hq2 := pow_le_pow_left₀ hQ0 hQ 2
    have hexp : (Real.exp (L/Real.log L))^2 = Real.exp (2*L/Real.log L) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp] at hq2
    have he1 : 1 ≤ Real.exp (2*L/Real.log L) := Real.one_le_exp (by positivity)
    linarith
  have hlogbase : Real.log (C*Q+1) ≤ Real.log 2+2*L/Real.log L := by
    have hh := Real.log_le_log hbase0 hb
    simpa only [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _),
      Real.log_exp] using hh
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog21 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hr' : ((2*r:ℕ):ℝ) ≤ Real.log L/5+3 := by
    push_cast at hr ⊢
    linarith
  have hfrac : 6*L/Real.log L ≤ (3/50:ℝ)*L := by
    apply (div_le_iff₀ hlog).mpr
    have hh := mul_le_mul_of_nonneg_right hLL
      (show 0 ≤ (3/50:ℝ)*L by positivity)
    nlinarith
  have hprod : (Real.log L/5+3)*(1+2*L/Real.log L) =
      (Real.log L/5+3)+2*L/5+6*L/Real.log L := by
    field_simp
    ring
  have hexponent : ((2*r:ℕ):ℝ)*Real.log (C*Q+1) ≤ (3/5:ℝ)*L := by
    calc
      _ ≤ (Real.log L/5+3)*(Real.log 2+2*L/Real.log L) :=
        mul_le_mul hr' hlogbase (Real.log_nonneg hbase) (by positivity)
      _ ≤ (Real.log L/5+3)*(1+2*L/Real.log L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by rw [hprod]; linarith
  have hpow : (C*Q+1)^(2*r) ≤ Real.exp ((3/5:ℝ)*L) := by
    rw [mrt_nat_pow_eq_exp hbase0]
    exact Real.exp_le_exp.mpr hexponent
  have hj : ((2*r+1:ℕ):ℝ) ≤ Real.exp (L/20) :=
    (hr.trans hsmall).trans (by linarith [Real.add_one_le_exp (L/20)])
  have hinv : 1/(N:ℝ) ≤ Real.exp (-L) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hN
  calc
    _ ≤ Real.exp (-L)*Real.exp (L/20)*Real.exp ((3/5:ℝ)*L) :=
      mul_le_mul (mul_le_mul hinv hj (by positivity) (by positivity)) hpow
        (by positivity) (by positivity)
    _ = Real.exp ((-7/20:ℝ)*L) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end TwoPointCorrelations

end OAI
end U53_18

section U53_19
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

lemma mrt_eventually_common_band_target :
    ∀ᶠ L : ℝ in atTop, (400*Real.log L+1)^3 ≤ Real.sqrt L := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).bound
    (show (0:ℝ)<1/800 by norm_num)
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hb,hp,eventually_ge_atTop (1:ℝ)] with L hb hp hL
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
  have hh : 400*Real.log L+1 ≤ L^(1/6:ℝ) := by linarith
  calc
    _ ≤ (L^(1/6:ℝ))^3 := pow_le_pow_left₀ (by positivity) hh 3
    _ = Real.sqrt L := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le,Real.sqrt_eq_rpow]
      norm_num

lemma mrt_dyadic_log_comparison {N k : ℕ} (hN : 2 ≤ N)
    (hL : 1 ≤ Real.log (N:ℝ)) (hLL : 1 ≤ Real.log (Real.log (N:ℝ)))
    (hNk : N ≤ k) (hk : k ≤ 2*N) :
    Real.log (N:ℝ) ≤ Real.log (k:ℝ) ∧
    Real.log (k:ℝ) ≤ 2*Real.log (N:ℝ) ∧
    Real.log (Real.log (k:ℝ)) ≤ 2*Real.log (Real.log (N:ℝ)) := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hk0 : 0 < (k:ℝ) := hN0.trans_le (by exact_mod_cast hNk)
  have hLN0 : 0 < Real.log (N:ℝ) := by linarith
  have hlow := Real.log_le_log hN0 (show (N:ℝ) ≤ k by exact_mod_cast hNk)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hu : Real.log (k:ℝ) ≤ 2*Real.log (N:ℝ) := by
    have hh := Real.log_le_log hk0 (show (k:ℝ) ≤ 2*(N:ℝ) by exact_mod_cast hk)
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hN0.ne'] at hh
    linarith
  refine ⟨hlow,hu,?_⟩
  have hh := Real.log_le_log (hLN0.trans_le hlow) hu
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hLN0.ne'] at hh
  linarith

lemma mrt_dyadic_log_error {N k : ℕ} (hN : 2 ≤ N)
    (hL : 1 ≤ Real.log (N:ℝ)) (hLL : 1 ≤ Real.log (Real.log (N:ℝ)))
    (hNk : N ≤ k) (hk : k ≤ 2*N) :
    Real.log (Real.log (k:ℝ))/(Real.log k)^(1/100:ℝ) ≤
      2*(Real.log (Real.log (N:ℝ))/(Real.log N)^(1/100:ℝ)) := by
  obtain ⟨hlow,_,hu⟩ := mrt_dyadic_log_comparison hN hL hLL hNk hk
  have hLN0 : 0 < Real.log (N:ℝ) := by linarith
  have hlpow := Real.rpow_le_rpow hLN0.le hlow (show (0:ℝ)≤1/100 by norm_num)
  calc
    _ ≤ (2*Real.log (Real.log (N:ℝ)))/(Real.log k)^(1/100:ℝ) :=
      div_le_div_of_nonneg_right hu (by positivity)
    _ ≤ (2*Real.log (Real.log (N:ℝ)))/(Real.log N)^(1/100:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlpow
    _ = _ := by ring

lemma mrt_common_density_power {L : ℝ} (hL : 1 ≤ L) :
    Real.sqrt L ≤ L^(99/100:ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

lemma mrt_common_density_cutoff {L Q : ℝ} (hL : 1 ≤ L) (J : ℕ)
    (hup : ∀ i ∈ Icc 1 J, mrtBandUpper Q i ≤ Real.exp (Real.sqrt L)) :
    ∀ i ∈ Icc 1 J, mrtBandUpper Q i ≤ Real.exp (L^(99/100:ℝ)) := by
  intro i hi
  exact (hup i hi).trans (Real.exp_le_exp.mpr (mrt_common_density_power hL))

theorem mrt_log_error_published_rate :
    ∀ᶠ L : ℝ in atTop,
      Real.log L/L^(1/100:ℝ) ≤ L^(-1/350:ℝ) ∧
      Real.sqrt (Real.log L/L^(1/100:ℝ)) ≤ L^(-1/700:ℝ) := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/140 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [hb,eventually_ge_atTop (1:ℝ)] with L hb hL
  have hL0 : 0 < L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _),one_mul] at hb
  have hh : Real.log L/L^(1/100:ℝ) ≤ L^(-1/350:ℝ) := by
    calc
      _ ≤ L^(1/140:ℝ)/L^(1/100:ℝ) := div_le_div_of_nonneg_right hb (by positivity)
      _ = _ := by rw [← Real.rpow_sub hL0]; norm_num
  refine ⟨hh,?_⟩
  apply (Real.sqrt_le_sqrt hh).trans_eq
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hL0.le]
  norm_num

theorem mrt_common_final_band_geometry :
    ∀ᶠ N : ℕ in atTop, ∀ P Q : ℝ,
      1 ≤ Real.log P → 1 ≤ Real.log Q → Real.log Q ≤ Real.sqrt (Real.log N) →
      (400*Real.log (Real.log N)+1 ≤ Real.log P ∨
        Real.log (mrtBandUpper Q 2) ≤ Real.sqrt (Real.log N)) →
      ∃ J : ℕ, 1 ≤ J ∧
        Real.sqrt (Real.log N) < Real.log (mrtBandUpper Q (J+1)) ∧
        ∀ k ∈ ({N,2*N} : Finset ℕ),
          200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
          ∀ i ∈ Icc 1 J, mrtBandUpper Q i ≤ Real.exp (Real.sqrt (Real.log k)) := by
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually mrt_eventually_common_band_target,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop 2] with N htarget hL hLL hN
  intro P Q hP hQ hQu hfirst
  obtain ⟨J,hJ,hlo,hnext,hup⟩ := mrt_maximal_band_lower hP hQ hQu htarget hfirst
  refine ⟨J,hJ,hnext,?_⟩
  intro k hk
  have hNk : N ≤ k := by simp only [mem_insert,mem_singleton] at hk; omega
  have hkN : k ≤ 2*N := by simp only [mem_insert,mem_singleton] at hk; omega
  obtain ⟨hloglow,_,hloghi⟩ := mrt_dyadic_log_comparison hN hL hLL hNk hkN
  refine ⟨by linarith,?_⟩
  intro i hi
  have hh : Real.log (mrtBandUpper Q i) ≤ Real.sqrt (Real.log k) :=
    (hup i hi).trans (Real.sqrt_le_sqrt hloglow)
  have he := Real.exp_le_exp.mpr hh
  rw [Real.exp_log (show 0 < mrtBandUpper Q i from Real.exp_pos _)] at he
  exact he

theorem mrt_common_final_band_fixed (P Q : ℝ)
    (hP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) :
    ∀ᶠ N : ℕ in atTop, ∃ J : ℕ, 1 ≤ J ∧
      Real.sqrt (Real.log N) < Real.log (mrtBandUpper Q (J+1)) ∧
      ∀ k ∈ ({N,2*N} : Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ i ∈ Icc 1 J, mrtBandUpper Q i ≤ Real.exp (Real.sqrt (Real.log k)) := by
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (Real.tendsto_sqrt_atTop.comp hlog).eventually
    (eventually_ge_atTop (max (Real.log Q) (Real.log (mrtBandUpper Q 2))))
  filter_upwards [mrt_common_final_band_geometry,hs] with N hN hs
  exact hN P Q hP hQ ((le_max_left _ _).trans hs)
    (Or.inr ((le_max_right _ _).trans hs))

end TwoPointCorrelations

end OAI
end U53_19

section U53_20
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

lemma mrt_final_bin_count_coarse {L P Q η : ℝ} (hL : 1 ≤ L)
    (hP : 1 ≤ P) (hPQ : P ≤ Q) (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η)
    (j : ℕ) (hupper : Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L) :
    ((mrtLogFamilyBins P Q η j).card:ℝ) ≤ L^2*Real.exp (Real.sqrt L)+1 := by
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := by linarith
  have hj : (j+1:ℕ) ≥ 1 := by omega
  have hindex : ((j+1:ℕ):ℝ) ≤ Real.sqrt L :=
    (mrt_band_index_le_log_upper Q (j+1) hj hQ).trans hupper
  have hj2 : (((j+1:ℕ):ℝ))^2 ≤ L := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (j+1)) hindex 2
    simpa only [Real.sq_sqrt hL0.le] using hh
  have hlogQ : Real.log Q ≤ Real.sqrt L := by
    have hh := (mrt_band_upper_log_mono hQ (i := 1) (j := j+1) (by omega) (by omega)).trans hupper
    simpa [mrtBandUpper] using hh
  have hlogP : Real.log P ≤ Real.sqrt L :=
    (Real.log_le_log hP0 hPQ).trans hlogQ
  have hPupper : P ≤ Real.exp (Real.sqrt L) := by
    simpa only [Real.exp_log hP0] using Real.exp_le_exp.mpr hlogP
  have hH : mrtResolution P Q η (j+1) ≤ L*Real.exp (Real.sqrt L) :=
    (mrt_resolution_le hP hQ hη (j+1)).trans
      (mul_le_mul hj2 hPupper (by positivity) hL0.le)
  have hBU : 1 ≤ mrtBandUpper Q (j+1) := by
    have hq0 : 0 ≤ Real.log Q := by linarith
    unfold mrtBandUpper
    exact Real.one_le_exp (by positivity)
  have hH0 : 0 ≤ mrtResolution P Q η (j+1) :=
    (mrtResolution_pos P Q η hj).le
  have hcard := mrt_log_bin_card (P := mrtBandLower P Q (j+1)) hH0 hBU
  change ((mrtLogFamilyBins P Q η j).card:ℝ) ≤
    mrtResolution P Q η (j+1)*Real.log (mrtBandUpper Q (j+1))+1 at hcard
  apply hcard.trans
  have hroot := Real.sqrt_le_self_iff.mpr (Or.inr hL)
  have hbound := mul_le_mul hH (hupper.trans hroot)
    (Real.log_nonneg hBU) (by positivity)
  nlinarith

lemma mrt_eventually_bin_count_budget :
    ∀ᶠ L : ℝ in atTop, L^2*Real.exp (Real.sqrt L)+1 ≤
      Real.exp ((3/1000:ℝ)*L) := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1/4000 by norm_num)
  filter_upwards [hb,eventually_ge_atTop (1000000:ℝ)] with L hb hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL1),Real.norm_eq_abs,
    Real.rpow_one,abs_of_pos hL0] at hb
  have hroot : Real.sqrt L ≤ L/1000 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hh := mul_nonneg (show 0 ≤ L-1000000 by linarith) hL0.le
    nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he1 : 1 ≤ Real.exp (Real.sqrt L) := Real.one_le_exp (Real.sqrt_nonneg L)
  have hL2 : 1 ≤ L^2 := one_le_pow₀ hL1
  have hprod : 1 ≤ L^2*Real.exp (Real.sqrt L) :=
    one_le_mul_of_one_le_of_one_le hL2 he1
  have he : Real.exp (2*Real.log L)=L^2 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hL0] using Real.exp_nat_mul (Real.log L) 2
  calc
    _ ≤ 2*L^2*Real.exp (Real.sqrt L) := by nlinarith
    _ = Real.exp (Real.log 2+2*Real.log L+Real.sqrt L) := by
      conv_rhs => rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),he]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem mrt_final_bin_count :
    ∀ᶠ L : ℝ in atTop, ∀ P Q η : ℝ,
      1 ≤ P → P ≤ Q → 1 ≤ Real.log Q → 0 ≤ η → ∀ j : ℕ,
      Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
      ((mrtLogFamilyBins P Q η j).card:ℝ) ≤ Real.exp ((3/1000:ℝ)*L) := by
  filter_upwards [mrt_eventually_bin_count_budget,eventually_ge_atTop (1:ℝ)] with L hb hL
  intro P Q η hP hPQ hQ hη j hupper
  exact (mrt_final_bin_count_coarse hL hP hPQ hQ hη j hupper).trans hb

end TwoPointCorrelations

end OAI
end U53_20

section U53_21
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

theorem mrt_extra_prime_avoidance : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (A N : ℕ) [NeZero N], Real.exp L ≤ N →
      (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids
          (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)) (A+j.val)) ≤
        C*Real.log L/L^(1/80:ℝ) := by
  obtain ⟨C,hC,hband⟩ := mrt_missing_band_probability
  refine ⟨2*C+2,by positivity,?_⟩
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1/8 by norm_num)
  filter_upwards [mrt_extra_band_geometry,mrt_extra_prime_mass,hb,
    eventually_ge_atTop (120:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))]
    with L hg hm hb hL hLL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLgt : 1 < L := by linarith
  have hlog : 0 < Real.log L := by linarith
  rw [Real.norm_eq_abs,abs_of_pos hlog,Real.norm_eq_abs,Real.rpow_one,
    abs_of_pos hL0] at hb
  have hsmall : Real.log L/5+3 ≤ L/20 := by linarith
  intro A N _ hN
  let r := ⌈Real.log L/10⌉₊
  have hrlo : Real.log L/10 ≤ (r:ℝ) := Nat.le_ceil _
  have hrhi : (r:ℝ) < Real.log L/10+1 := Nat.ceil_lt_add_one (by positivity)
  have horder : Real.log L/5 ≤ ((2*r+1:ℕ):ℝ) := by push_cast; linarith
  have horder' : ((2*r+1:ℕ):ℝ) ≤ Real.log L/5+3 := by push_cast; linarith
  have htail := mrt_extra_sieve_tail hL1
    (show (∑ p ∈ mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L),
      1/(p:ℝ)) ≤ Real.log L/50 by linarith [hm.2]) horder
  have hboundary := mrt_extra_sieve_boundary N r hL1 hLL hsmall
    (show 0 ≤ mrtExtraPrimeUpper L from (Real.exp_pos _).le)
    (show mrtExtraPrimeUpper L ≤ Real.exp (L/Real.log L) from le_rfl)
    (Nat.cast_nonneg (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)).card)
    (mrt_prime_band_card_le (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
      (Real.exp_pos _).le) hN horder'
  have hpower : L^(-3/50:ℝ) ≤ Real.log L/L^(1/80:ℝ) := by
    calc
      _ ≤ L^(-1/80:ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = 1/L^(1/80:ℝ) := by
        have he : (-1/80:ℝ) = -(1/80:ℝ) := by ring
        rw [he,Real.rpow_neg hL0.le]
        simp only [one_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hexp : Real.exp (-L/4) ≤ L^(-3/50:ℝ) := by
    rw [Real.rpow_def_of_pos hL0]
    apply Real.exp_le_exp.mpr
    linarith [Real.log_le_sub_one_of_pos hL0]
  have hh := hband (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L) hm.1 hg.2.2.1 A N r
  rw [mul_div_assoc,mrt_extra_prime_ratio hLgt] at hh
  calc
    _ ≤ C*(2*Real.log L/L^(1/80:ℝ))+2*(Real.log L/L^(1/80:ℝ)) := by
      linarith [htail.trans hpower,hboundary.trans (hexp.trans hpower)]
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U53_21

section U53_22
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

lemma mrt_final_band_budget_dichotomy :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : ℝ, 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      400*Real.log L+1 ≤ Real.log P ∨
        Real.log (mrtBandUpper Q 2) ≤ Real.sqrt L := by
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<249/500 by norm_num)).eventually
    (eventually_ge_atTop (1024:ℝ))
  filter_upwards [hp,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with L hp hL hlogL
  have hL0 : 0 < L := by linarith
  intro P Q hQ hbudget
  by_cases hfirst : 400*Real.log L+1 ≤ Real.log P
  · exact Or.inl hfirst
  right
  have hnot : Real.log P < 400*Real.log L+1 := lt_of_not_ge hfirst
  have hsmall : Real.log (Real.log Q) ≤ Real.log L/1000 := by linarith
  have hQ0 : 0 < Real.log Q := by linarith
  have hq : Real.log Q ≤ L^(1/1000:ℝ) := by
    calc
      _ = Real.exp (Real.log (Real.log Q)) := (Real.exp_log hQ0).symm
      _ ≤ Real.exp (Real.log L/1000) := Real.exp_le_exp.mpr hsmall
      _ = _ := by rw [Real.rpow_def_of_pos hL0]; congr 1; ring
  have hu : Real.log (mrtBandUpper Q 2) ≤ 1024*L^(1/500:ℝ) := by
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log Q) hq 2
    have he : (L^(1/1000:ℝ))^2=L^(1/500:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
      norm_num
    rw [he] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤1024)
    have heq : Real.log (mrtBandUpper Q 2)=1024*(Real.log Q)^2 := by
      norm_num [mrtBandUpper]
    rw [heq]
    exact hm
  apply hu.trans
  calc
    1024*L^(1/500:ℝ) ≤ L^(249/500:ℝ)*L^(1/500:ℝ) :=
      mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hL0.le _)
    _ = Real.sqrt L := by rw [← Real.rpow_add hL0,Real.sqrt_eq_rpow]; norm_num

theorem mrt_common_final_band_from_budget :
    ∀ᶠ N : ℕ in atTop, ∀ P Q : ℝ,
      1 ≤ Real.log P → 1 ≤ Real.log Q → Real.log Q ≤ Real.sqrt (Real.log N) →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      ∃ J : ℕ, 1 ≤ J ∧
        Real.sqrt (Real.log N) < Real.log (mrtBandUpper Q (J+1)) ∧
        ∀ k ∈ ({N,2*N} : Finset ℕ),
          200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
          ∀ i ∈ Icc 1 J, mrtBandUpper Q i ≤ Real.exp (Real.sqrt (Real.log k)) := by
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [mrt_common_final_band_geometry,hlog.eventually mrt_final_band_budget_dichotomy]
    with N hgeometry hbudget
  intro P Q hP hQ hQu hsize
  exact hgeometry P Q hP hQ hQu (hbudget P Q hQ hsize)

end TwoPointCorrelations

end OAI
end U53_22

section U53_23
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma mrt_three_square_envelope (a b x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    a*x^2+b*y^2+b*z^2  ≤  (a+b)*(x+y+z)^2 := by
  have hs : x^2+y^2+z^2  ≤  (x+y+z)^2 := by
    nlinarith [mul_nonneg hx hy,mul_nonneg hx hz,mul_nonneg hy hz]
  have ht : a*x^2+b*y^2+b*z^2  ≤  (a+b)*(x^2+y^2+z^2) := by
    nlinarith [mul_nonneg hb (sq_nonneg x),mul_nonneg ha (sq_nonneg y),
      mul_nonneg ha (sq_nonneg z)]
  exact ht.trans (mul_le_mul_of_nonneg_left hs (add_nonneg ha hb))

lemma mrt_first_kernel_square_rate (A : ℕ) (hA : 500000 ≤ A) :
    ∀ᶠ H : ℝ in atTop,
      0 ≤ Real.log (Real.log H)/Real.log H ∧
      0 ≤ Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H) ∧
      Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H)  ≤
        (10*(A:ℝ))*(Real.log (Real.log H)/Real.log H) ∧
      33792*Real.exp 1*(mrtBaseResolution (minorArcFirstLower A H)
        (minorArcFirstUpper H) (1/100))⁻¹ + 2*(minorArcFirstLower A H)⁻¹ +
      1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H)
        (minorArcFirstUpper H) (1/100))⁻¹*(1+minorArcFirstUpper H/H)  ≤
        (33792*Real.exp 1+2+2048*Real.exp 2)*(Real.log (Real.log H)/Real.log H)^2 ∧
      1/H^2  ≤  (Real.log (Real.log H)/Real.log H)^2 := by
  have hp := (Real.isLittleO_pow_log_id_atTop (n:=50)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [mrt_first_kernel_error_eventually A hA,
    minor_arc_first_band_scale A 0 (by omega),
    minor_arc_first_band_density_eventually A (by omega),hp] with H hk hscale hratio hpow
  obtain ⟨hH,hLH,hLL,hP,_,_,hPQ,_,_,hQ⟩ := hscale
  have hH0 : 0<H := by linarith
  have hL0 : 0<Real.log H := by linarith
  have hL1 : 1 ≤ Real.log H := by linarith
  have hpow' : (Real.log H)^50 ≤ H := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hL0.le 50),
      abs_of_pos hH0,one_mul] using hpow
  have h100 : (Real.log H)^100 ≤ H^2 := by
    have hh := pow_le_pow_left₀ (pow_nonneg hL0.le 50) hpow' 2
    simpa only [← pow_mul] using hh
  have hinv : 1/(Real.log H)^100  ≤  (Real.log (Real.log H)/Real.log H)^2 := by
    calc
      _  ≤  1/(Real.log H)^2 := one_div_le_one_div_of_le (pow_pos hL0 2)
        (pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 100))
      _  ≤  (Real.log (Real.log H))^2/(Real.log H)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact one_le_pow₀ hLL
      _ = _ := (div_pow _ _ _).symm
  have hnorm : 0 ≤ Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  refine ⟨div_nonneg (by linarith) hL0.le,hnorm,?_,?_,?_⟩
  · convert hratio using 1
    ring
  · apply hk.trans
    simpa only [div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_left hinv
        (show 0 ≤ 33792*Real.exp 1+2+2048*Real.exp 2 by positivity)
  · exact (one_div_le_one_div_of_le (by positivity) h100).trans hinv

theorem mrt_short_mean_rate (A : ℕ) (hA : 500000 ≤ A) (C₁ C₂ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ C L₀ H₀ : ℝ, 0<C ∧ 1 ≤ L₀ ∧ 1 ≤ H₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ H : ℝ, H₀ ≤ H → ∀ M : ℝ,
      Real.sqrt ((139968/(2*Real.pi)) *
        (12*(C₁*((Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H))^2+
            Real.exp (-M)+Real.log L/L^(1/100:ℝ)) +
          33792*Real.exp 1*(mrtBaseResolution (minorArcFirstLower A H)
            (minorArcFirstUpper H) (1/100))⁻¹ + 2*(minorArcFirstLower A H)⁻¹ +
          1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H)
            (minorArcFirstUpper H) (1/100))⁻¹*(1+minorArcFirstUpper H/H)) +
          128*Real.exp 1/H^2)) +
        C₂*(Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H))  ≤
      C*(Real.log (Real.log H)/Real.log H + Real.exp (-M/2)+L^(-1/700:ℝ)) := by
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp mrt_log_error_published_rate
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.mp (mrt_first_kernel_square_rate A hA)
  let D : ℝ := 33792*Real.exp 1+2+2048*Real.exp 2
  let a : ℝ := 12*C₁*(10*(A:ℝ))^2+12*D+128*Real.exp 1
  let b : ℝ := 12*C₁
  let V : ℝ := (139968/(2*Real.pi))*(a+b)
  let C : ℝ := Real.sqrt V+C₂*(10*(A:ℝ))+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,max L₀ 1,max H₀ 1,hC,le_max_right _ _,le_max_right _ _,?_⟩
  intro L hL H hH M
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0<L := by linarith
  obtain ⟨hδ,_⟩ := hL₀ L ((le_max_left _ _).trans hL)
  obtain ⟨hr,hR,hRr,hkernel,hendpoint⟩ := hH₀ H ((le_max_left _ _).trans hH)
  let r := Real.log (Real.log H)/Real.log H
  let R := Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H)
  let e := Real.exp (-M/2)
  let s := L^(-1/700:ℝ)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hs : 0 ≤ s := Real.rpow_nonneg hL0.le _
  have hR2 : R^2 ≤ (10*(A:ℝ))^2*r^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hR hRr 2
  have he2 : Real.exp (-M)=e^2 := by
    dsimp [e]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hs2 : L^(-1/350:ℝ)=s^2 := by
    dsimp [s]
    rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
    norm_num
  rw [hs2] at hδ
  have hi : 12*(C₁*(R^2+Real.exp (-M)+Real.log L/L^(1/100:ℝ))+
        (33792*Real.exp 1*(mrtBaseResolution (minorArcFirstLower A H)
          (minorArcFirstUpper H) (1/100))⁻¹+2*(minorArcFirstLower A H)⁻¹+
        1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H)
          (minorArcFirstUpper H) (1/100))⁻¹*(1+minorArcFirstUpper H/H)))+
        128*Real.exp 1/H^2  ≤  a*r^2+b*e^2+b*s^2 := by
    have ht := mul_le_mul_of_nonneg_left hendpoint (show 0 ≤ 128*Real.exp 1 by positivity)
    have hm := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hR2 (le_refl (Real.exp (-M)))) hδ) hC₁
    rw [he2] at hm
    have hh := mul_le_mul_of_nonneg_left (add_le_add hm hkernel) (show (0:ℝ) ≤ 12 by norm_num)
    rw [he2]
    convert add_le_add hh ht using 1
    · ring
    · dsimp only [a,b,D,r]
      ring
  have hroot : Real.sqrt ((139968/(2*Real.pi))*
      (12*(C₁*(R^2+Real.exp (-M)+Real.log L/L^(1/100:ℝ))+
        (33792*Real.exp 1*(mrtBaseResolution (minorArcFirstLower A H)
          (minorArcFirstUpper H) (1/100))⁻¹+2*(minorArcFirstLower A H)⁻¹+
        1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H)
          (minorArcFirstUpper H) (1/100))⁻¹*(1+minorArcFirstUpper H/H)))+
        128*Real.exp 1/H^2))  ≤  Real.sqrt V*(r+e+s) := by
    have hsum := mrt_three_square_envelope a b r e s ha hb hr he hs
    calc
      _  ≤  Real.sqrt ((139968/(2*Real.pi))*((a+b)*(r+e+s)^2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hi.trans hsum) (by positivity))
      _ = _ := by
        rw [← mul_assoc,Real.sqrt_mul hV,Real.sqrt_sq (by positivity : 0 ≤ r+e+s)]
  change 0 ≤ r at hr
  have hlinear := mul_le_mul_of_nonneg_left hRr hC₂
  change C₂*R ≤ C₂*((10*(A:ℝ))*r) at hlinear
  have hremaining : 0 ≤ C₂*(10*(A:ℝ))*(e+s) := by positivity
  calc
    _ ≤ Real.sqrt V*(r+e+s)+C₂*R := by
      simpa only [add_assoc] using add_le_add hroot (le_refl (C₂*R))
    _ ≤ C*(r+e+s) := by
      dsimp [C]
      nlinarith

end TwoPointCorrelations

end OAI
end U53_23
