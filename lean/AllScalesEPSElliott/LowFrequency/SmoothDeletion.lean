import AllScalesEPSElliott.LiteratureInputs
import AllScalesEPSElliott.LowFrequency.TauOddPartConstant
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Filter Finset Real
noncomputable section

/-- One exceptional set is removed before splitting into individual smooth pairs. -/
def smoothExceptional (N z : ℕ) (T : ℝ) : Finset ℕ :=
  (Icc 1 N).filter fun n => T < (smoothPart z n : ℝ) ∨ T < (smoothPart z (n+1) : ℝ)

theorem global_smooth_deletion (h : SmoothNumberTailInput) :
    ∃ B > (0:ℝ), ∃ c > (0:ℝ), ∀ N z : ℕ, ∀ T : ℝ, 2 ≤ z → (z:ℝ) ≤ T → T ≤ (N:ℝ)+1 →
    ((smoothExceptional N z T).card : ℝ) ≤ B*((N:ℝ)+1)*exp (-c*log T/log z) := by
  obtain ⟨B,hB,c,hc,ht⟩ := h.estimate
  refine ⟨2*B,by positivity,c,hc,?_⟩
  intro N z T hz hT hN
  let S := (Icc 1 (N+1)).filter fun n => T < (smoothPart z n : ℝ)
  let R := (Icc 1 N).filter fun n => T < (smoothPart z (n+1) : ℝ)
  have hshift : R.card ≤ S.card := by
    apply card_le_card_of_injOn (fun n => n+1)
    · intro n hn
      obtain ⟨h,hp⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos n, Nat.add_le_add_right (mem_Icc.mp h).2 _⟩,hp⟩
    · exact fun _ _ _ _ he => Nat.add_right_cancel he
  have hsub : smoothExceptional N z T ⊆ S ∪ R := by
    intro n hn
    obtain ⟨h,h₁|h₂⟩ := mem_filter.mp hn
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,
        (mem_Icc.mp h).2.trans (Nat.le_succ _)⟩,h₁⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,h₂⟩)
  have hcard := (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left hshift _))
  have hS := ht (N+1) z T hz hT (by exact_mod_cast hN)
  change (S.card:ℝ) ≤ _ at hS
  push_cast at hS
  have hcard' : ((smoothExceptional N z T).card:ℝ) ≤ S.card + (S.card:ℝ) := by exact_mod_cast hcard
  linarith only [hS,hcard']

private theorem smoothPart_mem (w n : ℕ) : smoothPart w n ∈ (w+1).smoothNumbers := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hd
  obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (S:=n.primeFactors.filter (· ≤ w)) (fun q => q ^ n.factorization q)).mp hd
  have hpq := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mp
    (hp.dvd_of_dvd_pow hdiv)
  have he := hpq.resolve_left hp.ne_one
  have := (mem_filter.mp hq).2
  omega

private def invNat : ℕ →* ℝ where
  toFun d := (d:ℝ)⁻¹
  map_one' := by simp
  map_mul' := by intro a b; simp [mul_comm]

theorem smooth_tau_first_moment (N w : ℕ) :
    (∑ k ∈ range N, (tau (smoothPart w (k+1)) : ℝ)) ≤
      N * ∏ p ∈ Nat.primesLE w, (1-(p:ℝ)⁻¹)⁻¹ := by
  let T := (Icc 1 N).filter fun d => d ∈ (w+1).smoothNumbers
  have hpoint (k : ℕ) (hk : k ∈ range N) : tau (smoothPart w (k+1)) ≤ (T.filter (· ∣ k+1)).card := by
    apply card_le_card
    intro d hd
    obtain ⟨hds,hs⟩ := Nat.mem_divisors.mp hd
    have hsn : smoothPart w (k+1) ∣ k+1 := ⟨_, (smooth_rough_product (Nat.succ_ne_zero k)).symm⟩
    have hdn := hds.trans hsn
    have hle := Nat.le_of_dvd (Nat.succ_pos k) hdn
    have hdpos := Nat.pos_of_dvd_of_pos hdn (Nat.succ_pos k)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos,by have := mem_range.mp hk; omega⟩,
      Nat.mem_smoothNumbers_of_dvd (smoothPart_mem ..) hds⟩,hdn⟩
  have hcount : (∑ k ∈ range N, (T.filter (· ∣ k+1)).card) = ∑ d ∈ T, N/d := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter, Nat.card_multiples]
  have hraw := (sum_le_sum hpoint).trans_eq hcount
  have hcast : (∑ k ∈ range N, (tau (smoothPart w (k+1)) : ℝ)) ≤ ∑ d ∈ T, (↑(N/d):ℝ) := by exact_mod_cast hraw
  apply hcast.trans
  have hterm (d : ℕ) (_ : d ∈ T) : (↑(N/d):ℝ) ≤ (N:ℝ) * (d:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact Nat.cast_div_le
  apply (sum_le_sum hterm).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hseries := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=invNat) (fun {p} hp => by
      change ‖(p:ℝ)⁻¹‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (w+1)).2
  have hle := hseries.summable.sum_le_tsum (T.subtype (· ∈ (w+1).smoothNumbers))
    (fun (m : (w+1).smoothNumbers) _ => (show 0 ≤ (m.val:ℝ)⁻¹ by positivity))
  change _ ≤ ∑' (m : (w+1).smoothNumbers), invNat m at hle
  rw [hseries.tsum_eq] at hle
  change _ ≤ ∏ p ∈ (w+1).primesBelow, (1-invNat p)⁻¹
  apply le_trans _ hle
  exact le_of_eq (sum_subtype_of_mem (fun d : ℕ => (d:ℝ)⁻¹)
    (fun d (hd : d ∈ T) => (mem_filter.mp hd).2)).symm

/-- Finite reciprocal Euler product with its Mertens order of growth. -/
theorem smooth_euler_product_le (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ w : ℕ in atTop,
      (∏ p ∈ Nat.primesLE w, (1-(p:ℝ)⁻¹)⁻¹) ≤ C*log w := by
  let S := ∑' n : ℕ, ((n:ℝ)^2)⁻¹
  have hS := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  obtain ⟨M, B, hB, hest⟩ := hM.estimate
  refine ⟨exp (M+B+2*S), exp_pos _, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hest,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ)]
    with w hw hlog
  change |primeMass (primesTo w) - log (log w) - M| ≤ B/log w at hw
  change (1:ℝ) ≤ log w at hlog
  have hsum : primeMass (Nat.primesLE w) ≤ log (log w) + M + B := by
    simp only [primesTo, Nat.floor_natCast] at hw
    have hB' := div_le_self hB.le hlog
    linarith only [(abs_le.mp hw).2, hB']
  have hfactor (p : ℕ) (hp : p ∈ Nat.primesLE w) :
      log (1 - (p:ℝ)⁻¹)⁻¹ ≤ (p:ℝ)⁻¹+2*((p:ℝ)^2)⁻¹ := by
    have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hpos : 0 < (p:ℝ) := by linarith
    have hpos' : 0 < 1 - (p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    apply (log_le_sub_one_of_pos (inv_pos.mpr hpos')).trans
    have hpm : 0 < (p:ℝ)-1 := by linarith
    rw [show (1 - (p:ℝ)⁻¹)⁻¹ - 1 = 1/((p:ℝ)-1) by field_simp; ring]
    rw [div_le_iff₀ hpm]
    field_simp
    nlinarith only [hp']
  have hpos (p : ℕ) (hp : p ∈ Nat.primesLE w) : 0 < (1 - (p:ℝ)⁻¹)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp)))
  have hprod := prod_pos hpos
  rw [← exp_log hprod, ← exp_log (by linarith : 0 < log w), ← exp_add, exp_le_exp, log_prod (fun p hp => (hpos p hp).ne')]
  have h := sum_le_sum hfactor
  rw [sum_add_distrib, ← mul_sum] at h
  change _ ≤ primeMass (Nat.primesLE w) + _ at h
  have ht : (∑ p ∈ Nat.primesLE w, ((p:ℝ)^2)⁻¹) ≤ S := hS.sum_le_tsum _ (fun _ _ => by positivity)
  linarith only [h,hsum,ht]

/-- Markov truncation for the divisor count of the smooth part. -/
theorem smooth_tau_truncation (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ w : ℕ in atTop, ∀ (N : ℕ) (T : ℝ), 0 < T →
      (((range N).filter (fun k => T < (tau (smoothPart w (k+1)):ℝ))).card:ℝ) ≤
        C * N * log w / T := by
  obtain ⟨C,hC,hw⟩ := smooth_euler_product_le hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hw] with w hw N T hT
  let s := (range N).filter (fun k => T < (tau (smoothPart w (k+1)):ℝ))
  rw [le_div_iff₀ hT]
  have h₁ : (∑ _k ∈ s, T) ≤ ∑ k ∈ s, (tau (smoothPart w (k+1)):ℝ) :=
    sum_le_sum fun _ hk => (mem_filter.mp hk).2.le
  have h₂ := sum_le_sum_of_subset_of_nonneg (filter_subset (fun k => T < (tau (smoothPart w (k+1)):ℝ)) (range N))
    (f:=fun k => (tau (smoothPart w (k+1)):ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
  have hall := h₁.trans (h₂.trans ((smooth_tau_first_moment N w).trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg N))))
  simpa only [s, sum_const, nsmul_eq_mul, mul_left_comm, mul_assoc] using hall

end
end AllScalesEPSElliott
