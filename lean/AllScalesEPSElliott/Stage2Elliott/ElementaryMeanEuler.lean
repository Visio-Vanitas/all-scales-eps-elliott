import AllScalesEPSElliott.HighFrequency.PrimeMassScales
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real Filter Finset
noncomputable section

theorem mertens_upper_all (h : MertensInput) :
    ∃ K : ℝ, ∀ X : ℝ, 2 ≤ X → primeMass (primesTo X) ≤ log (log X) + K := by
  obtain ⟨M,B,hB,hest⟩ := h.estimate
  obtain ⟨T,hT⟩ := eventually_atTop.mp hest
  refine ⟨max (M+B/log 2) (primeMass (primesTo T)-log (log 2)),?_⟩
  intro X hX
  have hlog : log 2 ≤ log X := log_le_log (by norm_num) hX
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  by_cases he : T ≤ X
  · have hle := (abs_le.mp (hT X he)).2
    have hdiv := div_le_div_of_nonneg_left hB.le h₂ hlog
    linarith only [hle,hdiv,le_max_left (M+B/log 2) (primeMass (primesTo T)-log (log 2))]
  · have hle := primeMass_mono (Nat.primesLE_mono (Nat.floor_mono (le_of_not_ge he)))
    change primeMass (primesTo X) ≤ primeMass (primesTo T) at hle
    have hl₂ := log_le_log h₂ hlog
    linarith only [hle,hl₂,le_max_right (M+B/log 2) (primeMass (primesTo T)-log (log 2))]

private def harmonicTerm (g : ℕ → ℝ) (n : ℕ) := g n / n

private theorem primeSeries (g : ℕ → ℝ) (hg : ∀ n, 0 < n → g n ∈ Set.Icc 0 1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖harmonicTerm g (p^k)‖ ≤ (p:ℝ)⁻¹ ^ k := by
  have h : 0 ≤ g (p^k) := (hg _ (pow_pos hp.pos _)).1
  rw [harmonicTerm,Real.norm_eq_abs,abs_of_nonneg (div_nonneg h (Nat.cast_nonneg _)),
    div_eq_mul_inv,Nat.cast_pow,inv_pow]
  exact mul_le_of_le_one_left (by positivity) (hg _ (pow_pos hp.pos _)).2

private theorem localEuler_bound (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg : ∀ n, 0 < n → g n ∈ Set.Icc 0 1) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, harmonicTerm g (p^k)) ≤ exp (g p/p + 2*((p:ℝ)^2)⁻¹) := by
  let r := (p:ℝ)⁻¹
  have hrlt : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hrhalf : r ≤ 1/2 := by
    simpa only [r,one_div] using inv_anti₀ (by norm_num : 0 < (2:ℝ)) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hgeom := hasSum_geometric_of_lt_one hr0 hrlt
  have hsum := hgeom.summable.of_norm_bounded (primeSeries g hg hp)
  have htail : (∑' k : ℕ, harmonicTerm g (p^(k+2))) ≤ (1-r)⁻¹*r^2 := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded (hgeom.mul_right (r^2))
    intro k
    simpa only [pow_add,r] using primeSeries g hg hp (k+2)
  have hinv : (1-r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sub_pos.mpr hrlt) (by norm_num)]
    linarith only [hrhalf]
  rw [← hsum.sum_add_tsum_nat_add 2]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one]
  change g 1/(1:ℕ) + g p/p + _ ≤ _
  rw [hg1,Nat.cast_one,div_one]
  apply le_trans _ (Real.add_one_le_exp _)
  have h := htail.trans (mul_le_mul_of_nonneg_right hinv (sq_nonneg r))
  dsimp [r] at h
  rw [inv_pow] at h
  linarith only [h]

/-- A finite Euler product bounds the harmonic mean, keeping the exact prime defect. -/
theorem elementary_harmonic_moment (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ (g : ℕ → ℝ), g 1 = 1 →
    (∀ n, 0 < n → g n ∈ Set.Icc 0 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a*g b) →
    ∀ X : ℝ, 2 ≤ X → (∑ n ∈ Icc 1 ⌊X⌋₊, g n/n) ≤
      C*log X * exp (-(∑ p ∈ primesTo X, (1-g p)/p)) := by
  obtain ⟨K,hK⟩ := mertens_upper_all hM
  let V := ∑' n : ℕ, ((n:ℝ)^2)⁻¹
  have hV := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  refine ⟨exp (K+2*V),exp_pos _,?_⟩
  intro g hg1 hg hm X hX
  let N := ⌊X⌋₊
  have hmul {m n : ℕ} (hh : m.Coprime n) :
      harmonicTerm g (m*n) = harmonicTerm g m * harmonicTerm g n := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [harmonicTerm]
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [harmonicTerm]
    simp [harmonicTerm,hm _ _ hmpos hnpos hh,div_mul_div_comm]
  have hseries := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=harmonicTerm g) (by simp [harmonicTerm,hg1]) (fun {m n} hh => hmul hh)
    (fun {p} hp => (summable_geometric_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))).of_norm_bounded
      (fun k => (norm_norm _).trans_le (primeSeries g hg hp k))) (N+1)
  let S := Icc 1 N
  have smooth (n : ℕ) (hn : n ∈ S) : n ∈ (N+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hn).1 (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  have hsum := hseries.2.summable.sum_le_tsum (S.subtype (· ∈ (N+1).smoothNumbers))
    (fun i _ => div_nonneg (hg _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers i.2))).1
      (Nat.cast_nonneg i.val))
  change _ ≤ ∑' i : (N+1).smoothNumbers, harmonicTerm g i at hsum
  rw [hseries.2.tsum_eq] at hsum
  change _ ≤ ∏ p ∈ primesTo X, ∑' k : ℕ, harmonicTerm g (p^k) at hsum
  refine le_trans ?_ (hsum.trans ?_)
  · exact le_of_eq (sum_subtype_of_mem (harmonicTerm g) smooth).symm
  calc
    _ ≤ ∏ p ∈ primesTo X, exp (g p/p+2*((p:ℝ)^2)⁻¹) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hpp := Nat.prime_of_mem_primesLE hp
        exact tsum_nonneg fun k => div_nonneg (hg _ (pow_pos hpp.pos _)).1 (Nat.cast_nonneg _)
      · intro p hp
        exact localEuler_bound g hg1 hg (Nat.prime_of_mem_primesLE hp)
    _ = exp (∑ p ∈ primesTo X, (g p/p+2*((p:ℝ)^2)⁻¹)) := (exp_sum ..).symm
    _ ≤ _ := by
      have hmert := hK X hX
      have hv : (∑ p ∈ primesTo X, ((p:ℝ)^2)⁻¹) ≤ V := hV.sum_le_tsum _ (fun _ _ => by positivity)
      have hId : (∑ p ∈ primesTo X, g p/p) + (∑ p ∈ primesTo X, (1-g p)/p) =
          primeMass (primesTo X) := by
        rw [← sum_add_distrib,primeMass]
        apply sum_congr rfl
        intro p _
        ring
      conv_rhs => rw [← exp_log (log_pos (show 1 < X by linarith))]
      rw [← exp_add,← exp_add,exp_le_exp,sum_add_distrib,← mul_sum]
      linarith only [hv,hmert,hId]

end
end AllScalesEPSElliott
