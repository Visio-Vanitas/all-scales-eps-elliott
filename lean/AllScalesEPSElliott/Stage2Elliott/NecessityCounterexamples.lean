import AllScalesEPSElliott.LiteratureInputs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset

noncomputable section

/-- Complete two-point autocorrelation of the quadratic character modulo an odd prime. -/
theorem legendre_complete_shifted_sum_neg_one {r : ℕ} [Fact r.Prime] (hr : r ≠ 2) (h : ℤ) :
    ∑ a : ZMod r, quadraticChar (ZMod r) a * quadraticChar (ZMod r) (a + h) =
      if (r : ℤ) ∣ h then (r : ℤ) - 1 else -1 := by
  classical
  let χ := quadraticChar (ZMod r)
  change (∑ a, χ a * χ (a + h)) = _
  by_cases hz : (h : ZMod r) = 0
  · rw [ite_eq_left ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz), hz]
    have hv (a : ZMod r) : χ a * χ (a + 0) = 1 - (if a = 0 then 1 else 0) := by
      by_cases ha : a = 0
      · simp [ha, χ]
      · simpa [ha, ← pow_two, χ] using quadraticChar_sq_one ha
    simp_rw [hv]
    simp [sum_sub_distrib, ZMod.card]
  · rw [ite_eq_right (fun hd => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd))]
    let e := ((Equiv.inv (ZMod r)).trans (Equiv.mulRight₀ (h : ZMod r) hz)).trans
      (Equiv.addRight (1 : ZMod r))
    have hv (a : ZMod r) :
        χ (e a) = χ a * χ (a + h) + (if a = 0 then 1 else 0) := by
      change χ (a⁻¹ * h + 1) = _
      by_cases ha : a = 0
      · simp [ha, χ]
      rw [ite_eq_right ha, add_zero, show a⁻¹ * h + 1 = a⁻¹ ^ 2 * (a * (a+h)) by
        field_simp; ring, map_mul, map_mul, quadraticChar_sq_one' (inv_ne_zero ha), one_mul]
    have hs := e.sum_comp χ
    simp only [hv, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at hs
    have hc : ∑ a, χ a = 0 := quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n])
    omega

/-- One zero-amplitude band annihilates every full tuple product passing through it. -/
theorem dead_band_kills_all_band_mass {J : ℕ} (P : Fin J → Finset ℕ)
    (f g : ℕ → ℂ) (i : Fin J) (hz : ∀ p ∈ P i, f p = 0) :
    let V (j : Fin J) := ∑ p ∈ P j, ‖f p * g p‖ / (p : ℝ)
    V i = 0 ∧ ∏ j, V j = 0 := by
  intro V
  have hi : V i = 0 := sum_eq_zero (fun p hp => by simp [hz p hp])
  exact ⟨hi, prod_eq_zero (mem_univ i) hi⟩

/-- Each departure is divisible by its tuple label. The first and last labels coincide,
although the middle label omits 11 and consecutive labels differ. -/
theorem p_div_h_path_return_counterexample :
    let h : ℕ := 11
    let n : ℕ := 220
    let n₁ := n + h * 11
    let n₂ := n₁ + h * 31
    11 ∣ h ∧ n₁ = 341 ∧ n₂ = 682 ∧ 0 < n ∧ 0 < n₁ ∧ 0 < n₂ ∧
      11 ∣ n ∧ 31 ∣ n₁ ∧ 11 ∣ n₂ ∧ ¬ 11 ∣ (31 : ℕ) ∧
      ∀ G : Stage2Graph.Data, ¬ G.forwardProhibited
        [(true,11,1),(true,31,1),(true,11,1)] := by
  dsimp
  refine ⟨by decide, rfl, rfl, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  intro G hword
  obtain ⟨_,_,_,_,u,v,hu,hv,p,hp,habs,_⟩ := hword
  have hfirst : u = (true,11,1) := (Option.some.inj hu).symm
  have hlast : v = (true,11,1) := (Option.some.inj hv).symm
  subst u
  subst v
  exact habs (Nat.dvd_of_mem_primeFactors hp)

private theorem one_class_card (m l : ℕ) (hl : 0 < l) :
    ((Icc 1 (m*l)).filter (fun n => n ≡ 1 [MOD l])).card = m := by
  classical
  have he : (Icc 1 (m*l)).filter (fun n => n ≡ 1 [MOD l]) =
      (range m).image (fun k => 1+l*k) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨hn, hb⟩, hc⟩
      obtain ⟨k, rfl⟩ := (Nat.modEq_iff_exists_eq_add hn).mp hc.symm
      refine ⟨k, ?_, rfl⟩
      by_contra! hh
      have hh' := Nat.mul_le_mul_left l hh
      rw [Nat.mul_comm m l] at hb
      omega
    · rintro ⟨k, hk, rfl⟩
      have hlt := Nat.mul_lt_mul_of_pos_left hk hl
      rw [Nat.mul_comm m l]
      exact ⟨⟨by omega, by omega⟩, (Nat.modEq_iff_exists_eq_add (by omega)).mpr
        ⟨k, rfl⟩ |>.symm⟩
  rw [he, card_image_of_injective, card_range]
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_left hl (Nat.add_left_cancel hab)

/-- On the class 1 modulo a primorial every value is one, even when all the primes in
the primorial contribute their full reciprocal to the defect. -/
theorem primorial_no_loss_ap_counterexample (y : ℝ) (m : ℕ) (hm : 0 < m) :
    let P := primesTo y
    let l := ∏ p ∈ P, p
    let X := m*l
    let g (n : ℕ) : ℝ := if n.Coprime l then 1 else 0
    (∀ a b, g (a*b) = g a*g b) ∧
    ((l : ℝ)/X * ∑ n ∈ Icc 1 X, (if n ≡ 1 [MOD l] then g n else 0)) = 1 ∧
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ primesTo X, (1 - g p) / (p : ℝ) := by
  classical
  intro P l X g
  have hl : 0 < l := Finset.prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos
  have hd (p : ℕ) (hp : p ∈ P) : p ∣ l := dvd_prod_of_mem id hp
  have hg (n : ℕ) (hn : n ≡ 1 [MOD l]) : g n = 1 := by
    have hn' : n * 1 ≡ 1 [MOD l] := by simpa using hn
    exact ite_eq_left (Nat.coprime_of_mul_modEq_one 1 hn')
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    change (if (a*b).Coprime l then (1:ℝ) else 0) = _
    dsimp only [g]
    simp only [Nat.coprime_mul_iff_left]
    split_ifs <;> simp_all
  · rw [← sum_filter]
    rw [sum_congr rfl (fun n hn => hg n (mem_filter.mp hn).2)]
    simp only [sum_const, nsmul_eq_mul, mul_one, one_class_card m l hl, X, Nat.cast_mul]
    field_simp
  · have hsub : P ⊆ primesTo X := by
      intro p hp
      have hpX := (Nat.le_of_dvd hl (hd p hp)).trans (Nat.le_mul_of_pos_left l hm)
      simpa [primesTo] using Nat.mem_primesLE.mpr ⟨hpX, (Nat.mem_primesLE.mp hp).2⟩
    calc
      _ = ∑ p ∈ P, (1 - g p) / (p : ℝ) := by
        apply sum_congr rfl
        intro p hp
        have hnc := (Nat.mem_primesLE.mp hp).2.coprime_iff_not_dvd.not.mpr
          (not_not.mpr (hd p hp))
        simp [g, hnc, one_div]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by
        apply div_nonneg _ (Nat.cast_nonneg p)
        change 0 ≤ 1 - (if p.Coprime l then (1:ℝ) else 0)
        split <;> norm_num)

end
end AllScalesEPSElliott
