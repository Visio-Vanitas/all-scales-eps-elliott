import AllScalesEPSElliott.LiteratureInputs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Real
noncomputable section

theorem norm_archPhase (t : ℝ) (p : ℕ) : ‖archPhase t p‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_twistedChar_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :
    ‖twistedChar χ t p‖ ≤ 1 := by
  simpa [twistedChar, norm_mul, norm_archPhase] using χ.norm_le_one (p : ZMod q)

private theorem restrict_distance (f g : ℕ → ℂ) {X : ℝ} {s : Finset ℕ}
    (hs : s ⊆ primesTo X) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (hg : ∀ p, ‖g p‖ ≤ 1) :
    (∑ p ∈ s, (1 - (f p * star (g p)).re) / p) ≤ squaredDistance f g X := by
  apply sum_le_sum_of_subset_of_nonneg hs
  intro p hp _
  have hp' := Nat.prime_of_mem_primesLE hp
  have h := (Complex.re_le_norm (f p * star (g p))).trans <| (norm_mul_le ..).trans
    (mul_le_mul (hf p hp') (by simpa using hg p) (norm_nonneg _) zero_le_one)
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem distance_ge_mass_sub_norm (f g : ℕ → ℂ) {X : ℝ} {s : Finset ℕ}
    (hs : s ⊆ primesTo X) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (hg : ∀ p, ‖g p‖ ≤ 1) {c : ℂ} (hc : ‖c‖ = 1) (hconst : ∀ p ∈ s, f p = c) :
    primeMass s - ‖∑ p ∈ s, g p / (p : ℂ)‖ ≤ squaredDistance f g X := by
  apply le_trans _ (restrict_distance f g hs hf hg)
  have hterm (p : ℕ) (hp : p ∈ s) :
      (1 - (f p * star (g p)).re) / p =
        (p : ℝ)⁻¹ - (c * star (g p / (p : ℂ))).re := by
    rw [hconst p hp, sub_div, one_div]
    congr 1
    rw [Complex.star_def, map_div₀, Complex.conj_natCast, mul_div_assoc', Complex.div_natCast_re]
  rw [sum_congr rfl hterm, sum_sub_distrib, primeMass]
  apply sub_le_sub_left
  rw [← Complex.re_sum, ← mul_sum]
  have h := Complex.re_le_norm (c * ∑ p ∈ s, star (g p / (p : ℂ)))
  rw [← star_sum] at h ⊢
  rwa [norm_mul, norm_star, hc, one_mul] at h

theorem principal_twist_above {q p : ℕ} (hq : 0 < q) (hp : p.Prime) (hpq : q < p) (t : ℝ) :
    twistedChar (1 : DirichletCharacter ℂ q) t p = archPhase t p := by
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hpq)
  rw [twistedChar, MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr hcop), one_mul]

theorem small_twist_loss {α t : ℝ} {p : ℕ} (hα : |α| ≤ 1/2)
    (herr : |t * log p| ≤ α^2) :
    7 * α^2 ≤ 1 - (additiveChar α 1 * star (archPhase t p)).re := by
  have hangle : |2 * π * α| ≤ π := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    nlinarith only [mul_le_mul_of_nonneg_left hα (show 0 ≤ 2*π by positivity)]
  have hcos := Real.cos_le_one_sub_mul_cos_sq hangle
  have hid : 2 / π^2 * (2*π*α)^2 = 8*α^2 := by field_simp; ring
  rw [hid] at hcos
  have hdiff := Real.abs_cos_sub_cos_le (2*π*α - t*log p) (2*π*α)
  rw [sub_sub_cancel_left, abs_neg] at hdiff
  have heq : additiveChar α 1 * star (archPhase t p) =
      Complex.exp (((2*π*α - t*log p : ℝ) : ℂ) * Complex.I) := by
    simp only [additiveChar, archPhase, Int.cast_one, mul_one, Complex.star_def,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
      Complex.ofReal_sub]
    congr 1
    ring
  rw [heq, Complex.exp_ofReal_mul_I_re]
  linarith only [hcos, (le_abs_self _).trans hdiff, herr]

theorem distance_ge_small_mass (f : ℕ → ℂ) {X α t : ℝ} {s : Finset ℕ} {q : ℕ}
    (hq : 0 < q) (hs : s ⊆ primesTo X) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (hα : |α| ≤ 1/2) (hband : ∀ p ∈ s, q < p ∧ f p = additiveChar α 1 ∧
      |t * log p| ≤ α^2) :
    7 * α^2 * primeMass s ≤ squaredDistance f (twistedChar (1 : DirichletCharacter ℂ q) t) X := by
  let : NeZero q := ⟨hq.ne'⟩
  apply le_trans _ (restrict_distance _ _ hs hf (norm_twistedChar_le _ _))
  rw [primeMass, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpq, hphase, herr⟩ := hband p hp
  rw [hphase, principal_twist_above hq (Nat.prime_of_mem_primesLE (hs hp)) hpq t, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (small_twist_loss hα herr) (Nat.cast_nonneg _)

end
end AllScalesEPSElliott
