import Conjectures.Erdos.EpsOai007TruncatedSiteWeight

namespace EpsOai007Trace

open Finset

def progressionCount (N m r : ℕ) : ℕ := (N + m - 1 - r) / m

theorem lt_progressionCount_iff {N m r x : ℕ} (hm : 0 < m) (_hr : r < m) :
    x < progressionCount N m r ↔ r + m * x < N := by
  rw [progressionCount, Nat.lt_div_iff_mul_lt hm, Nat.mul_comm x m]
  omega

theorem le_progressionCount {N m r : ℕ} (hr : r < m) :
    N / m ≤ progressionCount N m r :=
  Nat.div_le_div_right (by omega)

theorem sum_progressions {R : Type*} [AddCommMonoid R] {N m : ℕ} (hm : 0 < m)
    (f : ℕ → R) :
    (∑ t ∈ range N, f t) =
      ∑ r ∈ range m, ∑ x ∈ range (progressionCount N m r), f (r + m * x) := by
  classical
  rw [Finset.sum_sigma' (range m) (fun r => range (progressionCount N m r)) (fun r x => f (r + m * x))]
  refine Finset.sum_bij' (fun t _ => ⟨t % m, t / m⟩) (fun p _ => p.1 + m * p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hmod := Nat.mod_lt t hm
    refine mem_sigma.mpr ⟨mem_range.mpr hmod, mem_range.mpr ?_⟩
    apply (lt_progressionCount_iff hm hmod).mpr
    rw [Nat.mod_add_div]
    exact mem_range.mp ht
  · intro p hp
    obtain ⟨hr, hx⟩ := mem_sigma.mp hp
    exact mem_range.mpr ((lt_progressionCount_iff hm (mem_range.mp hr)).mp (mem_range.mp hx))
  · intro t _
    exact Nat.mod_add_div t m
  · rintro ⟨r, x⟩ hp
    have hr : r < m := mem_range.mp (mem_sigma.mp hp).1
    simp [Nat.add_mul_div_left _ _ hm, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]
  · intro t _
    rw [Nat.mod_add_div]

theorem sum_progressionCount {N m : ℕ} (hm : 0 < m) :
    ∑ r ∈ range m, progressionCount N m r = N := by
  simpa using (sum_progressions (N := N) hm (fun _ => (1 : ℕ))).symm

theorem abs_originAverage_le {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (f : ℕ → ℝ) (B : ℝ)
    (h : ∀ r ∈ range m, |∑ x ∈ range (progressionCount N m r), f (r + m * x)| ≤
      (progressionCount N m r : ℝ) * B) :
    |∑ t ∈ range N, (N : ℝ)⁻¹ * f t| ≤ B := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← mul_sum, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), sum_progressions hm]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ r ∈ range m, |∑ x ∈ range (progressionCount N m r), f (r + m * x)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ r ∈ range m, (progressionCount N m r : ℝ) * B :=
      mul_le_mul_of_nonneg_left (sum_le_sum h) (inv_nonneg.mpr hpos.le)
    _ = B := by
      rw [← sum_mul, ← Nat.cast_sum, sum_progressionCount hm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem exists_scaled_origin {h m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime h m) (offset : ℤ) :
    ∃ a : ℕ, Int.ModEq (m : ℤ) ((h : ℤ) * (a : ℤ)) offset := by
  obtain ⟨u, v, huv⟩ := hcop.isCoprime
  let s := u * offset
  let a := (Int.emod s (m : ℤ)).toNat
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha : (a : ℤ) = Int.emod s (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm')
  have hav : Int.ModEq (m : ℤ) (a : ℤ) s := ha ▸ Int.mod_modEq s (m : ℤ)
  refine ⟨a, (hav.mul_left (h : ℤ)).trans (Int.modEq_iff_dvd.mpr ?_)⟩
  refine ⟨v * offset, ?_⟩
  change offset - (h : ℤ) * (u * offset) = (m : ℤ) * (v * offset)
  linear_combination -offset * huv

theorem dvd_scaled_iff {p h m : ℕ} (hd : p ∣ m) (hc : Nat.Coprime p h) {a b : ℤ}
    (hab : Int.ModEq (m : ℤ) a ((h : ℤ) * b)) : (p : ℤ) ∣ a ↔ (p : ℤ) ∣ b := by
  have hmod := hab.of_dvd (Int.natCast_dvd_natCast.mpr hd)
  exact hmod.dvd_iff.trans ⟨hc.isCoprime.dvd_of_dvd_mul_left, fun hb => dvd_mul_of_dvd_right hb _⟩

end EpsOai007Trace
