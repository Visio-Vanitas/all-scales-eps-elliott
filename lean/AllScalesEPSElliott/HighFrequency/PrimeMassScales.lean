import AllScalesEPSElliott.LiteratureInputs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Filter Real Finset

noncomputable section

/-- The scale with double logarithm equal to u. -/
def epsScale (u : ℝ) : ℝ := exp (exp u)

def logPrimeBand (a b u : ℝ) : Finset ℕ :=
  primesTo (epsScale (b*u)) \ primesTo (epsScale (a*u))

theorem mem_primesTo {p : ℕ} {x : ℝ} :
    p ∈ primesTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  rw [primesTo, Nat.mem_primesLE]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp h⟩
  · rintro ⟨hp, h⟩
    exact ⟨Nat.le_floor h, hp⟩

theorem mem_logPrimeBand {p : ℕ} {a b u : ℝ} :
    p ∈ logPrimeBand a b u ↔ p.Prime ∧ epsScale (a*u) < p ∧ (p : ℝ) ≤ epsScale (b*u) := by
  change p ∈ _ \ _ ↔ _
  rw [Finset.mem_sdiff, mem_primesTo, mem_primesTo]
  grind

theorem epsScale_mono : Monotone epsScale :=
  exp_monotone.comp exp_monotone

theorem primeMass_mono {s t : Finset ℕ} (hst : s ⊆ t) : primeMass s ≤ primeMass t :=
  sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => by positivity)

private theorem mass_at_scale (h : MertensInput) :
    ∃ M : ℝ, ∀ᶠ v : ℝ in atTop, |primeMass (primesTo (epsScale v)) - v - M| ≤ 1 := by
  obtain ⟨M, B, hB, hest⟩ := h.estimate
  refine ⟨M, ?_⟩
  filter_upwards [(tendsto_exp_atTop.comp tendsto_exp_atTop).eventually hest,
    tendsto_exp_atTop.eventually_ge_atTop B] with v hv hlarge
  change |primeMass (primesTo (epsScale v)) - log (log (epsScale v)) - M| ≤ B / log (epsScale v) at hv
  simp only [epsScale, log_exp] at hv ⊢
  exact hv.trans ((div_le_one (exp_pos _)).mpr hlarge)

theorem primeMass_logPrimeBand (h : MertensInput) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ u : ℝ in atTop, (b-a)*u - 2 ≤ primeMass (logPrimeBand a b u) := by
  obtain ⟨M, hm⟩ := mass_at_scale h
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually hm,
    (tendsto_id.const_mul_atTop (ha.trans hab)).eventually hm, eventually_ge_atTop (0 : ℝ)]
    with u hlo hhi hu
  have hsub : primesTo (epsScale (a*u)) ⊆ primesTo (epsScale (b*u)) := by
    intro p hp
    obtain ⟨hpp, hpx⟩ := mem_primesTo.mp hp
    exact mem_primesTo.mpr ⟨hpp, hpx.trans (epsScale_mono (by gcongr))⟩
  have hsum := sum_sdiff hsub (f := fun p : ℕ => (p : ℝ)⁻¹)
  change primeMass (logPrimeBand a b u) + primeMass (primesTo (epsScale (a*u))) =
    primeMass (primesTo (epsScale (b*u))) at hsum
  change |primeMass (primesTo (epsScale (a*u))) - a*u - M| ≤ 1 at hlo
  change |primeMass (primesTo (epsScale (b*u))) - b*u - M| ≤ 1 at hhi
  linarith only [hsum, (abs_le.mp hlo).2, (abs_le.mp hhi).1]

end
end AllScalesEPSElliott
