import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic
import Conjectures.Erdos.EpsMrtShortExponential.P031
import Conjectures.Erdos.EpsMrtShortExponential.P033
import Conjectures.Erdos.EpsMrtShortExponential.P036
import Conjectures.Erdos.EpsMrtShortExponential.P039
import Conjectures.Erdos.EpsMrtShortExponential.P042
import Conjectures.Erdos.EpsMrtShortExponential.P043

section U44_0
namespace OAI

namespace TwoPointCorrelations

open Complex Metric Set Filter
open scoped Topology

noncomputable def mrtZetaPoleCorrection (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹

lemma mrt_zeta_pole_correction_continuousAt {s : ℂ}
    (hs : s ≠ 1) (hr : 1 ≤ s.re) :
    ContinuousAt mrtZetaPoleCorrection s := by
  have hd := (analyticOn_riemannZeta s hs).deriv.continuousAt
  have hz := (differentiableAt_riemannZeta hs).continuousAt
  exact (hd.neg.div hz (riemannZeta_ne_zero_of_one_le_re hr)).sub
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs))

theorem mrt_zeta_pole_correction_bounded (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖s‖ ≤ B → s ≠ 1 →
      ‖mrtZetaPoleCorrection s‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := Erdos970.riemannZetaLogDerivResidueBigO.bound
  have he : ∀ᶠ s : ℂ in 𝓝[({1}ᶜ)] 1, ‖mrtZetaPoleCorrection s‖ ≤ C₀ := by
    filter_upwards [hC₀] with s hs
    simpa only [mrtZetaPoleCorrection, Pi.sub_apply, Pi.neg_apply, Pi.div_apply,
      Pi.one_apply, norm_one, mul_one] using hs
  obtain ⟨r, hr, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  let K : Set ℂ := closedBall 0 B ∩ {s : ℂ | 1 ≤ s.re}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) B).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hA : IsCompact (K \ ball (1 : ℂ) r) := hK.diff isOpen_ball
  have hcont : ContinuousOn mrtZetaPoleCorrection (K \ ball (1 : ℂ) r) := by
    intro s hs
    have hn : s ≠ 1 := by
      intro heq
      apply hs.2
      rw [heq]
      exact mem_ball_self hr
    exact (mrt_zeta_pole_correction_continuousAt hn hs.1.2).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := hA.exists_bound_of_continuousOn hcont
  refine ⟨max 0 (max C₀ C₁), le_max_left _ _, ?_⟩
  intro s hs hn hs1
  by_cases hsr : s ∈ ball (1 : ℂ) r
  · exact (hlocal ⟨hsr, hs1⟩).trans ((le_max_left C₀ C₁).trans (le_max_right _ _))
  · have hm : s ∈ K \ ball (1 : ℂ) r := by
      exact ⟨⟨by simpa only [mem_closedBall, dist_zero_right] using hn, hs⟩, hsr⟩
    exact (hC₁ s hm).trans ((le_max_right C₀ C₁).trans (le_max_right _ _))

lemma mrt_zeta_neg_logderiv_bounded (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖s‖ ≤ B → s ≠ 1 →
      (-deriv riemannZeta s / riemannZeta s).re ≤ C + ‖(s - 1)⁻¹‖ := by
  obtain ⟨C, hC, hb⟩ := mrt_zeta_pole_correction_bounded B
  refine ⟨C, hC, ?_⟩
  intro s hs hn hs1
  have h := (Complex.abs_re_le_norm _).trans (hb s hs hn hs1)
  have hi := (le_abs_self ((s - 1)⁻¹).re).trans (Complex.abs_re_le_norm _)
  have hc := (le_abs_self (mrtZetaPoleCorrection s).re).trans h
  dsimp only [mrtZetaPoleCorrection] at hc
  rw [Complex.sub_re] at hc
  linarith

end TwoPointCorrelations

end OAI
end U44_0

section U44_1
namespace OAI

namespace TwoPointCorrelations

lemma minor_arc_short_rational_approximation (α : ℝ) (H : ℕ) (W : ℝ)
    (hW : 0 < W) (hWH : W ≤ H) :
    ∃ (r : ℤ) (q : ℕ), 0 < q ∧ (q : ℝ) ≤ (H : ℝ) / W ∧
      IsCoprime (q : ℤ) r ∧
      |α - (r : ℝ) / q| ≤ W / ((H : ℝ) * q) ∧
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  let Q : ℕ := ⌊(H : ℝ) / W⌋₊
  have hQ : 0 < Q := Nat.floor_pos.mpr ((le_div_iff₀ hW).mpr (by simpa using hWH))
  obtain ⟨r, q, hq, hqQ, hcop, happ, hsquare⟩ := minor_arc_rational_approximation α Q hQ
  have hcut : (q : ℝ) ≤ (H : ℝ) / W :=
    (by exact_mod_cast hqQ : (q : ℝ) ≤ Q).trans (Nat.floor_le (by positivity))
  have hH : (0 : ℝ) < H := hW.trans_le hWH
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hQlarge : (H : ℝ) ≤ ((Q : ℝ) + 1) * W :=
    (div_le_iff₀ hW).mp (Nat.lt_floor_add_one ((H : ℝ) / W)).le
  refine ⟨r, q, hq, hcut, hcop, happ.trans ?_, hsquare⟩
  apply (div_le_div_iff₀ (mul_pos hQ0 hq0) (mul_pos hH hq0)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hQlarge hq0.le]

end TwoPointCorrelations

end OAI
end U44_1

section U44_2
namespace OAI

namespace TwoPointCorrelations

open Filter

noncomputable def minorArcFirstLower (A : ℕ) (H : ℝ) : ℝ := (Real.log H) ^ (5 * A)

noncomputable def minorArcFirstUpper (H : ℝ) : ℝ := H / (Real.log H) ^ 15

lemma minor_arc_first_lower_log (A : ℕ) (H : ℝ) :
    Real.log (minorArcFirstLower A H) = 5 * (A : ℝ) * Real.log (Real.log H) := by
  simp only [minorArcFirstLower, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]

lemma minor_arc_first_band_budget (A : ℕ) (hA : 500000 ≤ A) (H : ℝ)
    (hloglog : 1 ≤ Real.log (Real.log H)) (hQ : 1 < minorArcFirstUpper H)
    (hQH : minorArcFirstUpper H ≤ H) :
    8192 * (Real.log (Real.log (minorArcFirstUpper H)) + 1) ≤
      (1 / 100 : ℝ) * Real.log (minorArcFirstLower A H) := by
  have hmono := Real.log_le_log (Real.log_pos hQ)
    (Real.log_le_log (by linarith : 0 < minorArcFirstUpper H) hQH)
  have hA' : (500000 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hA' (by linarith : 0 ≤ Real.log (Real.log H))
  rw [minor_arc_first_lower_log]
  nlinarith

lemma minor_arc_first_band_density (A : ℕ) (H : ℝ)
    (hL : 0 < Real.log H) (hLL : 0 ≤ Real.log (Real.log H))
    (hQ : Real.log H / 2 ≤ Real.log (minorArcFirstUpper H)) :
    Real.log (minorArcFirstLower A H) / Real.log (minorArcFirstUpper H) ≤
      10 * (A : ℝ) * Real.log (Real.log H) / Real.log H := by
  rw [minor_arc_first_lower_log]
  calc
    _ ≤ (5 * (A : ℝ) * Real.log (Real.log H)) / (Real.log H / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hQ
    _ = _ := by ring

theorem minor_arc_first_band_scale (A R₀ : ℕ) (hA : 2 ≤ A) :
    ∀ᶠ H : ℝ in atTop, 4 ≤ H ∧ 2 ≤ Real.log H ∧ 1 ≤ Real.log (Real.log H) ∧
      4 ≤ minorArcFirstLower A H ∧ 2 * (R₀ : ℝ) ≤ minorArcFirstLower A H ∧
      2 * (Real.log H) ^ 5 ≤ minorArcFirstLower A H ∧
      minorArcFirstLower A H ≤ minorArcFirstUpper H ∧
      minorArcFirstUpper H ≤ H / (Real.log H) ^ 5 ∧
      (Real.log H) / 2 ≤ Real.log (minorArcFirstUpper H) ∧
      1 ≤ Real.log (minorArcFirstUpper H) := by
  let E : ℕ := max (5 * A + 15) 30
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := E)).bound (by norm_num : (0 : ℝ) < 1)
  have hlarge := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max (4 : ℝ) (2 * R₀)))
  have hloglog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hsmall, hlarge, hloglog, eventually_ge_atTop (4 : ℝ)] with H hs hl hll hH
  have hL4 : 4 ≤ Real.log H := (le_max_left _ _).trans hl
  have hLR : 2 * (R₀ : ℝ) ≤ Real.log H := (le_max_right _ _).trans hl
  have hL1 : 1 ≤ Real.log H := by linarith
  have hL0 : 0 < Real.log H := by linarith
  have hH0 : 0 < H := by linarith
  dsimp only [id] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0.le E), Real.norm_eq_abs,
    abs_of_pos hH0, one_mul] at hs
  have hsA : Real.log H ^ (5 * A + 15) ≤ H :=
    (pow_le_pow_right₀ hL1 (le_max_left _ _)).trans hs
  have hs30 : Real.log H ^ 30 ≤ H :=
    (pow_le_pow_right₀ hL1 (le_max_right _ _)).trans hs
  have hP0 : 0 < minorArcFirstLower A H := by unfold minorArcFirstLower; positivity
  have hPL : Real.log H ≤ minorArcFirstLower A H :=
    le_self_pow₀ hL1 (by omega : 5 * A ≠ 0)
  have hPQ : minorArcFirstLower A H ≤ minorArcFirstUpper H := by
    apply (le_div_iff₀ (pow_pos hL0 15)).mpr
    simpa only [minorArcFirstLower, ← pow_add] using hsA
  have hW2 : 2 ≤ Real.log H ^ 5 :=
    (by linarith : 2 ≤ Real.log H).trans (le_self_pow₀ hL1 (by norm_num : (5 : ℕ) ≠ 0))
  have hWP : 2 * Real.log H ^ 5 ≤ minorArcFirstLower A H := by
    have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ Real.log H ^ 5) hA
    have hbase : 2 * Real.log H ^ 5 ≤ (Real.log H ^ 5) ^ 2 := by nlinarith
    exact hbase.trans (by simpa only [pow_mul, minorArcFirstLower] using hpow)
  have hQU : minorArcFirstUpper H ≤ H / Real.log H ^ 5 :=
    div_le_div_of_nonneg_left hH0.le (pow_pos hL0 5)
      (pow_le_pow_right₀ hL1 (by norm_num : 5 ≤ 15))
  have h30 := Real.log_le_log (pow_pos hL0 30) hs30
  rw [Real.log_pow] at h30
  norm_num at h30
  have hlogQ : Real.log (minorArcFirstUpper H) = Real.log H - 15 * Real.log (Real.log H) := by
    rw [minorArcFirstUpper, Real.log_div hH0.ne' (pow_ne_zero 15 hL0.ne'), Real.log_pow]
    norm_num
  have hhalf : Real.log H / 2 ≤ Real.log (minorArcFirstUpper H) := by rw [hlogQ]; linarith
  exact ⟨hH, by linarith, hll, hL4.trans hPL, hLR.trans hPL, hWP, hPQ, hQU,
    hhalf, by linarith⟩

theorem minor_arc_first_band_density_eventually (A : ℕ) (hA : 2 ≤ A) :
    ∀ᶠ H : ℝ in atTop,
      Real.log (minorArcFirstLower A H) / Real.log (minorArcFirstUpper H) ≤
        10 * (A : ℝ) * Real.log (Real.log H) / Real.log H := by
  filter_upwards [minor_arc_first_band_scale A 0 hA] with H hH
  obtain ⟨_, hL, hLL, _, _, _, _, _, hhalf, _⟩ := hH
  exact minor_arc_first_band_density A H (by linarith) (by linarith) hhalf

theorem minor_arc_first_band_budget_eventually (A : ℕ) (hA : 500000 ≤ A) :
    ∀ᶠ H : ℝ in atTop,
      8192 * (Real.log (Real.log (minorArcFirstUpper H)) + 1) ≤
        (1 / 100 : ℝ) * Real.log (minorArcFirstLower A H) := by
  filter_upwards [minor_arc_first_band_scale A 0 (by omega)] with H hs
  obtain ⟨hH, hL, hLL, hP, _hPR, _hPW, hPQ, hQU, _hhalf, _hQ⟩ := hs
  apply minor_arc_first_band_budget A hA H hLL (by linarith)
  exact hQU.trans (div_le_self (by linarith) (one_le_pow₀ (by linarith : 1 ≤ Real.log H)))

end TwoPointCorrelations

end OAI
end U44_2

section U44_3
namespace OAI

namespace J970

namespace NumberTheoryLean.ProgressionSieve

open scoped BigOperators

theorem exists_affine_residue {p q : ℕ} (hp : p.Prime) (hqp : q.Coprime p)
    (r c : ℕ) : ∃ b : ℕ, ∀ t : ℕ,
      (r + q * t) % p = c % p ↔ t % p = b % p := by
  obtain ⟨b, _, hb⟩ := Nat.exists_mul_mod_eq_of_coprime (p - r % p + c) hqp hp.ne_zero
  have hsol : Nat.ModEq p (r + q * b) c := by
    have h := (Nat.mod_modEq r p).symm.add (show Nat.ModEq p (q * b) (p - r % p + c) from hb)
    have heq : r % p + (p - r % p + c) = p + c := by
      have := Nat.mod_lt r hp.pos
      omega
    rw [heq] at h
    exact h.trans (show Nat.ModEq p (p + c) c by simp [Nat.ModEq])
  refine ⟨b, ?_⟩
  intro t
  constructor
  · intro h
    have hprod := Nat.ModEq.add_left_cancel' r ((show Nat.ModEq p (r + q * t) c from h).trans hsol.symm)
    exact hprod.cancel_left_of_coprime hqp.symm.gcd_eq_one
  · intro h
    exact ((show Nat.ModEq p t b from h).mul_left q |>.add_left r).trans hsol

theorem exists_progression_residues (z q r : ℕ) (hq : q.Prime) (hzq : z < q)
    (residue : ℕ → ℕ) : ∃ transformed : ℕ → ℕ,
      ∀ p, p.Prime → p ≤ z → ∀ t : ℕ,
        (r + q * t) % p = residue p % p ↔ t % p = transformed p % p := by
  classical
  have hchoice : ∀ p : ℕ, ∃ b : ℕ, p.Prime → p ≤ z → ∀ t : ℕ,
      (r + q * t) % p = residue p % p ↔ t % p = b % p := by
    intro p
    by_cases hp : p.Prime ∧ p ≤ z
    · have hqp : q.Coprime p := (Nat.coprime_primes hq hp.1).mpr (by omega)
      obtain ⟨b, hb⟩ := exists_affine_residue hp.1 hqp r (residue p)
      exact ⟨b, fun _ _ => hb⟩
    · exact ⟨0, fun hprime hpz => False.elim (hp ⟨hprime, hpz⟩)⟩
  choose transformed htrans using hchoice
  exact ⟨transformed, htrans⟩

theorem divisibilityResidue_lt (a : ℤ) {q : ℕ} (hq : 0 < q) :
    LargePrimeDeletion.divisibilityResidue a q < q := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hr0 : 0 ≤ (-a) % q := Int.emod_nonneg _ (ne_of_gt hqz)
  have hrq : (-a) % q < q := Int.emod_lt_of_pos _ hqz
  exact_mod_cast (show ((LargePrimeDeletion.divisibilityResidue a q : ℕ) : ℤ) < q by
    simpa only [LargePrimeDeletion.divisibilityResidue, Int.toNat_of_nonneg hr0] using hrq)

theorem offset_eq_residue_add_mul_div (a : ℤ) {q i : ℕ} (hq : 0 < q)
    (hdiv : (q : ℤ) ∣ a + i) :
    i = LargePrimeDeletion.divisibilityResidue a q + q * (i / q) := by
  have hmod := (LargePrimeDeletion.divisibility_iff_modEq a hq i).mp hdiv
  have hr := divisibilityResidue_lt a hq
  have hi : i % q = LargePrimeDeletion.divisibilityResidue a q := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using hmod
  have hdecomp := Nat.mod_add_div i q
  rw [hi] at hdecomp
  exact hdecomp.symm

def progressionLength (Y z : ℕ) : ℕ := Y / (z + 1) + 1

theorem exists_deletion_pullback (Y z : ℕ) (residue : ℕ → ℕ) (a : ℤ)
    {q : ℕ} (hq : q.Prime) (hzq : z < q) :
    ∃ transformed : ℕ → ℕ,
      (LargePrimeDeletion.deletionCell (LargePrimeDeletion.cutoffSurvivors Y z residue) a q).card ≤
        (LargePrimeDeletion.cutoffSurvivors (progressionLength Y z) z transformed).card := by
  classical
  let r := LargePrimeDeletion.divisibilityResidue a q
  obtain ⟨transformed, htrans⟩ := exists_progression_residues z q r hq hzq residue
  refine ⟨transformed, ?_⟩
  apply Finset.card_le_card_of_injOn (fun i : ℕ => i / q)
  · intro i hi
    obtain ⟨his, hdiv⟩ := LargePrimeDeletion.mem_deletionCell.mp hi
    obtain ⟨hiY, hav⟩ := LargePrimeDeletion.mem_cutoffSurvivors.mp his
    apply LargePrimeDeletion.mem_cutoffSurvivors.mpr
    refine ⟨?_, ?_⟩
    · have hquot : i / q ≤ Y / (z + 1) :=
        Nat.div_le_div (Nat.le_of_lt hiY) (Nat.succ_le_of_lt hzq) (Nat.succ_ne_zero z)
      exact Nat.lt_succ_of_le hquot
    · intro p hp hpz hbad
      have hdecomp := offset_eq_residue_add_mul_div a hq.pos hdiv
      have hhit := (htrans p hp hpz (i / q)).mpr hbad
      change (r + q * (i / q)) % p = residue p % p at hhit
      rw [← hdecomp] at hhit
      exact hav p hp hpz hhit
  · intro i hi j hj hquot
    obtain ⟨_, hdivi⟩ := LargePrimeDeletion.mem_deletionCell.mp hi
    obtain ⟨_, hdivj⟩ := LargePrimeDeletion.mem_deletionCell.mp hj
    change i / q = j / q at hquot
    rw [offset_eq_residue_add_mul_div a hq.pos hdivi,
      offset_eq_residue_add_mul_div a hq.pos hdivj, hquot]

noncomputable def deletionBudget (Y z : ℕ) : ℝ :=
  255 * (1 + (progressionLength Y z : ℝ) / Real.log (progressionLength Y z))

theorem deletionBudget_nonneg (Y z : ℕ) : 0 ≤ deletionBudget Y z := by
  have hT : 1 ≤ progressionLength Y z := by simp [progressionLength]
  have hlog : 0 ≤ Real.log (progressionLength Y z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hT)
  unfold deletionBudget
  exact mul_nonneg (by norm_num) (add_nonneg zero_le_one
    (div_nonneg (Nat.cast_nonneg _) hlog))

theorem largePrime_deletion_le_log (Y z : ℕ) (residue : ℕ → ℕ) (a : ℤ)
    {q : ℕ} (hq : q.Prime) (hzq : z < q) (hTz : progressionLength Y z ≤ z) :
    ((LargePrimeDeletion.deletionCell
      (LargePrimeDeletion.cutoffSurvivors Y z residue) a q).card : ℝ) ≤ deletionBudget Y z := by
  obtain ⟨transformed, hcard⟩ := exists_deletion_pullback Y z residue a hq hzq
  calc
    _ ≤ ((LargePrimeDeletion.cutoffSurvivors (progressionLength Y z) z transformed).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ _ := SquarefreeHarmonic.cutoffSurvivors_le_uniform_log
      (progressionLength Y z) z transformed hTz

theorem sum_largePrime_deletions_le_log (Y n z k : ℕ)
    (hcard : n.primeFactors.card ≤ k) (residue : ℕ → ℕ) (a : ℤ)
    (hTz : progressionLength Y z ≤ z) :
    (∑ q ∈ LargePrimeDeletion.largePrimeFactors n z,
      ((LargePrimeDeletion.deletionCell
        (LargePrimeDeletion.cutoffSurvivors Y z residue) a q).card : ℝ)) ≤
      (k : ℝ) * deletionBudget Y z := by
  have hlargecard : (LargePrimeDeletion.largePrimeFactors n z).card ≤ k :=
    (Finset.card_filter_le _ _).trans hcard
  calc
    _ ≤ ∑ _q ∈ LargePrimeDeletion.largePrimeFactors n z, deletionBudget Y z := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqn, hqz⟩ := LargePrimeDeletion.mem_largePrimeFactors.mp hq
      exact largePrime_deletion_le_log Y z residue a
        (Nat.mem_primeFactors.mp hqn).1 hqz hTz
    _ = ((LargePrimeDeletion.largePrimeFactors n z).card : ℝ) * deletionBudget Y z := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hlargecard) (deletionBudget_nonneg Y z)

theorem isJacobsthalBound_of_cutoff_lower (Y z k : ℕ)
    (hTz : progressionLength Y z ≤ z) {S : ℝ}
    (hlower : ∀ residue : ℕ → ℕ,
      S ≤ (LargePrimeDeletion.cutoffSurvivors Y z residue).card)
    (hbudget : (k : ℝ) * deletionBudget Y z < S) :
    Targets.IsJacobsthalBound k Y := by
  apply LargePrimeDeletion.isJacobsthalBound_of_cutoff_estimates Y z k
    (deletionBudget_nonneg Y z) hlower
  · intro residue a q hq hqz
    exact largePrime_deletion_le_log Y z residue a hq hqz hTz
  · exact hbudget

end NumberTheoryLean.ProgressionSieve

namespace NumberTheoryLean.SmallSieveRelative

open scoped BigOperators

theorem normalized_remainder_le (u v : ℝ) (hu : 2 ≤ u) (hv : 4 ≤ v) :
    u ^ (v / 2) / (u ^ v * SmallSieveFinite.smallEuler ⌊u⌋₊) ≤ Real.exp (-v / 192) := by
  have hu0 : 0 < u := by linarith
  have hJ : 0 < u ^ v := Real.rpow_pos_of_pos hu0 v
  have hEuler := SmallSieveFinite.smallEuler_floor_ge_inv u hu
  have hinv : 0 < u⁻¹ := inv_pos.mpr hu0
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogu : (1 / 2 : ℝ) ≤ Real.log u := hlog2.trans (Real.log_le_log (by norm_num) hu)
  calc
    u ^ (v / 2) / (u ^ v * SmallSieveFinite.smallEuler ⌊u⌋₊) ≤
        u ^ (v / 2) / (u ^ v * u⁻¹) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hu0.le _) (mul_pos hJ hinv)
        (mul_le_mul_of_nonneg_left hEuler hJ.le)
    _ = (u ^ (v / 2) / u ^ v) * u := by field_simp
    _ = u ^ (v / 2 - v) * u := by rw [Real.rpow_sub hu0]
    _ = u ^ (1 - v / 2) := by
      have hidx : (v / 2 - v) + 1 = 1 - v / 2 := by ring
      rw [← hidx, Real.rpow_add hu0, Real.rpow_one]
    _ = Real.exp (Real.log u * (1 - v / 2)) := Real.rpow_def_of_pos hu0 _
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_nonneg (show 0 ≤ v / 2 - 1 by linarith) (sub_nonneg.mpr hlogu)
      nlinarith

theorem relative_bound_rpow (N : ℕ) (u v : ℝ) (residue : ℕ → ℕ)
    (hu : 2 ≤ u) (hv : 960048 ≤ v) (hNJ : |(N : ℝ) - u ^ v| ≤ 1) :
    |((LargePrimeDeletion.cutoffSurvivors N ⌊u⌋₊ residue).card : ℝ) /
        (u ^ v * SmallSieveFinite.smallEuler ⌊u⌋₊) - 1| ≤ 3 * Real.exp (-v / 192) := by
  have hu0 : 0 < u := by linarith
  have hJ : 0 < u ^ v := Real.rpow_pos_of_pos hu0 v
  have hEuler : 0 < SmallSieveFinite.smallEuler ⌊u⌋₊ :=
    (inv_pos.mpr hu0).trans_le (SmallSieveFinite.smallEuler_floor_ge_inv u hu)
  have hDen : 0 < u ^ v * SmallSieveFinite.smallEuler ⌊u⌋₊ := mul_pos hJ hEuler
  have h := SmallSieveFinite.finite_small_sieve_bound N u (v / 2) (u ^ v) residue
    hu (by linarith) hJ.le hNJ
  have hparam : -(v / 2) / 96 = -v / 192 := by ring
  rw [hparam] at h
  have hrem := normalized_remainder_le u v hu (by linarith)
  let A : ℝ := (LargePrimeDeletion.cutoffSurvivors N ⌊u⌋₊ residue).card
  let D : ℝ := u ^ v * SmallSieveFinite.smallEuler ⌊u⌋₊
  have hD0 : D ≠ 0 := ne_of_gt hDen
  have hEq : A / D - 1 = (A - D) / D := by field_simp [hD0]
  change |A / D - 1| ≤ _
  rw [hEq, abs_div, abs_of_pos hDen]
  calc
    |A - D| / D ≤ (D * Real.exp (-v / 192) + 2 * u ^ (v / 2)) / D :=
      div_le_div_of_nonneg_right h hDen.le
    _ = Real.exp (-v / 192) + 2 * (u ^ (v / 2) / D) := by field_simp [hD0]
    _ ≤ _ := by change u ^ (v / 2) / D ≤ _ at hrem; linarith

theorem rpow_log_ratio (u J : ℝ) (hu : 1 < u) (hJ : 0 < J) :
    u ^ (Real.log J / Real.log u) = J := by
  have hlu : Real.log u ≠ 0 := ne_of_gt (Real.log_pos hu)
  rw [Real.rpow_def_of_pos (by linarith)]
  have he : Real.log u * (Real.log J / Real.log u) = Real.log J := by field_simp
  rw [he, Real.exp_log hJ]

theorem small_relative (N : ℕ) (u J : ℝ) (residue : ℕ → ℕ)
    (hu : 2 ≤ u) (hJ : 0 < J) (hNJ : |(N : ℝ) - J| ≤ 1)
    (hv : 960048 ≤ Real.log J / Real.log u) :
    |((LargePrimeDeletion.cutoffSurvivors N ⌊u⌋₊ residue).card : ℝ) /
        (J * SmallSieveFinite.smallEuler ⌊u⌋₊) - 1| ≤
      3 * Real.exp (-(Real.log J / Real.log u) / 192) := by
  have hpow := rpow_log_ratio u J (by linarith) hJ
  have h := relative_bound_rpow N u (Real.log J / Real.log u) residue hu hv (by simpa only [hpow] using hNJ)
  simpa only [hpow] using h

end NumberTheoryLean.SmallSieveRelative

namespace NumberTheoryLean.ProgressionSmallSieve

def progressionHit (a : ℤ) (q : ℕ) (residue : ℕ → ℕ) (p i : ℕ) : Prop :=
  Int.ModEq (p : ℤ) (a + (q : ℤ) * i) (residue p : ℤ)

noncomputable def progressionSurvivors (N z : ℕ) (a : ℤ) (q : ℕ) (residue : ℕ → ℕ) : Finset ℕ :=
  SievePartition.survivors (Finset.range N) (LargePrimeDeletion.cutoffPrimes z)
    (progressionHit a q residue)

theorem exists_integer_affine_residue (a : ℤ) (q c : ℕ) {p : ℕ}
    (hp : p.Prime) (hqp : q.Coprime p) : ∃ b : ℕ, ∀ i : ℕ,
      Int.ModEq (p : ℤ) (a + (q : ℤ) * i) (c : ℤ) ↔ Nat.ModEq p i b := by
  let r : ℕ := (a % p).toNat
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hr : (r : ℤ) = a % p := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpz))
  have ha : Int.ModEq (p : ℤ) a r := by
    unfold Int.ModEq
    rw [hr, Int.emod_emod]
  obtain ⟨b, hb⟩ := ProgressionSieve.exists_affine_residue hp hqp r c
  refine ⟨b, ?_⟩
  intro i
  have hshift : Int.ModEq (p : ℤ) (a + (q : ℤ) * i) ((r + q * i : ℕ) : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using ha.add_right ((q : ℤ) * i)
  constructor
  · intro h
    have hnat : Nat.ModEq p (r + q * i) c := Int.natCast_modEq_iff.mp (hshift.symm.trans h)
    exact (hb i).mp hnat
  · intro h
    have hnat : Nat.ModEq p (r + q * i) c := (hb i).mpr h
    exact hshift.trans (Int.natCast_modEq_iff.mpr hnat)

theorem exists_coordinate_residues (z : ℕ) (a : ℤ) (q : ℕ) (residue : ℕ → ℕ)
    (hcoprime : ∀ p : ℕ, p.Prime → p ≤ z → q.Coprime p) :
    ∃ transformed : ℕ → ℕ, ∀ p, p.Prime → p ≤ z → ∀ i : ℕ,
      progressionHit a q residue p i ↔ SievePartition.residueBad transformed p i := by
  classical
  have hchoice : ∀ p : ℕ, ∃ b : ℕ, p.Prime → p ≤ z → ∀ i : ℕ,
      progressionHit a q residue p i ↔ Nat.ModEq p i b := by
    intro p
    by_cases hp : p.Prime ∧ p ≤ z
    · obtain ⟨b, hb⟩ := exists_integer_affine_residue a q (residue p) hp.1 (hcoprime p hp.1 hp.2)
      exact ⟨b, fun _ _ => hb⟩
    · exact ⟨0, fun hprime hpz => False.elim (hp ⟨hprime, hpz⟩)⟩
  choose transformed htrans using hchoice
  exact ⟨transformed, htrans⟩

theorem exists_progressionSurvivors_eq (N z : ℕ) (a : ℤ) (q : ℕ) (residue : ℕ → ℕ)
    (hcoprime : ∀ p : ℕ, p.Prime → p ≤ z → q.Coprime p) :
    ∃ transformed : ℕ → ℕ,
      progressionSurvivors N z a q residue = LargePrimeDeletion.cutoffSurvivors N z transformed := by
  classical
  obtain ⟨transformed, htrans⟩ := exists_coordinate_residues z a q residue hcoprime
  refine ⟨transformed, ?_⟩
  ext i
  simp only [progressionSurvivors, LargePrimeDeletion.cutoffSurvivors, SievePartition.mem_survivors]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro p hp
  obtain ⟨hprime, hpz⟩ := LargePrimeDeletion.mem_cutoffPrimes.mp hp
  exact not_congr (htrans p hprime hpz i)

theorem progression_small_relative (N : ℕ) (u J : ℝ) (a : ℤ) (q : ℕ) (residue : ℕ → ℕ)
    (hu : 2 ≤ u) (hJ : 0 < J) (hNJ : |(N : ℝ) - J| ≤ 1)
    (hv : 960048 ≤ Real.log J / Real.log u)
    (hcoprime : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ u → q.Coprime p) :
    |((progressionSurvivors N ⌊u⌋₊ a q residue).card : ℝ) /
        (J * SmallSieveFinite.smallEuler ⌊u⌋₊) - 1| ≤
      3 * Real.exp (-(Real.log J / Real.log u) / 192) := by
  have hcop : ∀ p, p.Prime → p ≤ ⌊u⌋₊ → q.Coprime p := by
    intro p hp hpz
    exact hcoprime p hp ((Nat.le_floor_iff (by linarith)).mp hpz)
  obtain ⟨transformed, hEq⟩ := exists_progressionSurvivors_eq N ⌊u⌋₊ a q residue hcop
  rw [hEq]
  exact SmallSieveRelative.small_relative N u J transformed hu hJ hNJ hv

end NumberTheoryLean.ProgressionSmallSieve

namespace ErdosModulusRelative
open ErdosInverseHits ErdosInverseCounts NumberTheoryLean
open scoped Classical

noncomputable def modulusOffsets (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ)
    (d : ℕ) (hd : Squarefree d) : Finset ℕ :=
  (Finset.range (hitLength Y d (primeHitRepresentative d hd a))).filter
    (fun j => ∀ p ∈ small,(primeHitRepresentative d hd a+d*j) % p ≠ a p % p)

theorem modulus_candidates_eq_offsets (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ)
    (d : ℕ) (hd : Squarefree d) :
    modulusCandidates Y small a d =
      (modulusOffsets Y small a d hd).image (fun j => primeHitRepresentative d hd a+d*j) := by
  classical
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hb := primeHitRepresentative_spec d hd a
  ext n
  rw [mem_modulusCandidates]
  simp only [modulusOffsets,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hn1,hnY,hpr,hsmall⟩
    obtain ⟨j,rfl⟩ := exists_positive_coordinate d _ n hd0 hb.1 hb.2.1 hn1 ((hb.2.2 n).mp hpr)
    exact ⟨j,⟨(lt_hitLength_iff Y d _ j hd0 hb.2.1).mpr hnY,hsmall⟩,rfl⟩
  · rintro ⟨j,⟨hj,hsmall⟩,rfl⟩
    refine ⟨by omega,(lt_hitLength_iff Y d _ j hd0 hb.2.1).mp hj,?_,hsmall⟩
    apply (hb.2.2 _).mpr
    change (_+d*j) % d=_ % d
    simp

theorem modulus_count_eq_offsets (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ)
    (d : ℕ) (hd : Squarefree d) :
    modulusCount Y small a d = ((modulusOffsets Y small a d hd).card : ℤ) := by
  unfold modulusCount
  rw [modulus_candidates_eq_offsets,Finset.card_image_of_injective]
  intro i j hij
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.ne_zero) (Nat.add_left_cancel hij)

theorem offsets_eq_progression (Y z : ℕ) (a : ℕ → ℕ) (d : ℕ) (hd : Squarefree d) :
    modulusOffsets Y (LargePrimeDeletion.cutoffPrimes z) a d hd =
      ProgressionSmallSieve.progressionSurvivors (hitLength Y d (primeHitRepresentative d hd a))
        z (primeHitRepresentative d hd a : ℤ) d a := by
  ext j
  simp only [modulusOffsets,ProgressionSmallSieve.progressionSurvivors,SievePartition.mem_survivors,
    Finset.mem_filter,Finset.mem_range,ProgressionSmallSieve.progressionHit]
  apply and_congr_right
  intro _hj
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _hp
  rw [← Nat.cast_mul,← Nat.cast_add,Int.natCast_modEq_iff]
  rfl

theorem large_modulus_coprime_small (w : ℝ) (d : ℕ) (hd : Squarefree d)
    (hlarge : ∀ p ∈ d.primeFactors,w < (p : ℝ)) (p : ℕ) (hp : p.Prime) (hpw : (p : ℝ) ≤ w) :
    d.Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hpd
  have h := hlarge p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne_zero⟩)
  linarith

end ErdosModulusRelative

namespace NumberTheoryLean.SmallSieveUpper

theorem cutoffSurvivors_antitone (N z t : ℕ) (htz : t ≤ z) (residue : ℕ → ℕ) :
    LargePrimeDeletion.cutoffSurvivors N z residue ⊆ LargePrimeDeletion.cutoffSurvivors N t residue := by
  intro i hi
  obtain ⟨hiN, hav⟩ := LargePrimeDeletion.mem_cutoffSurvivors.mp hi
  exact LargePrimeDeletion.mem_cutoffSurvivors.mpr ⟨hiN, fun p hp hpt => hav p hp (hpt.trans htz)⟩

theorem count_le_four_of_relative (N : ℕ) (u J : ℝ) (residue : ℕ → ℕ)
    (hu : 2 ≤ u) (hJ : 0 < J) (hNJ : |(N : ℝ) - J| ≤ 1)
    (hv : 960048 ≤ Real.log J / Real.log u) :
    ((LargePrimeDeletion.cutoffSurvivors N ⌊u⌋₊ residue).card : ℝ) ≤
      4 * J * SmallSieveFinite.smallEuler ⌊u⌋₊ := by
  have h := SmallSieveRelative.small_relative N u J residue hu hJ hNJ hv
  have hExp : Real.exp (-(Real.log J / Real.log u) / 192) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith
  have hEuler : 0 < SmallSieveFinite.smallEuler ⌊u⌋₊ :=
    (inv_pos.mpr (show 0 < u by linarith)).trans_le (SmallSieveFinite.smallEuler_floor_ge_inv u hu)
  have hDen : 0 < J * SmallSieveFinite.smallEuler ⌊u⌋₊ := mul_pos hJ hEuler
  have hRatio := (abs_le.mp h).2
  have hBound : ((LargePrimeDeletion.cutoffSurvivors N ⌊u⌋₊ residue).card : ℝ) ≤
      4 * (J * SmallSieveFinite.smallEuler ⌊u⌋₊) := (div_le_iff₀ hDen).mp (by linarith)
  simpa only [mul_assoc] using hBound

theorem threshold_ge_two (h : ℕ) : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ h : ℕ) := by
  have hn : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  simpa only [pow_one] using hp

theorem small_upper_explicit (N : ℕ) (u J η : ℝ) (residue : ℕ → ℕ) (h : ℕ)
    (hscale : 960048 ≤ η * ((2 ^ h : ℕ) : ℝ))
    (hu : (2 : ℝ) ^ (2 ^ h : ℕ) ≤ u) (hJlower : u ^ η ≤ J) (hNJ : |(N : ℝ) - J| ≤ 1) :
    ((LargePrimeDeletion.cutoffSurvivors N ⌊u⌋₊ residue).card : ℝ) ≤
      (4 * Real.exp (4596 * ((h + 1 : ℕ) : ℝ))) * J * SmallSieveFinite.smallEuler ⌊u⌋₊ := by
  let w := EulerProductRatio.rootCutoff u h
  have hu2 : 2 ≤ u := (threshold_ge_two h).trans hu
  have hu0 : 0 < u := by linarith
  have hw2 : 2 ≤ w := EulerProductRatio.rootCutoff_ge_two u h hu
  have hwle : w ≤ u := EulerProductRatio.rootCutoff_le u h (by linarith)
  have hJ : 0 < J := (Real.rpow_pos_of_pos hu0 η).trans_le hJlower
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hn : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) := by positivity
  have hη : 960048 * (((2 ^ h : ℕ) : ℝ)⁻¹) ≤ η := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hn).mpr hscale
  have hlogJ : η * Real.log u ≤ Real.log J := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hu0 η) hJlower
    rwa [Real.log_rpow hu0] at hlog
  have hlogw : Real.log w = (((2 ^ h : ℕ) : ℝ)⁻¹) * Real.log u := Real.log_rpow hu0 _
  have hvw : 960048 ≤ Real.log J / Real.log w := by
    apply (le_div_iff₀ hlw).mpr
    rw [hlogw]
    have hmul := mul_le_mul_of_nonneg_right hη hlu.le
    nlinarith
  have hCount := count_le_four_of_relative N w J residue hw2 hJ hNJ hvw
  have hEuler := EulerProductRatio.smallEuler_ratio_rootCutoff u h hu2 hw2
  have hSubset := cutoffSurvivors_antitone N ⌊u⌋₊ ⌊w⌋₊ (Nat.floor_mono hwle) residue
  calc
    ((LargePrimeDeletion.cutoffSurvivors N ⌊u⌋₊ residue).card : ℝ) ≤
        ((LargePrimeDeletion.cutoffSurvivors N ⌊w⌋₊ residue).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hSubset
    _ ≤ 4 * J * SmallSieveFinite.smallEuler ⌊w⌋₊ := hCount
    _ ≤ 4 * J * (Real.exp (4596 * ((h + 1 : ℕ) : ℝ)) * SmallSieveFinite.smallEuler ⌊u⌋₊) :=
      mul_le_mul_of_nonneg_left hEuler (by positivity)
    _ = _ := by ring

theorem small_upper (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ u₀ : ℝ, 2 ≤ u₀ ∧
      ∀ (N : ℕ) (u J : ℝ) (residue : ℕ → ℕ), u₀ ≤ u → u ^ η ≤ J →
        |(N : ℝ) - J| ≤ 1 →
        ((LargePrimeDeletion.cutoffSurvivors N ⌊u⌋₊ residue).card : ℝ) ≤
          C * J * SmallSieveFinite.smallEuler ⌊u⌋₊ := by
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (960048 / η) (by norm_num : (1 : ℝ) < 2)
  have hscale : 960048 ≤ η * ((2 ^ h : ℕ) : ℝ) := by
    have hmul := (div_lt_iff₀ hη).mp hh
    push_cast
    nlinarith
  refine ⟨4 * Real.exp (4596 * ((h + 1 : ℕ) : ℝ)), by positivity,
    (2 : ℝ) ^ (2 ^ h : ℕ), threshold_ge_two h, ?_⟩
  intro N u J residue hu hJ hNJ
  exact small_upper_explicit N u J η residue h hscale hu hJ hNJ

theorem progression_small_upper (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ u₀ : ℝ, 2 ≤ u₀ ∧
      ∀ (N : ℕ) (u J : ℝ) (a : ℤ) (q : ℕ) (residue : ℕ → ℕ),
        u₀ ≤ u → u ^ η ≤ J → |(N : ℝ) - J| ≤ 1 →
        (∀ p : ℕ, p.Prime → (p : ℝ) ≤ u → q.Coprime p) →
        ((ProgressionSmallSieve.progressionSurvivors N ⌊u⌋₊ a q residue).card : ℝ) ≤
          C * J * SmallSieveFinite.smallEuler ⌊u⌋₊ := by
  obtain ⟨C, hC, u₀, hu₀, hBound⟩ := small_upper η hη
  refine ⟨C, hC, u₀, hu₀, ?_⟩
  intro N u J a q residue hu hJ hNJ hcop
  have hcopNat : ∀ p : ℕ, p.Prime → p ≤ ⌊u⌋₊ → q.Coprime p := by
    intro p hp hpu
    exact hcop p hp ((Nat.le_floor_iff (by linarith)).mp hpu)
  obtain ⟨transformed, hEq⟩ := ProgressionSmallSieve.exists_progressionSurvivors_eq N ⌊u⌋₊ a q residue hcopNat
  rw [hEq]
  exact hBound N u J transformed hu hJ hNJ

end NumberTheoryLean.SmallSieveUpper

namespace ErdosPrimeInputs.SubsetPrimeSieve

open Finset
open NumberTheoryLean
open SmallSieveFinite IntervalBoundingSieve

noncomputable def euler (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - (p : ℝ)⁻¹)

theorem finite_subset_sieve_bound (N : ℕ) (u s J : ℝ) (P : Finset ℕ) (residue : ℕ → ℕ)
    (hu : 2 ≤ u) (hs : 480024 ≤ s) (hJ : 0 ≤ J) (hNJ : |(N : ℝ) - J| ≤ 1)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, (p : ℝ) ≤ u) :
    |((residueAvoidingOffsets N (∏ p ∈ P, p) residue).card : ℝ) - J * euler P| ≤
      J * euler P * Real.exp (-s / 96) + 2 * u ^ s := by
  classical
  let D := ∏ p ∈ P, p
  have hD : Squarefree D := squarefree_primeSet_product P hprime
  obtain ⟨A,hA⟩ := exists_residue_count_translation N D (Nat.pos_of_ne_zero hD.ne_zero) residue
  have h := RealFundamentalSieve.fundamental_lemma (Finset.range N) (fun _ => (1 : ℝ))
    (fun _ _ => by norm_num) (fun p i => p ∣ A+i) u s P J (fun p => (p : ℝ)⁻¹)
    hu hs hJ hprime hsize (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun p _ => by simpa only [one_div] using
      div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (Nat.cast_nonneg p))
    (fun _ => by norm_num)
  rw [survives_sum_eq_coprimeOffsets A N P hprime] at h
  change |((LargePrimeDeletion.coprimeOffsets N D (A : ℤ)).card : ℝ) - J * euler P| ≤ _ at h
  rw [← hA] at h
  apply h.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _d ∈ RealFundamentalSieve.levelDivisors P u s, (2:ℝ) := by
      apply sum_le_sum
      intro d hd
      exact integerRemainder_abs_le_two A N D hD
        (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) J hNJ
    _ = 2 * ((RealFundamentalSieve.levelDivisors P u s).card : ℝ) := by simp [mul_comm]
    _ ≤ 2 * u ^ s := mul_le_mul_of_nonneg_left (realLevelDivisors_card_le P u s (by linarith)) (by norm_num)

theorem euler_pos {P : Finset ℕ} (hprime : ∀ p ∈ P, p.Prime) : 0 < euler P := by
  apply prod_pos
  intro p hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)

end ErdosPrimeInputs.SubsetPrimeSieve

namespace ErdosModulusRelative
open ErdosInverseHits ErdosInverseCounts NumberTheoryLean

theorem modulus_small_relative (w : ℝ) (Y d : ℕ) (a : ℕ → ℕ)
    (hw : 2 ≤ w) (hY : 0 < Y) (hd : Squarefree d)
    (hlarge : ∀ p ∈ d.primeFactors,w < (p : ℝ))
    (hv : 960048 ≤ Real.log ((Y : ℝ)/(d : ℝ))/Real.log w) :
    |(modulusCount Y (LargePrimeDeletion.cutoffPrimes ⌊w⌋₊) a d : ℝ)/
      (((Y : ℝ)/(d : ℝ))*SmallSieveFinite.smallEuler ⌊w⌋₊)-1| ≤
        3*Real.exp (-(Real.log ((Y : ℝ)/(d : ℝ))/Real.log w)/192) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hb := primeHitRepresentative_spec d hd a
  have hJ : 0 < (Y : ℝ)/(d : ℝ) := by positivity
  have hN := hitLength_error Y d (primeHitRepresentative d hd a) hd0 hb.1 hb.2.1
  have hs := ProgressionSmallSieve.progression_small_relative
    (hitLength Y d (primeHitRepresentative d hd a)) w ((Y : ℝ)/(d : ℝ))
    (primeHitRepresentative d hd a : ℤ) d a hw hJ hN hv
    (large_modulus_coprime_small w d hd hlarge)
  rw [modulus_count_eq_offsets Y _ a d hd,offsets_eq_progression,Int.cast_natCast]
  exact hs

theorem uniform_modulus_small_relative (eps : ℝ) (heps : 0 < eps) :
    ∃ K0 w0 : ℝ,1 ≤ K0 ∧ 1 < w0 ∧ ∀ w : ℝ,w0 ≤ w →
      ∀ (Y d : ℕ) (a : ℕ → ℕ),0 < Y → 0 < d → Squarefree d →
        (∀ p ∈ d.primeFactors,w < (p : ℝ)) →
        K0 ≤ Real.log ((Y : ℝ)/(d : ℝ))/Real.log w →
        |(modulusCount Y (LargePrimeDeletion.cutoffPrimes ⌊w⌋₊) a d : ℝ)/
          (((Y : ℝ)/(d : ℝ))*SmallSieveFinite.smallEuler ⌊w⌋₊)-1| ≤ eps := by
  let K0 := max (960048 : ℝ) (-192*Real.log (eps/3))
  have hK : 960048 ≤ K0 := le_max_left _ _
  have hKe : -192*Real.log (eps/3) ≤ K0 := le_max_right _ _
  have hExp : 3*Real.exp (-K0/192) ≤ eps := by
    have hh : -K0/192 ≤ Real.log (eps/3) := by linarith
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_log (by positivity : 0 < eps/3)] at he
    linarith
  refine ⟨K0,2,by linarith,by norm_num,?_⟩
  intro w hw Y d a hY _hdpos hd hlarge hv
  calc
    _ ≤ 3*Real.exp (-(Real.log ((Y : ℝ)/(d : ℝ))/Real.log w)/192) :=
      modulus_small_relative w Y d a hw hY hd hlarge (hK.trans hv)
    _ ≤ 3*Real.exp (-K0/192) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ ≤ _ := hExp

end ErdosModulusRelative

namespace ErdosInverseTail
open NumberTheoryLean

noncomputable def sieveTail (J N z : ℕ) (b : ℤ) (step : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  SievePartition.survivors (Finset.Ico J N) (LargePrimeDeletion.cutoffPrimes z)
    (ProgressionSmallSieve.progressionHit b step a)

theorem progressionHit_shift (J i t : ℕ) (b : ℤ) (step : ℕ) (a : ℕ → ℕ) :
    ProgressionSmallSieve.progressionHit (b+(step : ℤ)*J) step a t i ↔
      ProgressionSmallSieve.progressionHit b step a t (J+i) := by
  unfold ProgressionSmallSieve.progressionHit
  have h : b+(step : ℤ)*J+(step : ℤ)*i = b+(step : ℤ)*(J+i) := by ring
  rw [h]
  simp only [Nat.cast_add]

theorem sieveTail_eq_image (J N z : ℕ) (b : ℤ) (step : ℕ) (a : ℕ → ℕ) :
    sieveTail J N z b step a =
      (ProgressionSmallSieve.progressionSurvivors (N-J) z (b+(step : ℤ)*J) step a).image
        (fun i => J+i) := by
  classical
  ext j
  simp only [sieveTail,SievePartition.mem_survivors,Finset.mem_Ico,Finset.mem_image,
    ProgressionSmallSieve.progressionSurvivors,Finset.mem_range,progressionHit_shift]
  constructor
  · rintro ⟨⟨hJj,hjN⟩,ha⟩
    refine ⟨j-J,⟨by omega,?_⟩,Nat.add_sub_of_le hJj⟩
    simpa only [Nat.add_sub_of_le hJj] using ha
  · rintro ⟨i,⟨hi,ha⟩,rfl⟩
    exact ⟨⟨by omega,by omega⟩,ha⟩

theorem sieveTail_card (J N z : ℕ) (b : ℤ) (step : ℕ) (a : ℕ → ℕ) :
    (sieveTail J N z b step a).card =
      (ProgressionSmallSieve.progressionSurvivors (N-J) z (b+(step : ℤ)*J) step a).card := by
  rw [sieveTail_eq_image,Finset.card_image_of_injective]
  exact fun _ _ h => Nat.add_left_cancel h

theorem survivor_card_split (J N z : ℕ) (hJN : J ≤ N) (b : ℤ) (step : ℕ) (a : ℕ → ℕ) :
    (ProgressionSmallSieve.progressionSurvivors N z b step a).card =
      (ProgressionSmallSieve.progressionSurvivors J z b step a).card+(sieveTail J N z b step a).card := by
  classical
  have hset : ProgressionSmallSieve.progressionSurvivors N z b step a =
      ProgressionSmallSieve.progressionSurvivors J z b step a ∪ sieveTail J N z b step a := by
    ext j
    simp only [ProgressionSmallSieve.progressionSurvivors,sieveTail,SievePartition.mem_survivors,
      Finset.mem_range,Finset.mem_Ico,Finset.mem_union]
    constructor
    · rintro ⟨hj,ha⟩
      by_cases hh : j < J
      · exact Or.inl ⟨hh,ha⟩
      · exact Or.inr ⟨⟨by omega,hj⟩,ha⟩
    · rintro (⟨hj,ha⟩ | ⟨⟨_,hj⟩,ha⟩)
      · exact ⟨lt_of_lt_of_le hj hJN,ha⟩
      · exact ⟨hj,ha⟩
  have hdis : Disjoint (ProgressionSmallSieve.progressionSurvivors J z b step a) (sieveTail J N z b step a) := by
    apply Finset.disjoint_left.mpr
    intro j hj ht
    have hjJ := Finset.mem_range.mp (SievePartition.mem_survivors.mp hj).1
    have hJj := (Finset.mem_Ico.mp (SievePartition.mem_survivors.mp ht).1).1
    omega
  rw [hset,Finset.card_union_of_disjoint hdis]

end ErdosInverseTail

namespace ErdosInverseTail
open NumberTheoryLean ErdosInverseHits

noncomputable def residueOffset (J u : ℕ) [NeZero u] (e : ZMod u) : ℕ := (e-(J : ZMod u)).val

theorem residueOffset_lt (J u : ℕ) [NeZero u] (e : ZMod u) : residueOffset J u e < u := ZMod.val_lt _

theorem residue_coordinate_exists (J j u : ℕ) [NeZero u] (e : ZMod u)
    (hJj : J ≤ j) (hje : (j : ZMod u) = e) :
    ∃ i : ℕ,j = J+residueOffset J u e+u*i := by
  have hc : ((j-J : ℕ) : ZMod u) = e-(J : ZMod u) := by rw [Nat.cast_sub hJj,hje]
  have hv := congrArg ZMod.val hc
  have hmod : (j-J) % u = residueOffset J u e := by simpa only [ZMod.val_natCast,residueOffset] using hv
  refine ⟨(j-J)/u,?_⟩
  have he := Nat.mod_add_div (j-J) u
  rw [hmod] at he
  omega

theorem residue_coordinate_hit (J u i : ℕ) [NeZero u] (e : ZMod u) :
    ((J+residueOffset J u e+u*i : ℕ) : ZMod u) = e := by
  simp only [Nat.cast_add,Nat.cast_mul,residueOffset,ZMod.natCast_zmod_val,ZMod.natCast_self,
    zero_mul,add_zero]
  ring

theorem progressionHit_stride (A i u t : ℕ) (b : ℤ) (step : ℕ) (a : ℕ → ℕ) :
    ProgressionSmallSieve.progressionHit (b+(step : ℤ)*A) (step*u) a t i ↔
      ProgressionSmallSieve.progressionHit b step a t (A+u*i) := by
  unfold ProgressionSmallSieve.progressionHit
  have he : b+(step : ℤ)*A+((step*u : ℕ) : ℤ)*i = b+(step : ℤ)*(A+u*i) := by push_cast;ring
  rw [he]
  simp only [Nat.cast_add,Nat.cast_mul]

theorem residue_tail_eq_image (J N z u : ℕ) [NeZero u] (e : ZMod u)
    (b : ℤ) (step : ℕ) (a : ℕ → ℕ) :
    (sieveTail J N z b step a).filter (fun j : ℕ => (j : ZMod u) = e) =
      (ProgressionSmallSieve.progressionSurvivors (hitLength (N-J) u (residueOffset J u e+1)) z
        (b+(step : ℤ)*((J+residueOffset J u e : ℕ) : ℤ)) (step*u) a).image
          (fun i => J+residueOffset J u e+u*i) := by
  classical
  have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
  have hr := residueOffset_lt J u e
  have hlen : ∀ i : ℕ,i < hitLength (N-J) u (residueOffset J u e+1) ↔
      residueOffset J u e+u*i < N-J := by
    intro i
    rw [lt_hitLength_iff (N-J) u _ i hu (by omega)]
    omega
  ext j
  simp only [Finset.mem_filter,sieveTail,SievePartition.mem_survivors,Finset.mem_Ico,
    Finset.mem_image,ProgressionSmallSieve.progressionSurvivors,Finset.mem_range,
    progressionHit_stride,hlen]
  constructor
  · rintro ⟨⟨⟨hJj,hjN⟩,ha⟩,hje⟩
    obtain ⟨i,rfl⟩ := residue_coordinate_exists J j u e hJj hje
    exact ⟨i,⟨by omega,ha⟩,rfl⟩
  · rintro ⟨i,⟨hi,ha⟩,rfl⟩
    exact ⟨⟨⟨by omega,by omega⟩,ha⟩,residue_coordinate_hit J u i e⟩

theorem residue_tail_card (J N z u : ℕ) [NeZero u] (e : ZMod u)
    (b : ℤ) (step : ℕ) (a : ℕ → ℕ) :
    ((sieveTail J N z b step a).filter (fun j : ℕ => (j : ZMod u) = e)).card =
      (ProgressionSmallSieve.progressionSurvivors (hitLength (N-J) u (residueOffset J u e+1)) z
        (b+(step : ℤ)*((J+residueOffset J u e : ℕ) : ℤ)) (step*u) a).card := by
  rw [residue_tail_eq_image,Finset.card_image_of_injective]
  intro i j hij
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne u)) (Nat.add_left_cancel hij)

end ErdosInverseTail

namespace ErdosInverseTail
open NumberTheoryLean

theorem residue_survivor_card_split (J N z u : ℕ) [NeZero u] (hJN : J ≤ N)
    (e : ZMod u) (b : ℤ) (step : ℕ) (a : ℕ → ℕ) :
    ((ProgressionSmallSieve.progressionSurvivors N z b step a).filter (fun j : ℕ => (j : ZMod u) = e)).card =
      ((ProgressionSmallSieve.progressionSurvivors J z b step a).filter (fun j : ℕ => (j : ZMod u) = e)).card+
        ((sieveTail J N z b step a).filter (fun j : ℕ => (j : ZMod u) = e)).card := by
  classical
  have hset : (ProgressionSmallSieve.progressionSurvivors N z b step a).filter (fun j : ℕ => (j : ZMod u) = e) =
      (ProgressionSmallSieve.progressionSurvivors J z b step a).filter (fun j : ℕ => (j : ZMod u) = e) ∪
        (sieveTail J N z b step a).filter (fun j : ℕ => (j : ZMod u) = e) := by
    ext j
    simp only [Finset.mem_filter,ProgressionSmallSieve.progressionSurvivors,sieveTail,
      SievePartition.mem_survivors,Finset.mem_range,Finset.mem_Ico,Finset.mem_union]
    constructor
    · rintro ⟨⟨hj,ha⟩,he⟩
      by_cases hh : j < J
      · exact Or.inl ⟨⟨hh,ha⟩,he⟩
      · exact Or.inr ⟨⟨⟨by omega,hj⟩,ha⟩,he⟩
    · rintro (⟨⟨hj,ha⟩,he⟩ | ⟨⟨⟨_,hj⟩,ha⟩,he⟩)
      · exact ⟨⟨lt_of_lt_of_le hj hJN,ha⟩,he⟩
      · exact ⟨⟨hj,ha⟩,he⟩
  rw [hset,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro j hj ht
  have hjJ := Finset.mem_range.mp (SievePartition.mem_survivors.mp (Finset.mem_filter.mp hj).1).1
  have hJj := (Finset.mem_Ico.mp (SievePartition.mem_survivors.mp (Finset.mem_filter.mp ht).1).1).1
  omega

theorem residue_count_difference (J N z u : ℕ) [NeZero u] (hJN : J ≤ N)
    (e : ZMod u) (b : ℤ) (step : ℕ) (a : ℕ → ℕ) :
    |(((ProgressionSmallSieve.progressionSurvivors N z b step a).filter (fun j : ℕ => (j : ZMod u) = e)).card : ℝ)-
      (((ProgressionSmallSieve.progressionSurvivors J z b step a).filter (fun j : ℕ => (j : ZMod u) = e)).card : ℝ)| =
      ((sieveTail J N z b step a).filter (fun j : ℕ => (j : ZMod u) = e)).card := by
  rw [residue_survivor_card_split J N z u hJN e b step a,Nat.cast_add,add_sub_cancel_left,
    abs_of_nonneg (Nat.cast_nonneg _)]

end ErdosInverseTail

end J970

end OAI
end U44_3

section U44_4
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma modFive_contour_parameter_bound {a C D y : ℝ}
    (ha : 0 < a) (ha4 : a ≤ 1 / 4) (hC : 0 < C) (hD : 0 < D) (hy : 2 ≤ y) :
    4 * Real.pi * C * Real.log (Real.exp y + 2) ^ 2 *
        (Real.exp (y ^ 2)) ^ (1 - a / Real.log (Real.exp y + 2)) +
      4 * C * Real.log (Real.exp y + 2) ^ 2 *
        (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / (Real.exp y) ^ 2 +
      2 * (1 / (1 / y ^ 2) + D) *
        (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / Real.exp y ≤
      (16 * Real.pi * C + 16 * C + 2 * (1 + D)) * y ^ 2 *
        Real.exp (y ^ 2 + 1 - a * y / 2) := by
  have hyp : 0 < y := by linarith
  obtain ⟨_, hHlo, hHhi⟩ := modFive_perron_height hy
  have hHpos : 0 < Real.log (Real.exp y + 2) := hyp.trans_le hHlo
  have hHsq : Real.log (Real.exp y + 2) ^ 2 ≤ 4 * y ^ 2 := by
    convert pow_le_pow_left₀ hHpos.le hHhi 2 using 1; ring
  have hleft := modFive_perron_left_power ha.le hyp hHpos hHhi
  have hright := modFive_perron_right_power hyp
  have hheight : (Real.exp y) ^ 2 = Real.exp (2 * y) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  let F := Real.exp (y ^ 2 + 1 - a * y / 2)
  have hF : 0 ≤ F := (Real.exp_pos _).le
  have h1 : 4 * Real.pi * C * Real.log (Real.exp y + 2) ^ 2 *
      (Real.exp (y ^ 2)) ^ (1 - a / Real.log (Real.exp y + 2)) ≤
        (16 * Real.pi * C * y ^ 2) * F := by
    have hp : (Real.exp (y ^ 2)) ^ (1 - a / Real.log (Real.exp y + 2)) ≤ F :=
      hleft.trans (Real.exp_le_exp.mpr (by linarith))
    have hc : 4 * Real.pi * C * Real.log (Real.exp y + 2) ^ 2 ≤
        16 * Real.pi * C * y ^ 2 := by
      convert mul_le_mul_of_nonneg_left hHsq
        (by positivity : 0 ≤ 4 * Real.pi * C) using 1; ring
    exact mul_le_mul hc hp (Real.rpow_nonneg (Real.exp_pos _).le _)
      (by positivity)
  have h2 : 4 * C * Real.log (Real.exp y + 2) ^ 2 *
      (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / (Real.exp y) ^ 2 ≤
        (16 * C * y ^ 2) * F := by
    have he : Real.exp (y ^ 2 + 1 - 2 * y) ≤ F := by
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [hright, hheight, mul_div_assoc, ← Real.exp_sub]
    have hc : 4 * C * Real.log (Real.exp y + 2) ^ 2 ≤ 16 * C * y ^ 2 := by
      convert mul_le_mul_of_nonneg_left hHsq (by positivity : 0 ≤ 4 * C)
        using 1; ring
    exact mul_le_mul hc
      he (Real.exp_pos _).le (by positivity)
  have h3 : 2 * (1 / (1 / y ^ 2) + D) *
      (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / Real.exp y ≤
        (2 * (1 + D) * y ^ 2) * F := by
    have he : Real.exp (y ^ 2 + 1 - y) ≤ F := by
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [one_div_one_div, hright, mul_div_assoc, ← Real.exp_sub]
    have hysq : 1 ≤ y ^ 2 := by nlinarith
    have hc : 2 * (y ^ 2 + D) ≤ 2 * (1 + D) * y ^ 2 := by
      nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hysq)]
    exact mul_le_mul hc
      he (Real.exp_pos _).le (by positivity)
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp [F]; ring)

theorem modFive_smoothed_decay_exp_square : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ y : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      (∀ n : ℕ, Real.exp (y ^ 2) ≠ (n : ℝ)) →
      ‖modFiveSmoothedPsi χ (Real.exp (y ^ 2))‖ ≤ Real.exp (y ^ 2 - c * y) := by
  obtain ⟨a, C, D, ha, ha4, hC, hD, hbound⟩ := modFive_smoothed_contour_bound
  let c := a / 4
  let K := 16 * Real.pi * C + 16 * C + 2 * (1 + D)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), modFive_perron_polynomial_absorption K c hc]
    with y hy hpoly χ hχ hxnat
  have hyp : 0 < y := by linarith
  have hδ : 0 < 1 / y ^ 2 := by positivity
  have hδ1 : 1 / y ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hx1 : 1 ≤ Real.exp (y ^ 2) := Real.one_le_exp (sq_nonneg y)
  have hmain := hbound χ hχ (Real.exp y) (Real.exp (y ^ 2)) (1 / y ^ 2)
    (modFive_perron_height hy).1 hx1 hδ hδ1 hxnat
  have hnum := modFive_contour_parameter_bound ha ha4 hC hD hy
  apply (hmain.trans hnum).trans
  have he : K * y ^ 2 * Real.exp (y ^ 2 + 1 - a * y / 2) =
      (K * y ^ 2 * Real.exp (1 - c * y)) * Real.exp (y ^ 2 - c * y) := by
    have hexp : y ^ 2 + 1 - a * y / 2 = (1 - c * y) + (y ^ 2 - c * y) := by
      dsimp [c]
      ring
    rw [hexp, Real.exp_add]
    ring
  change K * y ^ 2 * Real.exp (y ^ 2 + 1 - a * y / 2) ≤ _
  rw [he]
  exact (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq (one_mul _)

theorem modFive_smoothed_decay : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      (∀ n : ℕ, x ≠ (n : ℝ)) →
      ‖modFiveSmoothedPsi χ x‖ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hbound⟩ := modFive_smoothed_decay_exp_square
  refine ⟨c, hc, ?_⟩
  have hcomp := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually hbound
  filter_upwards [hcomp, eventually_ge_atTop (1 : ℝ)] with x hmain hx χ hχ hxnat
  dsimp only [Function.comp_def] at hmain
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hs : Real.sqrt (Real.log x) ^ 2 = Real.log x :=
    Real.sq_sqrt (Real.log_nonneg hx)
  have hb := hmain χ hχ (by simpa only [hs, Real.exp_log hxpos] using hxnat)
  simpa only [hs, Real.exp_log hxpos, sub_eq_add_neg, Real.exp_add,
    neg_mul] using hb

end TwoPointCorrelations

end OAI
end U44_4

section U44_5
namespace OAI

namespace TwoPointCorrelations

private lemma four_terms {b e a c d f : ℕ} (hb : 4≤b)
    (ha : a≤b^e) (hc : c≤b^e) (hd : d≤b^e) (hf : f≤b^e) :
    a+c+d+f≤b^(e+1) := by
  rw [pow_succ]
  have hh := Nat.mul_le_mul_left (b^e) hb
  omega

lemma halasz_iteration_threshold_growth {R₀ k : ℕ} (hk : 2≤k) :
    halaszIterationThreshold R₀ k≤(R₀+k+32)^(10*k) := by
  let b := R₀+k+32
  have hb : 32≤b := by omega
  have hb1 : 1≤b := by omega
  have hkb : k≤b := by omega
  have hRb : R₀≤b := by omega
  have h3 : 1≤b^3 := Nat.one_le_pow _ _ hb1
  have hm : 2*(k^2*k)+1≤b^4 := by
    have hk3 : k^2*k≤b^3 := by simpa [pow_succ] using Nat.pow_le_pow_left hkb 3
    have hfour : b^3*3≤b^3*b := Nat.mul_le_mul_left _ (by omega)
    rw [← pow_succ] at hfour
    change b^3*3≤b^4 at hfour
    omega
  have hm2 : (2*(k^2*k)+1)^2≤b^8 := by
    simpa [← pow_mul] using Nat.pow_le_pow_left hm 2
  have hbe : b≤b^8 := by simpa using pow_le_pow_right₀ hb1 (by decide : 1≤8)
  have hT : halaszIterationRootThreshold R₀ k≤b^9 := by
    exact four_terms (by omega) (hRb.trans hbe) hm2 (hkb.trans hbe)
      ((show 2≤b by omega).trans hbe)
  have hp : (halaszIterationRootThreshold R₀ k)^k≤b^(9*k) := by
    simpa [← pow_mul] using Nat.pow_le_pow_left hT k
  have hs : (4*k^2)^2≤b^8 := by
    have hkk := Nat.pow_le_pow_left hkb 2
    have hb2 : 4≤b^2 := by nlinarith
    have hmul := Nat.mul_le_mul hb2 hkk
    have ht : 4*k^2≤b^4 := by simpa [← pow_add] using hmul
    simpa [← pow_mul] using Nat.pow_le_pow_left ht 2
  have hs' : (4*k^2)^2≤b^(9*k) := hs.trans (pow_le_pow_right₀ hb1 (by omega))
  have htwo : 2^k≤b^(9*k) := (Nat.pow_le_pow_left (by omega : 2≤b) k).trans
    (pow_le_pow_right₀ hb1 (by omega))
  have hone : 1≤b^(9*k) := Nat.one_le_pow _ _ hb1
  exact (four_terms (by omega) hp hs' htwo hone).trans
    (pow_le_pow_right₀ hb1 (by omega))

lemma halasz_iteration_base_growth {R₀ k : ℕ} (hk : 2≤k) :
    halaszIterationBase R₀ k≤(R₀+k+32)^(11*k^3) := by
  let b := R₀+k+32
  have hb : 32≤b := by omega
  have hb1 : 1≤b := by omega
  have hkb : k≤b := by omega
  have hk1 : 1≤k := by omega
  have hk3 : k≤k^3 := by simpa using pow_le_pow_right₀ hk1 (by decide : 1≤3)
  have htri : k*(k-1)/2≤k^2 := (Nat.div_le_self _ _).trans (by
    simpa [pow_two] using Nat.mul_le_mul_left k (Nat.sub_le k 1))
  have hK : k+k*(k-1)/2≤k^2 := by
    have he := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one k)
    have hsub : k*(k-1)=k^2-k := by
      rw [Nat.mul_sub_left_distrib,pow_two,mul_one]
    rw [hsub] at he ⊢
    have hkk : k≤k^2 := by simpa using pow_le_pow_right₀ hk1 (by decide : 1≤2)
    omega
  have hH : (halaszIterationThreshold R₀ k)^(k+k*(k-1)/2)≤b^(10*k^3) := by
    have hh := Nat.pow_le_pow_left (halasz_iteration_threshold_growth (R₀ := R₀) hk) (k+k*(k-1)/2)
    rw [← pow_mul] at hh
    apply hh.trans (pow_le_pow_right₀ hb1 _)
    nlinarith
  have hfact : k.factorial≤b^(10*k^3) := (Nat.factorial_le_pow k).trans
    ((Nat.pow_le_pow_left hkb k).trans (pow_le_pow_right₀ hb1 (by omega)))
  have h3 : 1≤b^3 := Nat.one_le_pow _ _ hb1
  have hm : 2*(k^2*k)+1≤b^4 := by
    have hk3b : k^2*k≤b^3 := by simpa [pow_succ] using Nat.pow_le_pow_left hkb 3
    have hfour : b^3*3≤b^3*b := Nat.mul_le_mul_left _ (by omega)
    rw [← pow_succ] at hfour
    change b^3*3≤b^4 at hfour
    omega
  have hstep : 2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)≤b^(10*k^3) := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (show 2≤b by omega) hm) (Nat.pow_le_pow_left hkb k))
      (Nat.pow_le_pow_left hb (k*(k-1)/2))
    have hh' : 2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)≤b^(5+k+k*(k-1)/2) := by
      convert hh using 1
      simp only [pow_add,pow_succ]
      ring
    apply hh'.trans (pow_le_pow_right₀ hb1 _)
    have hk2 : k^2≤k^3 := pow_le_pow_right₀ hk1 (by decide : 2≤3)
    have hk32 : 2≤k^3 := (show 2≤k from hk).trans hk3
    omega
  have hone : 1≤b^(10*k^3) := Nat.one_le_pow _ _ hb1
  exact (four_terms (by omega) hfact hH hstep hone).trans
    (pow_le_pow_right₀ hb1 (by nlinarith))

theorem halasz_selected_constant_growth {R₀ k : ℕ} (hk : 2≤k) :
    halaszIterationConstant R₀ k (10*k)≤(R₀+k+32)^(256*k^4) := by
  let b := R₀+k+32
  have hb : 32≤b := by omega
  have hb1 : 1≤b := by omega
  have hk1 : 1≤k := by omega
  have h1 := Nat.pow_le_pow_left (halasz_iteration_base_growth (R₀ := R₀) hk) (10*k+1)
  have h2 := Nat.pow_le_pow_left hb (k*(10*k)*(10*k+1))
  have hmul := Nat.mul_le_mul h1 h2
  unfold halaszIterationConstant
  apply hmul.trans
  rw [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ hb1
  have h34 : k^3≤k^4 := pow_le_pow_right₀ hk1 (by decide : 3≤4)
  have h24 : k^2≤k^4 := pow_le_pow_right₀ hk1 (by decide : 2≤4)
  have he : 11*k^3*(10*k+1)+k*(10*k)*(10*k+1)=110*k^4+111*k^3+10*k^2 := by ring
  rw [he]
  omega

end TwoPointCorrelations

end OAI
end U44_5

section U44_6
namespace OAI

namespace TwoPointCorrelations

theorem halasz_classical_mean_value : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤k → ∀ n N : ℕ, 1≤N →
    (halaszVinogradovCount ((n+1)*k) k N:ℝ) ≤
      (halaszIterationConstant R₀ k n:ℝ)*(N:ℝ)^(halaszClassicalExponent k n) := by
  obtain ⟨R₀,hstep⟩ := halasz_normalized_classical_step
  refine ⟨R₀,?_⟩
  intro k hk n
  have hk0 : 0<k := by omega
  induction n with
  | zero =>
    intro N hN
    simp only [Nat.zero_add,one_mul,halasz_classical_exponent_zero,
      Real.rpow_natCast,halasz_iteration_constant_zero]
    have hf := (halasz_iteration_base_bounds R₀ k).2.1
    have hnat : halaszVinogradovCount k k N≤halaszIterationBase R₀ k*N^k := by
      calc
        _ ≤ N^k*k.factorial := halasz_vinogradov_diagonal_bound (N := N) (le_refl k)
        _ ≤ N^k*halaszIterationBase R₀ k := Nat.mul_le_mul_left _ hf
        _ = _ := Nat.mul_comm _ _
    exact_mod_cast hnat
  | succ n ih =>
    intro N hN
    by_cases hsmall : N≤halaszIterationThreshold R₀ k
    · have hd := (halasz_classical_defect_bounds hk0 (n+1)).1
      have he : ((2*((n+1+1)*k):ℕ):ℝ)≤
          halaszClassicalExponent k (n+1)+(halaszTotalDegree k:ℝ) := by
        unfold halaszClassicalExponent
        push_cast
        linarith
      have hh := halasz_small_moment (s := (n+1+1)*k) (k := k)
        (K := halaszTotalDegree k) hN hsmall he
      have hB : (halaszIterationThreshold R₀ k)^(halaszTotalDegree k)≤
          halaszIterationConstant R₀ k (n+1) :=
        (halasz_iteration_base_bounds R₀ k).2.2.1.trans
          (halasz_iteration_constant_ge_base R₀ k (n+1))
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hlarge : halaszIterationThreshold R₀ k<N := by omega
      obtain ⟨hpow,hsize,hR0,hmany,hkR⟩ := halasz_iteration_scale hk hlarge
      have hs : 0<(n+1)*k := Nat.mul_pos (by omega) hk0
      have he0 : 0≤halaszClassicalExponent k n :=
        (show (0:ℝ)≤k from Nat.cast_nonneg _).trans
          (halasz_classical_exponent_bounds hk0 n).1
      have hh := hstep ((n+1)*k) k N (halaszIterationConstant R₀ k n:ℝ)
        (halaszClassicalExponent k n) hs hk hpow hsize hR0 hmany hkR
        (Nat.cast_nonneg _) he0 (halasz_classical_exponent_bounds hk0 n).2
        (ih (N/halaszRootScale N k+1) (Nat.le_add_left 1 _))
      rw [halasz_classical_exponent_normalization hk0 n] at hh
      rw [show k+(n+1)*k=(n+1+1)*k by ring] at hh
      have hcoef : (halaszIterationConstant R₀ k n:ℝ)*
          (2*(2*(k^2*k)+1)*(k:ℝ)^k*32^(halaszStepExponent ((n+1)*k) k)) ≤
          (halaszIterationConstant R₀ k (n+1):ℝ) := by
        exact_mod_cast halasz_iteration_constant_step R₀ k n
      exact hh.trans (mul_le_mul_of_nonneg_right hcoef
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end TwoPointCorrelations

end OAI
end U44_6

section U44_7
namespace OAI

namespace TwoPointCorrelations

open Complex ArithmeticFunction Filter
open scoped BigOperators Classical Topology  ArithmeticFunction.Moebius

variable {q : ℕ} [NeZero q]

lemma mrt_character_inverse_real_majorant (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤
      ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
  have hm := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hb : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) := by
    have hh := (LSeriesSummable_one_iff.mpr
      (show 1 < (s.re : ℂ).re by simpa using hs)).norm
    convert hh using 1
    funext n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (show s.re ≠ 0 by linarith)]
    · simp [hn]
  have heq := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hne := χ.LSeries_ne_zero_of_one_lt_re hs
  have hi : (LSeries (fun n => χ (n : ZMod q)) s)⁻¹ =
      LSeries (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s := by
    apply mul_left_cancel₀ hne
    simpa only [mul_inv_cancel₀ hne, Pi.mul_def] using heq.symm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, hi]
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term
        (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hm.norm
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
      apply Summable.tsum_le_tsum (fun n => ?_) hm.norm hb
      rw [LSeries.norm_term_eq]
      split_ifs with hn
      · exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      · exact div_le_div_of_nonneg_right (mrtCharacter_twisted_moebius_norm χ n)
          (Real.rpow_nonneg n.cast_nonneg _)

theorem mrt_moving_center_inverse : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        ‖(DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))⁻¹‖ ≤ 1 / r := by
  have he := tendsto_sub_mul_tsum_nat_rpow.eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨ε, hε, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨min (ε / 4) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro r hr hrr q _ χ t
  have hrε : r ≤ ε / 4 := hrr.trans (min_le_left _ _)
  have hnear : (1 + 2 * r : ℝ) ∈ Metric.ball 1 ε := by
    rw [Metric.mem_ball, Real.dist_eq, show 1 + 2 * r - 1 = 2 * r by ring,
      abs_of_pos (by positivity : 0 < 2 * r)]
    linarith
  have hright : 1 + 2 * r ∈ Set.Ioi (1 : ℝ) := by simp; linarith
  have ht := hlocal ⟨hnear, hright⟩
  have hs : 1 < (mrtMovingPoint r t 0).re := by simp [mrtMovingPoint]; linarith
  have hb := mrt_character_inverse_real_majorant χ hs
  have hre : (mrtMovingPoint r t 0).re = 1 + 2 * r := by simp [mrtMovingPoint]
  rw [hre] at hb
  apply hb.trans
  apply (le_div_iff₀ hr).mpr
  change (1 + 2 * r - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 2 * r)) < 2 at ht
  have ht' : 2 * r * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 2 * r)) < 2 := by
    simpa only [show 1 + 2 * r - 1 = 2 * r by ring] using ht
  nlinarith only [ht']

end TwoPointCorrelations

end OAI
end U44_7

section U44_8
namespace OAI

namespace TwoPointCorrelations

open Complex Finset
open scoped BigOperators Classical

variable {q : ℕ} [NeZero q]

noncomputable def mrtMovingRealPoint (r σ : ℝ) : ℂ :=
  (((σ - 1 - 2 * r) / (3 * r) : ℝ) : ℂ)

lemma mrt_moving_real_point {r : ℝ} (hr : 0 < r) (t σ : ℝ) :
    mrtMovingPoint r t (mrtMovingRealPoint r σ) = (σ : ℂ) + Complex.I * (t : ℂ) := by
  unfold mrtMovingPoint mrtMovingRealPoint
  push_cast
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hrC]
  ring

lemma mrt_moving_real_point_norm {r σ : ℝ} (hr : 0 < r)
    (hσ : 1 - r / 4 ≤ σ) (hσ2 : σ ≤ 1 + r) :
    ‖mrtMovingRealPoint r σ‖ ≤ 3 / 4 := by
  rw [mrtMovingRealPoint, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0 < 3 * r)).mpr
    nlinarith

lemma mrt_moving_zero_physical (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) {ρ : ℂ}
    (hρ : ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t)) :
    DirichletCharacter.LFunction χ (mrtMovingPoint r t ρ) = 0 := by
  exact (div_eq_zero_iff.mp hρ.2).resolve_right (mrt_moving_point_center_ne_zero χ hr t)

lemma mrt_moving_zero_re (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) {ρ : ℂ}
    (hρ : ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t)) : ρ.re < -(2 / 3 : ℝ) := by
  have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
  have hn := mrt_moving_point_ne_one hr ht (hρn.trans (by norm_num))
  have hzero := mrt_moving_zero_physical χ hr hρ
  by_contra! hh
  have hσ : 1 ≤ (mrtMovingPoint r t ρ).re := by
    simp only [mrtMovingPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    nlinarith
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) hσ hzero

lemma mrt_moving_zero_term_nonneg (χ : DirichletCharacter ℂ q)
    {r t σ : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hσ : 1 < σ)
    {ρ : ℂ} (hρ : ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t)) :
    0 ≤ (((analyticOrderAt (mrtMovingLFunction χ r t) ρ).toNat : ℂ) /
      (mrtMovingRealPoint r σ - ρ)).re := by
  have hh := mrt_moving_zero_re χ hr ht hρ
  have hd : 0 ≤ (mrtMovingRealPoint r σ - ρ).re := by
    simp only [Complex.sub_re, mrtMovingRealPoint, Complex.ofReal_re]
    have hfrac : -(2 / 3 : ℝ) ≤ (σ - 1 - 2 * r) / (3 * r) := by
      apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
      nlinarith
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)

theorem mrt_moving_neg_logderiv (χ : DirichletCharacter ℂ q)
    {r t B σ : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B)
    (hσ : 1 < σ) (hσ2 : σ ≤ 1 + r) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        mrtCharacterLogDerivativeConstant * B / (3 * r) := by
  let f := mrtMovingLFunction χ r t
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  have hz := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rw [mrt_moving_real_point hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hfn : f (mrtMovingRealPoint r σ) ≠ 0 :=
    div_ne_zero hn (mrt_moving_point_center_ne_zero χ hr t)
  have he := mrt_disk_logderiv f hf h0 hB hg hz hfn
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have hs : 0 ≤ ∑ ρ ∈ (mrtDiskZeros_finite f hf h0).toFinset,
      (((analyticOrderAt f ρ).toNat : ℂ) / (mrtMovingRealPoint r σ - ρ)).re := by
    apply sum_nonneg
    intro ρ hρ
    exact mrt_moving_zero_term_nonneg χ hr ht hσ
      ((mrtDiskZeros_finite f hf h0).mem_toFinset.mp hρ)
  rw [Complex.sub_re, Complex.re_sum] at hlow
  rw [mrt_moving_logderiv_eq χ hr ht (hz.trans (by norm_num)) hn,
    mrt_moving_real_point hr] at hlow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  simp only [neg_div, Complex.neg_re]
  apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
  nlinarith only [hlow, hs]

end TwoPointCorrelations

end OAI
end U44_8

section U44_9
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

lemma mrt_character_log_height_ge_half (q : ℕ) [NeZero q] (t : ℝ) :
    1 / 2 ≤ mrtCharacterHeight q t := by
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact hlog.trans ((Real.log_le_log (by norm_num)
    (by linarith [abs_nonneg t])).trans (mrt_character_height_ge q t))

theorem mrt_character_logderiv_strip_bound : ∃ c C T : ℝ,
    0 < c ∧ 0 < C ∧ 2 < T ∧ ∀ (q : ℕ) [NeZero q],
    ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (t sigma : ℝ), T ≤ |t| →
      1 - c / mrtCharacterHeight q t ≤ sigma → sigma ≤ 2 →
      DirichletCharacter.LFunction χ ((sigma : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) ((sigma : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((sigma : ℂ) + Complex.I * (t : ℂ))‖ ≤
          C * mrtCharacterHeight q t ^ 2 := by
  obtain ⟨c0, hc0, T0, hT0, hfree0⟩ := mrt_character_nonprincipal_high_zero_free
  let c := min c0 (1 / 4)
  have hc : 0 < c := lt_min hc0 (by norm_num)
  have hcsmall : c ≤ 1 / 4 := min_le_right _ _
  have hfree : ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ t beta : ℝ, T0 ≤ |t| → 1 - c / mrtCharacterHeight q t ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    intro q _ χ hχ t beta ht hb
    apply hfree0 q χ hχ t beta ht
    have hd := div_le_div_of_nonneg_right (min_le_left c0 (1 / 4))
      (mrt_character_height_pos q t).le
    linarith
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let A := Real.log (4 * mrtCharacterInverseConstant) / Real.log 2 + 1
  have hA : 0 < A := by
    have hK : 1 ≤ mrtCharacterInverseConstant := by
      unfold mrtCharacterInverseConstant
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
    have hlog : 0 ≤ Real.log (4 * mrtCharacterInverseConstant) := Real.log_nonneg (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [A]
    positivity
  let C := A * (2 * mrtCharacterLogDerivativeConstant + 6 * P / c)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hA (add_pos (mul_pos (by norm_num) mrtCharacterLogDerivativeConstant_pos)
      (div_pos (mul_pos (by norm_num) hP) hc))
  refine ⟨c / 4, C, T0 + 2, by positivity, hC, by linarith, ?_⟩
  intro q _ χ hχ t sigma ht hsigma hsigma2
  let H := mrtCharacterHeight q t
  have hH : 0 < H := mrt_character_height_pos q t
  have hHhalf : 1 / 2 ≤ H := mrt_character_log_height_ge_half q t
  have hsigma' : 1 - c / (4 * H) ≤ sigma := by
    have he : (c / 4) / H = c / (4 * H) := by ring
    change 1 - (c / 4) / H ≤ sigma at hsigma
    rwa [he] at hsigma
  have hsmall : c / (4 * H) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * H)).mpr
    nlinarith
  have hsigmalow : 7 / 8 ≤ sigma := by linarith
  have hne : DirichletCharacter.LFunction χ ((sigma : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    apply hfree q χ hχ t sigma (by linarith)
    have hi : c / (4 * H) ≤ c / H :=
      div_le_div_of_nonneg_left hc.le hH (by linarith)
    linarith
  refine ⟨hne, ?_⟩
  let z := mrtCharacterRealDiskPoint sigma
  have hz : ‖z‖ ≤ 3 / 4 := by
    rw [show z = mrtCharacterRealDiskPoint sigma from rfl, mrtCharacterRealDiskPoint,
      Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  have hp : DirichletCharacter.LFunction χ (mrtCharacterPhysicalPoint t z) ≠ 0 := by
    rwa [mrtCharacterPhysicalPoint_real]
  have hn : mrtCharacterNormalizedLFunction χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have hd : ∀ rho ∈ mrtCharacterNormalizedZeros χ t, c / (6 * H) ≤ ‖z - rho‖ := by
    intro rho hrho
    exact mrt_character_zero_distance_of_strip hc χ (hfree q χ hχ) t sigma ht hsigma' hrho
  have he := mrt_character_normalized_logderiv_norm χ hχ t hz hn
    (show 0 < c / (6 * H) by positivity) hd
  have hcoef : 0 ≤ mrtCharacterLogDerivativeConstant + P / (c / (6 * H)) := by
    exact add_nonneg mrtCharacterLogDerivativeConstant_pos.le (div_nonneg hP.le (by positivity))
  have hlog := mul_le_mul_of_nonneg_left (mrt_character_log_disk_growth q t) hcoef
  have htotal := he.trans hlog
  have hrecip : P / (c / (6 * H)) = (6 * P / c) * H := by field_simp
  change _ ≤ (mrtCharacterLogDerivativeConstant + P / (c / (6 * H))) * (A * H) at htotal
  rw [hrecip] at htotal
  have hlinear : H ≤ 2 * H ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlinear
    (mul_nonneg hA.le mrtCharacterLogDerivativeConstant_pos.le)
  have htotal' : ‖deriv (mrtCharacterNormalizedLFunction χ t) z /
      mrtCharacterNormalizedLFunction χ t z‖ ≤ C * H ^ 2 := by
    dsimp [C]
    nlinarith only [htotal, hmul]
  rw [mrtCharacterNormalized_logderiv_eq χ hχ t z hp, norm_mul,
    mrtCharacterPhysicalPoint_real] at htotal'
  norm_num at htotal'
  apply (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans
  simpa only [norm_div] using htotal'

end TwoPointCorrelations

end OAI
end U44_9

section U44_10
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

lemma mrt_character_height_half (q : ℕ) [NeZero q] (t : ℝ) :
    (1 / 2 : ℝ) ≤ mrtCharacterHeight q t := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact hlog2.trans ((Real.log_le_log (by norm_num)
    (by linarith [abs_nonneg t])).trans (mrt_character_height_ge q t))

lemma mrt_real_shift_norm {delta t : ℝ} (hd : 0 ≤ delta) :
    ‖((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)‖ ≤ 1 + delta + |t| := by
  calc
    _ ≤ |(((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)).re| +
        |(((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = _ := by simp [abs_of_nonneg (show 0 ≤ 1 + delta by linarith)]

lemma mrt_real_shift_inv_norm {delta t : ℝ} (ht : t ≠ 0) :
    ‖((((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)) - 1)⁻¹‖ ≤ 1 / |t| := by
  rw [norm_inv, one_div]
  apply inv_anti₀ (abs_pos.mpr ht)
  have hh := Complex.abs_im_le_norm
    ((((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)) - 1)
  simpa using hh

lemma mrt_quadratic_zero_cost {C Z Q H : ℝ}
    (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hQ : 1 ≤ Q) (hH : 1 / 2 ≤ H) :
    4 * Z + 4 * C * H + 3072 * Q + H ≤ (8 * Z + 4 * C + 6200) * (Q * H) := by
  have hH0 : 0 ≤ H := le_trans (by norm_num) hH
  have hQH : H ≤ Q * H := by nlinarith only [hQ, hH0]
  have hQHhalf : 1 / 2 ≤ Q * H := hH.trans hQH
  have hCH := mul_le_mul_of_nonneg_left hQH hC
  have hZH := mul_le_mul_of_nonneg_left hQHhalf hZ
  have hQH' : Q ≤ 2 * (Q * H) := by nlinarith only [hH, hQ]
  nlinarith only [hQH, hQHhalf, hCH, hZH, hQH']

lemma mrt_quadratic_zero_combine {a b d Z C Q H delta eps D : ℝ}
    (hpos : 0 ≤ 3 * a + 4 * b + d)
    (ha : a ≤ Z + 1 / delta) (hb : b ≤ C * H - 1 / (delta + eps))
    (hd : d ≤ Z + 3072 * Q + H)
    (hcost : 4 * Z + 4 * C * H + 3072 * Q + H ≤ D * (Q * H)) :
    0 ≤ 3 / delta + D * (Q * H) - 4 / (delta + eps) := by
  calc
    0 ≤ 3 * a + 4 * b + d := hpos
    _ ≤ 3 * (Z + 1 / delta) + 4 * (C * H - 1 / (delta + eps)) +
        (Z + 3072 * Q + H) := add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
        (mul_le_mul_of_nonneg_left hb (by norm_num))) hd
    _ = 3 / delta + (4 * Z + 4 * C * H + 3072 * Q + H) -
        4 / (delta + eps) := by ring
    _ ≤ 3 / delta + D * (Q * H) - 4 / (delta + eps) :=
      sub_le_sub_right (add_le_add_right hcost _) _

theorem mrt_quadratic_bounded_height_zero_free (T : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ t beta : ℝ, |t| ≤ T →
        1 - c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ beta →
        DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := mrt_character_logderiv_growth_constant
  obtain ⟨Z, hZ, hzeta⟩ := mrt_zeta_neg_logderiv_bounded (2 * |T| + 3)
  let D := 8 * Z + 4 * C + 6200
  have hDlarge : 6200 ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := by linarith
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b / 4, by positivity, ?_⟩
  intro q _ χ hχ hχsq t beta ht hbeta hzero
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq
  let Q : ℝ := (q : ℝ) ^ 2
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith only [hq]
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  let H := mrtCharacterHeight q t
  have hHhalf : (1 / 2 : ℝ) ≤ H := mrt_character_height_half q t
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) hHhalf
  let delta := b / (Q * H)
  have hd : 0 < delta := by dsimp [delta]; positivity
  have hdeq : delta = 1 / (10 * D * (Q * H)) := by dsimp [delta, b]; field_simp
  have hdsmall : delta ≤ 1 / (3072 * Q) := by
    rw [hdeq]
    apply one_div_le_one_div_of_le (by positivity)
    have hDH : 3072 ≤ 10 * D * H := by
      nlinarith only [hDlarge, hHhalf,
        mul_nonneg (show 0 ≤ D - 6200 by linarith only [hDlarge])
          (show 0 ≤ H - 1 / 2 by linarith only [hHhalf])]
    have hm := mul_le_mul_of_nonneg_right hDH hQ0.le
    nlinarith only [hm]
  have hd1 : delta < 1 := by
    have hh : 1 / (3072 * Q) ≤ (1 / 3072 : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 3072 * Q)).mpr
      nlinarith
    linarith
  have hbeta1 : beta < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let eps := 1 - beta
  have he : 0 ≤ eps := by dsimp [eps]; linarith
  have heu : eps ≤ delta / 4 := by
    change 1 - (b / 4) / (Q * H) ≤ beta at hbeta
    have heq : (b / 4) / (Q * H) = (b / (Q * H)) / 4 := by ring
    rw [heq] at hbeta
    dsimp only [eps, delta]
    linarith
  by_cases htiny : |t| ≤ 1 / (3072 * Q)
  · apply mrt_quadratic_near_one_nonzero χ hχ hχsq (s := (beta : ℂ) + I * (t : ℂ)) _ hzero
    have hn := Complex.norm_le_abs_re_add_abs_im ((beta : ℂ) + I * (t : ℂ) - 1)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, zero_add, one_mul, Complex.one_im] at hn
    rw [abs_of_nonpos (by linarith : beta - 1 ≤ 0)] at hn
    have htwice : 2 * (1 / (3072 * Q)) = 1 / (1536 * Q) := by
      field_simp
      norm_num
    change ‖(beta : ℂ) + I * (t : ℂ) - 1‖ ≤ 1 / (1536 * Q)
    dsimp only [eps] at heu
    have hrpos : 0 ≤ 1 / (3072 * Q) := by positivity
    linarith only [hn, heu, htiny, hdsmall, htwice, hrpos]
  have ht0 : t ≠ 0 := by
    intro heq
    apply htiny
    rw [heq, abs_zero]
    positivity
  have hlarge : 1 / |2 * t| ≤ 3072 * Q := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * |t|)).mpr
    have hu := (div_lt_iff₀ (by positivity : 0 < 3072 * Q)).mp (lt_of_not_ge htiny)
    nlinarith only [hu]
  have hnorm0 : ‖((1 + delta : ℝ) : ℂ)‖ ≤ 2 * |T| + 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + delta)]
    linarith [abs_nonneg T]
  have hz := hzeta ((1 + delta : ℝ) : ℂ) (by simp; linarith) hnorm0 (by
    intro heq; have := congrArg Complex.re heq; simp at this; linarith)
  have hinv : ‖(((1 + delta : ℝ) : ℂ) - 1)⁻¹‖ = 1 / delta := by
    rw [show ((1 + delta : ℝ) : ℂ) - 1 = (delta : ℂ) by push_cast; ring]
    simp [norm_inv, abs_of_pos hd, one_div]
  rw [hinv] at hz
  let s₂ : ℂ := ((1 + delta : ℝ) : ℂ) + I * ((2 * t : ℝ) : ℂ)
  have hs₂ : 1 < s₂.re := by dsimp [s₂]; simp; linarith
  have hnorm₂ : ‖s₂‖ ≤ 2 * |T| + 3 := by
    have hh := mrt_real_shift_norm (t := 2 * t) hd.le
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    have htt := ht.trans (le_abs_self T)
    dsimp only [s₂]
    linarith
  have hz₂ := hzeta s₂ hs₂.le hnorm₂ (by intro h; rw [h] at hs₂; norm_num at hs₂)
  have hi₂ := mrt_real_shift_inv_norm (delta := delta)
    (show (2 * t : ℝ) ≠ 0 from mul_ne_zero (by norm_num) ht0)
  have hp₂ := mrt_character_principal_neg_logderiv_re (q := q) hs₂
  have hsquare : (-deriv (DirichletCharacter.LFunction (χ ^ 2)) s₂ /
      DirichletCharacter.LFunction (χ ^ 2) s₂).re ≤ Z + 3072 * Q + H := by
    rw [hχsq]
    have hlogq := mrt_character_log_modulus_le_height q t
    change _ ≤ Z + 3072 * Q + mrtCharacterHeight q t
    dsimp only [s₂] at hz₂ hp₂ ⊢
    linarith
  have hbetalow : 3 / 4 ≤ beta := by dsimp [eps] at heu; linarith
  have hc := (hchar q χ hχ t (1 + delta) (by linarith) (by linarith)).2
    beta hbetalow hbeta1.le hzero
  have hdist : 1 + delta - beta = delta + eps := by dsimp [eps]; ring
  rw [hdist] at hc
  have hp := mrtCharacter_logderiv_positivity χ (σ := 1 + delta) (by linarith) t
  have hcost : 4 * Z + 4 * C * H + 3072 * Q + H ≤ D * (Q * H) :=
    mrt_quadratic_zero_cost hC.le hZ hQ hHhalf
  have hpos : 0 ≤ 3 / delta + D * (Q * H) - 4 / (delta + eps) := by
    exact mrt_quadratic_zero_combine hp hz hc hsquare hcost

  exact (not_lt_of_ge hpos)
    (mrt_character_zero_free_arithmetic hD (mul_pos hQ0 hH) hdeq he heu)

end TwoPointCorrelations

end OAI
end U44_10

section U44_11
namespace OAI

namespace TwoPointCorrelations

open Complex Metric Set Filter
open scoped Topology

theorem mrt_zeta_compact_strip (B : ℝ) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ s : ℂ,
      1 - a ≤ s.re → ‖s‖ ≤ B → s ≠ 1 →
        riemannZeta s ≠ 0 ∧ ‖mrtZetaPoleCorrection s‖ ≤ C := by
  let U := |B| + 1
  obtain ⟨σ₀, hσ₀, hz⟩ := Erdos970.ZetaNoZerosInBox U
  let A := max σ₀ (1 / 2)
  have hA : A < 1 := max_lt hσ₀ (by norm_num)
  have hAh : 1 / 2 ≤ A := le_max_right _ _
  have hnon (s : ℂ) (hs : A ≤ s.re) (hn : ‖s‖ ≤ U) : riemannZeta s ≠ 0 := by
    have hi := (Complex.abs_im_le_norm s).trans hn
    have hh := hz s.im hi s.re ((le_max_left _ _).trans hs)
    simpa only [Complex.re_add_im] using hh
  obtain ⟨C₀, hC₀⟩ := Erdos970.riemannZetaLogDerivResidueBigO.bound
  have he : ∀ᶠ s : ℂ in 𝓝[({1}ᶜ)] 1, ‖mrtZetaPoleCorrection s‖ ≤ C₀ := by
    filter_upwards [hC₀] with s hs
    simpa only [mrtZetaPoleCorrection, Pi.sub_apply, Pi.neg_apply, Pi.div_apply,
      Pi.one_apply, norm_one, mul_one] using hs
  obtain ⟨r, hr, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  let K : Set ℂ := closedBall 0 U ∩ {s : ℂ | A ≤ s.re}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) U).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hE : IsCompact (K \ ball (1 : ℂ) r) := hK.diff isOpen_ball
  have hcont : ContinuousOn mrtZetaPoleCorrection (K \ ball (1 : ℂ) r) := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro heq
      apply hs.2
      rw [heq]
      exact mem_ball_self hr
    have hn : riemannZeta s ≠ 0 := hnon s hs.1.2 (by simpa using hs.1.1)
    have hd := (analyticOn_riemannZeta s hs1).deriv.continuousAt
    have hc := (differentiableAt_riemannZeta hs1).continuousAt
    exact ((hd.neg.div hc hn).sub
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs1))).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := hE.exists_bound_of_continuousOn hcont
  refine ⟨1 - A, max 0 (max C₀ C₁), by linarith, by linarith, le_max_left _ _, ?_⟩
  intro s hs hn hs1
  have hsA : A ≤ s.re := by linarith
  have hnU : ‖s‖ ≤ U := hn.trans (by dsimp [U]; linarith [le_abs_self B])
  refine ⟨hnon s hsA hnU, ?_⟩
  by_cases hsr : s ∈ ball (1 : ℂ) r
  · exact (hlocal ⟨hsr, hs1⟩).trans ((le_max_left C₀ C₁).trans (le_max_right _ _))
  · have hm : s ∈ K \ ball (1 : ℂ) r := by
      exact ⟨⟨by simpa only [mem_closedBall, dist_zero_right] using hnU, hsA⟩, hsr⟩
    exact (hC₁ s hm).trans ((le_max_right C₀ C₁).trans (le_max_right _ _))

end TwoPointCorrelations

end OAI
end U44_11

section U44_12
namespace OAI

namespace J970
open scoped Erdos970

section

namespace ErdosPrimeInputs.PrimeProductOmissions

open Finset
open NumberTheoryLean.LargePrimeDeletion SubsetPrimeSieve MertensStrong

noncomputable def reducedPrimes (z q : ℕ) : Finset ℕ := cutoffPrimes z \ q.primeFactors

lemma factor_bounds {p : ℕ} (hp : p.Prime) :
    0 < 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1), sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))⟩

lemma totient_euler (q : ℕ) : (q.totient : ℝ) = (q : ℝ) * euler q.primeFactors := by
  unfold euler
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  exact h

theorem euler_omissions_le (P : Finset ℕ) (q : ℕ) (hq : 0 < q)
    (hP : ∀ p ∈ P, p.Prime) : euler (P \ q.primeFactors) ≤ euler P * q / q.totient := by
  have hQ : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsmall : euler q.primeFactors ≤ euler (P ∩ q.primeFactors) := by
    apply prod_le_prod_of_subset_of_le_one₀ inter_subset_right
    · intro p hp
      exact (factor_bounds (hQ p hp)).1.le
    · intro p hp _
      exact (factor_bounds (hQ p hp)).2
  have hdiff : P \ (P ∩ q.primeFactors) = P \ q.primeFactors := by
    ext p
    simp
  have hprod : euler (P \ q.primeFactors) * euler (P ∩ q.primeFactors) = euler P := by
    unfold euler
    rw [← hdiff]
    exact prod_sdiff inter_subset_left
  have he : euler (P \ q.primeFactors) * euler q.primeFactors ≤ euler P :=
    (mul_le_mul_of_nonneg_left hsmall
      (euler_pos (fun p hp => hP p (mem_sdiff.mp hp).1)).le).trans_eq hprod
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have htR : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ htR).mpr
  rw [totient_euler q]
  nlinarith [mul_le_mul_of_nonneg_right he hqR.le]

lemma cutoff_euler_eq (x : ℝ) : euler (cutoffPrimes ⌊x⌋₊) = primeProduct x := by
  have hs : cutoffPrimes ⌊x⌋₊ = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_cutoffPrimes,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨hp,hle⟩
      exact ⟨⟨hp.pos,hle⟩,hp⟩
    · rintro ⟨⟨_,hle⟩,hp⟩
      exact ⟨hp,hle⟩
  unfold euler primeProduct
  rw [hs]
  simp only [one_div]

theorem prime_product_upper : ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → primeProduct x ≤ C / Real.log x := by
  obtain ⟨c,K,x₀,hc,hK,hx₀,h⟩ := prime_product_strong
  refine ⟨(K+1)*Real.exp (-Real.eulerMascheroniConstant),x₀,by positivity,hx₀,?_⟩
  intro x hx
  have hx1 : 1 < x := by linarith [hx₀.trans hx]
  have hl := Real.log_pos hx1
  have hd : Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := Real.sqrt_nonneg (Real.log x)
    nlinarith)
  have hh := (abs_le.mp (h x hx)).2
  have hu : primeProduct x / (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) ≤ K+1 := by
    nlinarith [mul_le_mul_of_nonneg_left hd hK.le]
  have hmul := (div_le_iff₀ (div_pos (Real.exp_pos _) hl)).mp hu
  simpa only [mul_div_assoc] using hmul

theorem reduced_product_upper : ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ q : ℕ, 0 < q →
      euler (reducedPrimes ⌊x⌋₊ q) ≤ C * ((q : ℝ) / q.totient) / Real.log x := by
  obtain ⟨C,x₀,hC,hx₀,h⟩ := prime_product_upper
  refine ⟨C,x₀,hC,hx₀,?_⟩
  intro x hx q hq
  have ht0 : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ euler (cutoffPrimes ⌊x⌋₊) * q / q.totient :=
      euler_omissions_le _ q hq (fun p hp => (mem_cutoffPrimes.mp hp).1)
    _ = primeProduct x * q / q.totient := by rw [cutoff_euler_eq]
    _ ≤ (C / Real.log x) * q / q.totient := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h x hx) (Nat.cast_nonneg _)) ht0
    _ = _ := by ring

end ErdosPrimeInputs.PrimeProductOmissions

end

end J970

end OAI
end U44_12

section U44_13
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma modFive_nonnat_add {x : ℝ} (hx : 0 ≤ x)
    (hxn : ∀ n : ℕ, x ≠ (n : ℝ)) (m : ℕ) :
    ∀ n : ℕ, x + m ≠ (n : ℝ) := by
  intro n he
  have hmn : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ n by linarith)
  apply hxn (n - m)
  rw [Nat.cast_sub hmn]
  linarith

lemma modFive_unsmoothing_numeric (χ : DirichletCharacter ℂ 5)
    {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) {m : ℕ} (hm : 0 < m)
    (hmlow : x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ≤ m)
    (hmhigh : (m : ℝ) ≤ 2 * (x * Real.exp (-(c / 2) * Real.sqrt (Real.log x))))
    (hsx : ‖modFiveSmoothedPsi χ x‖ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)))
    (hsy : ‖modFiveSmoothedPsi χ (x + m)‖ ≤
      (x + m) * Real.exp (-c * Real.sqrt (Real.log (x + m)))) :
    ‖modFiveTwistedPsi χ x‖ ≤
      x * (10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
  let S := Real.sqrt (Real.log x)
  let E := Real.exp (-c * S)
  let e := Real.exp (-(c / 2) * S)
  let v := x * e
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hep : 0 < e := Real.exp_pos _
  have hvp : 0 < v := mul_pos hxp hep
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith : -(c / 2) ≤ 0) hS)
  have hm2 : (m : ℝ) ≤ 2 * x := hmhigh.trans (by
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hxp.le he1) (by norm_num))
  have hy3 : x + (m : ℝ) ≤ 3 * x := by linarith
  have hyp : 0 < x + (m : ℝ) := by positivity
  have hlog : Real.log (x + m) ≤ Real.log (3 * x) :=
    Real.log_le_log hyp hy3
  have hlognonneg : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hSmono : S ≤ Real.sqrt (Real.log (x + m)) :=
    Real.sqrt_le_sqrt (Real.log_le_log hxp (le_add_of_nonneg_right (Nat.cast_nonneg m)))
  have hEmono : Real.exp (-c * Real.sqrt (Real.log (x + m))) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hSmono (neg_nonpos.mpr hc.le)
  have hybound : ‖modFiveSmoothedPsi χ (x + m)‖ ≤ (x + m) * E :=
    hsy.trans (mul_le_mul_of_nonneg_left hEmono hyp.le)
  have hquad : (x + (m : ℝ)) ^ 2 ≤ 9 * x ^ 2 := by nlinarith
  have hnum : (x + m) * ‖modFiveSmoothedPsi χ (x + m)‖ +
      x * ‖modFiveSmoothedPsi χ x‖ ≤ 10 * x ^ 2 * E := by
    have hyb := mul_le_mul_of_nonneg_left hybound hyp.le
    have hxb := mul_le_mul_of_nonneg_left hsx hxp.le
    have hqb := mul_le_mul_of_nonneg_right hquad (Real.exp_pos (-c * S)).le
    change x * ‖modFiveSmoothedPsi χ x‖ ≤ x * (x * E) at hxb
    nlinarith
  have hupper := modFive_unsmoothing_bound χ hxp hm
  have hquot : 10 * x ^ 2 * E / (m : ℝ) ≤ 10 * x ^ 2 * E / v :=
    div_le_div_of_nonneg_left (by dsimp [E]; positivity) hvp hmlow
  have htail : (m : ℝ) * Real.log (x + m) ≤ 2 * v * Real.log (3 * x) := by
    calc
      _ ≤ (m : ℝ) * Real.log (3 * x) := mul_le_mul_of_nonneg_left hlog hmp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hmhigh hlognonneg
  have hEe : E = e ^ 2 := by
    dsimp [E, e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (10 * x ^ 2 * E + (m : ℝ) ^ 2 * Real.log (x + m)) / m :=
      hupper.trans (div_le_div_of_nonneg_right (add_le_add hnum le_rfl) hmp.le)
    _ = 10 * x ^ 2 * E / m + (m : ℝ) * Real.log (x + m) := by
      field_simp
    _ ≤ 10 * x ^ 2 * E / v + 2 * v * Real.log (3 * x) := add_le_add hquot htail
    _ = _ := by
      change 10 * x ^ 2 * E / v + 2 * v * Real.log (3 * x) =
        x * (10 + 2 * Real.log (3 * x)) * e
      rw [hEe]
      dsimp [v]
      field_simp

lemma modFive_unsmoothing_scale (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ∧
      (10 + 2 * Real.log (3 * x)) *
        Real.exp (-(c / 4) * Real.sqrt (Real.log x)) ≤ 1 := by
  have hp := modFive_perron_polynomial_absorption 16 (c / 4) (by positivity)
  have hs := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually
    ((eventually_ge_atTop (max 1 (c / 2))).and hp)
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with x h hx
  let S := Real.sqrt (Real.log x)
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hS1 : 1 ≤ S := (le_max_left _ _).trans h.1
  have hSc : c / 2 ≤ S := (le_max_right _ _).trans h.1
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg hx)
  constructor
  · have he : x * Real.exp (-(c / 2) * S) = Real.exp (S ^ 2 - (c / 2) * S) := by
      rw [hSsq, sub_eq_add_neg, Real.exp_add, Real.exp_log hxp]
      congr 1
      ring_nf
    change 1 ≤ x * Real.exp (-(c / 2) * S)
    rw [he]
    apply Real.one_le_exp
    nlinarith [mul_nonneg hS0 (sub_nonneg.mpr hSc)]
  · have hlog3 : Real.log 3 ≤ 2 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hcoef : 10 + 2 * Real.log (3 * x) ≤ 16 * S ^ 2 := by
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hxp.ne']
      nlinarith [sq_nonneg (S - 1)]
    have he : Real.exp (-(c / 4) * S) ≤ Real.exp (1 - (c / 4) * S) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul hcoef he (Real.exp_pos _).le (by positivity)).trans h.2

theorem modFive_unsmoothed_decay_nonnat : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      (∀ n : ℕ, x ≠ (n : ℝ)) →
      ‖modFiveTwistedPsi χ x‖ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hs⟩ := modFive_smoothed_decay
  obtain ⟨X, hX⟩ := eventually_atTop.mp hs
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (1 : ℝ),
    modFive_unsmoothing_scale c hc] with x hxX hx hscale χ hχ hxnat
  let S := Real.sqrt (Real.log x)
  let v := x * Real.exp (-(c / 2) * S)
  let m := ⌈v⌉₊
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hv1 : 1 ≤ v := hscale.1
  have hvp : 0 < v := zero_lt_one.trans_le hv1
  have hmlo : v ≤ (m : ℝ) := Nat.le_ceil v
  have hm : 0 < m := by
    have hmp : 0 < (m : ℝ) := hvp.trans_le hmlo
    exact_mod_cast hmp
  have hmhi : (m : ℝ) ≤ 2 * v := by
    have hh : (m : ℝ) < v + 1 := Nat.ceil_lt_add_one hvp.le
    linarith
  have hys : X ≤ x + (m : ℝ) :=
    hxX.trans (le_add_of_nonneg_right (Nat.cast_nonneg m))
  have hnum := modFive_unsmoothing_numeric χ hx hc hm hmlo hmhi
    (hX x hxX χ hχ hxnat)
    (hX (x + m) hys χ hχ (modFive_nonnat_add (by linarith) hxnat m))
  have he : x * (10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 2) * S) =
      (x * Real.exp (-(c / 4) * S)) *
        ((10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 4) * S)) := by
    have harg : -(c / 2) * S = -(c / 4) * S + -(c / 4) * S := by ring
    rw [harg, Real.exp_add]
    ring
  apply hnum.trans
  change x * (10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 2) * S) ≤ _
  rw [he]
  exact (mul_le_mul_of_nonneg_left hscale.2 (by positivity)).trans_eq (mul_one _)

end TwoPointCorrelations

end OAI
end U44_13

section U44_14
namespace OAI

namespace TwoPointCorrelations

lemma halasz_classical_ratio_block {k : ℕ} (hk : 2≤k) :
    (1-1/(k:ℝ))^k≤(1/2:ℝ) := by
  have hk0 : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hq := (halasz_classical_ratio_bounds (by omega : 0<k)).1
  have hki : 0≤1/(k:ℝ) := by positivity
  have hb := one_add_mul_le_pow (show (-2:ℝ)≤1/(k:ℝ) by linarith) k
  have hb2 : (2:ℝ)≤(1+1/(k:ℝ))^k := by
    simpa only [mul_one_div_cancel hk0.ne',one_add_one_eq_two] using hb
  have hprod : (1-1/(k:ℝ))^k*(1+1/(k:ℝ))^k≤1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (mul_nonneg hq (by positivity))
    nlinarith [sq_nonneg (1/(k:ℝ))]
  have hp := pow_nonneg hq k
  nlinarith

lemma halasz_classical_defect_ten_blocks {k : ℕ} (hk : 2≤k) :
    halaszClassicalDefect k (10*k)≤(k:ℝ)^2/2048 := by
  have hkpos : 0<k := by omega
  have hq := (halasz_classical_ratio_bounds hkpos).1
  have hp := pow_le_pow_left₀ (pow_nonneg hq k) (halasz_classical_ratio_block hk) 10
  norm_num at hp
  have he : (1-1/(k:ℝ))^(10*k)=((1-1/(k:ℝ))^k)^10 := by
    rw [← pow_mul]
    congr 1
    omega
  unfold halaszClassicalDefect
  rw [he]
  have htri0 : (0:ℝ)≤(halaszTriangularDegree k:ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hp htri0
  rw [halasz_triangular_degree_cast hkpos] at hm
  rw [halasz_triangular_degree_cast hkpos]
  have hk0 : (0:ℝ)≤k := Nat.cast_nonneg _
  simp only [one_div] at *
  nlinarith

theorem halasz_classical_selected_moment : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤k →
    ∀ N : ℕ, 1≤N →
    (halaszVinogradovCount ((10*k+1)*k) k N:ℝ) ≤
      (halaszIterationConstant R₀ k (10*k):ℝ)*
        (N:ℝ)^(2*(((10*k+1)*k:ℕ):ℝ)-(halaszTotalDegree k:ℝ)+(k:ℝ)^2/2048) := by
  obtain ⟨R₀,hmean⟩ := halasz_classical_mean_value
  refine ⟨R₀,?_⟩
  intro k hk N hN
  apply (hmean k hk (10*k) N hN).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  unfold halaszClassicalExponent
  linarith [halasz_classical_defect_ten_blocks hk]

end TwoPointCorrelations

end OAI
end U44_14

section U44_15
namespace OAI

namespace TwoPointCorrelations

open Complex Finset HurwitzZeta
open scoped Classical

noncomputable def mrtVKLog (t : ℝ) : ℝ := Real.log (|t| + 3)

noncomputable def mrtVKRadius (t : ℝ) : ℝ := (mrtVKLog t) ^ (-(2 / 3 : ℝ))

noncomputable def mrtHurwitzFirstTerm (a : ℝ) (s : ℂ) : ℂ :=
  if a = 0 then 0 else (a : ℂ) ^ (-s)

def MRTWeakHurwitzGrowthInput : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℂ,
      1 - mrtVKRadius t ≤ s.re → s.re ≤ 1 + 5 * mrtVKRadius t →
      |s.im - t| ≤ 3 * mrtVKRadius t →
        ‖hurwitzZeta (a : UnitAddCircle) s - mrtHurwitzFirstTerm a s‖ ≤ (mrtVKLog t) ^ C

lemma mrt_hurwitz_first_term_bound {q : ℕ} [NeZero q] (j : ZMod q)
    {s : ℂ} (hs : s.re ≤ 2) :
    ‖mrtHurwitzFirstTerm ((j.val : ℝ) / q) s‖ ≤ (q : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ha : (j.val : ℝ) / q ≤ 1 := by
    exact (div_le_one hq).mpr (by exact_mod_cast (ZMod.val_lt j).le)
  by_cases hj : j.val = 0
  · simp [mrtHurwitzFirstTerm, hj]
  have hjp : (0 : ℝ) < j.val := by exact_mod_cast Nat.pos_of_ne_zero hj
  have ha0 : 0 < (j.val : ℝ) / q := div_pos hjp hq
  have hlo : 1 / (q : ℝ) ≤ (j.val : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj) hq.le
  rw [mrtHurwitzFirstTerm, ite_eq_right ha0.ne', Complex.norm_cpow_eq_rpow_re_of_pos ha0,
    Complex.neg_re]
  calc
    _ ≤ ((j.val : ℝ) / q) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ha0 ha (by linarith)
    _ ≤ (1 / (q : ℝ)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
    _ = (q : ℝ) ^ 2 := by norm_num [Real.rpow_neg (by positivity : 0 ≤ 1 / (q : ℝ)),
      Real.rpow_two, one_div]

theorem mrt_character_of_hurwitz_growth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} {A : ℝ}
    (hσ : 0 ≤ s.re) (hσ2 : s.re ≤ 2)
    (hh : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ‖hurwitzZeta (a : UnitAddCircle) s - mrtHurwitzFirstTerm a s‖ ≤ A) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ((q : ℝ) ^ 2 + A) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hb (j : ZMod q) :
      ‖hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ (q : ℝ) ^ 2 + A := by
    have ha : (j.val : ℝ) / q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < q)).mpr
        (by exact_mod_cast (ZMod.val_lt j).le)⟩
    have he := norm_add_le
      (hurwitzZeta (((j.val : ℝ) / (q : ℝ)) : UnitAddCircle) s -
        mrtHurwitzFirstTerm ((j.val : ℝ) / q) s)
      (mrtHurwitzFirstTerm ((j.val : ℝ) / q) s)
    rw [sub_add_cancel] at he
    rw [ZMod.toAddCircle_apply]
    exact he.trans (by linarith [hh _ ha, mrt_hurwitz_first_term_bound j hσ2])
  have hpow : ‖(q : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
      (by positivity : (0 : ℝ) < q), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
  unfold DirichletCharacter.LFunction ZMod.LFunction
  rw [norm_mul]
  calc
    _ ≤ 1 * ‖∑ j : ZMod q, χ j * hurwitzZeta (ZMod.toAddCircle j) s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ ∑ j : ZMod q, ‖χ j * hurwitzZeta (ZMod.toAddCircle j) s‖ := by
      simpa only [one_mul] using norm_sum_le (Finset.univ) _
    _ ≤ ∑ _j : ZMod q, ((q : ℝ) ^ 2 + A) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      calc
        _ ≤ 1 * ((q : ℝ) ^ 2 + A) := mul_le_mul (χ.norm_le_one _) (hb j)
          (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    _ = (q : ℝ) * ((q : ℝ) ^ 2 + A) := by simp [mul_add]

lemma mrt_moving_point_region {r t : ℝ} (hr : 0 ≤ r)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - r ≤ (mrtMovingPoint r t z).re ∧
      (mrtMovingPoint r t z).re ≤ 1 + 5 * r ∧
      |(mrtMovingPoint r t z).im - t| ≤ 3 * r := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have him := (Complex.abs_im_le_norm z).trans hz
  simp only [mrtMovingPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [add_sub_cancel_left, add_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * r)]
  nlinarith

theorem MRTWeakHurwitzGrowthInput.character_disk (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| →
      mrtVKRadius t ≤ 1 / 5 → ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q), ∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖DirichletCharacter.LFunction χ (mrtMovingPoint (mrtVKRadius t) t z)‖ ≤
          (q : ℝ) * ((q : ℝ) ^ 2 + (mrtVKLog t) ^ C) := by
  obtain ⟨C, T, hC, hT, hg⟩ := h
  refine ⟨C, T, hC, hT, ?_⟩
  intro t ht hr q _ χ z hz
  have hrr : 0 ≤ mrtVKRadius t := Real.rpow_nonneg
    (le_of_lt (Real.log_pos (by linarith [abs_nonneg t] : 1 < |t| + 3))) _
  have hreg := mrt_moving_point_region (t := t) hrr hz
  apply mrt_character_of_hurwitz_growth χ (by linarith [hreg.1])
    (by linarith [hreg.2.1])
  intro a ha
  exact hg t ht a ha _ hreg.1 hreg.2.1 hreg.2.2

end TwoPointCorrelations

end OAI
end U44_15
