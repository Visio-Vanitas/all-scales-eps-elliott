import AllScalesEPSElliott.Applications.PiltzDivisorCore
import AllScalesEPSElliott.LowFrequency.TauOddPartBounds
import AllScalesEPSElliott.LowFrequency.TauSmoothClassLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Limiting local probability constant `cPiltz k` for the `k`-fold Piltz divisor equation
`d_k(n) = d_k(n + 1)` (`k ≥ 2`), truncation error `|cPiltz k - cPiltzCut k w| ≤ 2 / w`,
strict positivity `0 < cPiltz k`, strict upper bound `cPiltz k < 1` (for EVERY `k ≥ 2`,
prime or composite!), identification with the signed prime-jump model, and `cPiltz 2 = cTau`.
-/

namespace AllScalesEPSElliott

open MeasureTheory Set Real Finset
open scoped Classical

noncomputable section

/-- Finite product of local `d_k(p^e)` values on primes `p ≤ w` under uniform quantile draws. -/
def piltzDivisorProduct (k w : ℕ) (u : ℕ → ↑unitInterval) (reflected : Bool) : ℕ :=
  ∏ p ∈ Nat.primesLE w,
    Nat.choose (valuationQuantile p (if reflected then 1 - (u p : ℝ) else (u p : ℝ)) + k - 1) (k - 1)

/-- Truncated probability that the `k`-cores of `d_k(s_w(n))` and `d_k(s_w(n+1))` agree. -/
def cPiltzCut (k w : ℕ) : ℝ :=
  tauProductLaw.real {u | kCore k (piltzDivisorProduct k w u false) =
    kCore k (piltzDivisorProduct k w u true)}

/-- Exact limiting constant `c_{d_k}` for `#{1 ≤ n ≤ X : d_k(n) = d_k(n+1)} ~ c_{d_k} X / (2√(π log log X))`. -/
def cPiltz (k : ℕ) : ℝ :=
  tauProductLaw.real {u | ∃ w₀ : ℕ, ∀ w ≥ w₀,
    kCore k (piltzDivisorProduct k w u false) = kCore k (piltzDivisorProduct k w u true)}

private def extremeP (p : ℕ) : Set (ℕ → ↑unitInterval) :=
  {u | 2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1 - (u p : ℝ))}

private def badAfterP (w : ℕ) : Set (ℕ → ↑unitInterval) := ⋃ j : ℕ, extremeP (w + j + 1)

private theorem extremeP_measure {p : ℕ} (hp : 1 < p) :
    tauProductLaw (extremeP p) ≤ ENNReal.ofReal (2 / (p : ℝ) ^ 2) := by
  let bnd : ↑unitInterval := ⟨((p : ℝ) ^ 2)⁻¹, inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp.le))⟩
  let s := Ioc (0 : ↑unitInterval) bnd
  have hs : MeasurableSet s := measurableSet_Ioc
  let ev : (ℕ → ↑unitInterval) → ↑unitInterval := fun u => u p
  have he : MeasurePreserving ev tauProductLaw volume := measurePreserving_eval_infinitePi _ _
  have hse := unitInterval.measurePreserving_symm.comp he
  have hset : extremeP p = ev ⁻¹' s ∪ (unitInterval.symm ∘ ev) ⁻¹' s := by
    have hh := valuationQuantile_tail (p := p) (j := 2) hp (by decide)
    ext u; change (2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1 - (u p : ℝ))) ↔ _
    change _ ↔ u p ∈ s ∨ unitInterval.symm (u p) ∈ s
    have hs_eq : s = {v : ↑unitInterval | 2 ≤ valuationQuantile p v} := hh.symm
    rw [hs_eq]; rfl
  rw [hset]
  apply (measure_union_le _ _).trans
  rw [he.measure_preimage hs.nullMeasurableSet, hse.measure_preimage hs.nullMeasurableSet]
  change volume (Ioc (0 : ↑unitInterval) bnd) + volume (Ioc (0 : ↑unitInterval) bnd) ≤ _
  rw [unitInterval.volume_Ioc]
  change ENNReal.ofReal (((p : ℝ) ^ 2)⁻¹ - 0) + ENNReal.ofReal (((p : ℝ) ^ 2)⁻¹ - 0) ≤ _
  rw [sub_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq; congr 1; ring

private theorem badAfterP_measure {w : ℕ} (hw : 0 < w) :
    tauProductLaw (badAfterP w) ≤ ENNReal.ofReal (2 / (w : ℝ)) := by
  apply (measure_iUnion_le _).trans
  apply ENNReal.tsum_le_of_sum_range_le; intro n
  apply (sum_le_sum fun i _ => extremeP_measure (p := w + i + 1) (by omega)).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpartial (N : ℕ) : (∑ i ∈ range N, 2 / ((w + i + 1 : ℕ) : ℝ) ^ 2) ≤ 2 / (w : ℝ) - 2 / ((w + N : ℕ) : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]; apply (add_le_add_left ih _).trans
      have hwN : 0 < ((w + N : ℕ) : ℝ) := by exact_mod_cast (show 0 < w + N by omega)
      push_cast at *; field_simp; nlinarith only [sq_nonneg ((w : ℝ) + N), hwN]
  exact (hpartial n).trans (sub_le_self _ (by positivity))

private theorem piltzDivisorProduct_pos {k w : ℕ} (hk : 1 ≤ k) (u : ℕ → ↑unitInterval) (b : Bool) :
    0 < piltzDivisorProduct k w u b :=
  Finset.prod_pos fun _ _ => Nat.choose_pos (by omega)

private theorem piltz_kCore_stable {k w m : ℕ} (hk : 2 ≤ k) (hwm : w ≤ m)
    {u : ℕ → ↑unitInterval} (hu : u ∉ badAfterP w) (b : Bool) :
    kCore k (piltzDivisorProduct k m u b) = kCore k (piltzDivisorProduct k w u b) := by
  have hsub : Nat.primesLE w ⊆ Nat.primesLE m := Nat.primesLE_mono hwm
  have hsplit : piltzDivisorProduct k m u b =
      (∏ p ∈ Nat.primesLE m \ Nat.primesLE w,
        Nat.choose (valuationQuantile p (if b then 1 - (u p : ℝ) else (u p : ℝ)) + k - 1) (k - 1)) *
      piltzDivisorProduct k w u b := by
    unfold piltzDivisorProduct; rw [← Finset.prod_sdiff hsub]
  have hpow : ∃ e : ℕ, (∏ p ∈ Nat.primesLE m \ Nat.primesLE w,
      Nat.choose (valuationQuantile p (if b then 1 - (u p : ℝ) else (u p : ℝ)) + k - 1) (k - 1)) = k ^ e := by
    let F (p : ℕ) : ℕ := valuationQuantile p (if b then 1 - (u p : ℝ) else (u p : ℝ))
    refine ⟨∑ p ∈ Nat.primesLE m \ Nat.primesLE w, F p, ?_⟩
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl; intro p hp
    have hpm := (mem_sdiff.mp hp).1; have hnw := (mem_sdiff.mp hp).2
    have hpw : w < p := by
      by_contra! h; exact hnw (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hpm⟩)
    obtain ⟨i, hpi⟩ : ∃ i, p = w + i + 1 := ⟨p - w - 1, by omega⟩
    have hnot : u ∉ extremeP p := by rw [hpi]; exact fun he => hu (mem_iUnion.mpr ⟨i, he⟩)
    have hv : F p ≤ 1 := by
      dsimp only [F]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact Nat.lt_succ_iff.mp (by change ¬(2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1 - (u p : ℝ))) at hnot; omega)
    change (F p + k - 1).choose (k - 1) = k ^ F p
    generalize F p = j at hv ⊢
    interval_cases j
    · simp
    · rw [pow_one, show 1 + k - 1 = k by omega, ← Nat.choose_symm (Nat.sub_le k 1),
          show k - (k - 1) = 1 by omega, Nat.choose_one_right]
  obtain ⟨e, he⟩ := hpow
  rw [hsplit, he]
  exact (kCore_mul_pow hk (piltzDivisorProduct_pos (by omega) u b).ne').1

theorem cPiltz_truncation_error {k w : ℕ} (hk : 2 ≤ k) (hw : 0 < w) :
    |cPiltz k - cPiltzCut k w| ≤ 2 / (w : ℝ) := by
  let A := {u : ℕ → ↑unitInterval | ∃ w₀ : ℕ, ∀ m ≥ w₀,
    kCore k (piltzDivisorProduct k m u false) = kCore k (piltzDivisorProduct k m u true)}
  let B := {u : ℕ → ↑unitInterval |
    kCore k (piltzDivisorProduct k w u false) = kCore k (piltzDivisorProduct k w u true)}
  have h1 : A \ B ⊆ badAfterP w := by
    intro u ⟨⟨w₀, hw₀⟩, hnot⟩
    by_contra hu
    have hst := hw₀ (max w w₀) (le_max_right _ _)
    rw [piltz_kCore_stable hk (le_max_left _ _) hu false,
        piltz_kCore_stable hk (le_max_left _ _) hu true] at hst
    exact hnot hst
  have h2 : B \ A ⊆ badAfterP w := by
    intro u ⟨hB, hnot⟩
    by_contra hu
    apply hnot; refine ⟨w, fun m hm => ?_⟩
    rw [piltz_kCore_stable hk hm hu false, piltz_kCore_stable hk hm hu true]
    exact hB
  have hbad := badAfterP_measure hw
  have hbad_real : tauProductLaw.real (badAfterP w) ≤ 2 / (w : ℝ) := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans (by rw [ENNReal.toReal_ofReal (by positivity)])
  have hAB : tauProductLaw.real A - tauProductLaw.real B ≤ tauProductLaw.real (badAfterP w) := by
    have hsub : A ⊆ B ∪ badAfterP w := fun u hu => by by_cases hB : u ∈ B <;> [exact Or.inl hB; exact Or.inr (h1 ⟨hu, hB⟩)]
    have hm := (measureReal_mono (μ := tauProductLaw) hsub).trans (measureReal_union_le B (badAfterP w))
    linarith
  have hBA : tauProductLaw.real B - tauProductLaw.real A ≤ tauProductLaw.real (badAfterP w) := by
    have hsub : B ⊆ A ∪ badAfterP w := fun u hu => by by_cases hA : u ∈ A <;> [exact Or.inl hA; exact Or.inr (h2 ⟨hu, hA⟩)]
    have hm := (measureReal_mono (μ := tauProductLaw) hsub).trans (measureReal_union_le A (badAfterP w))
    linarith
  rw [cPiltz, cPiltzCut, abs_le]
  exact ⟨by linarith, by linarith⟩

private def neutralIntervalP (p : ℕ) : Set ↑unitInterval :=
  {v | ((p : ℝ) ^ 2)⁻¹ < (v : ℝ) ∧ (v : ℝ) < 1 - ((p : ℝ) ^ 2)⁻¹}

private lemma neutralP_volume {p : ℕ} (hp : 2 ≤ p) :
    (volume : Measure ↑unitInterval).real (neutralIntervalP p) = 1 - 2 / (p : ℝ) ^ 2 := by
  let t := ((p : ℝ) ^ 2)⁻¹
  have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp2 : 4 ≤ (p : ℝ) ^ 2 := by nlinarith only [hp', sq_nonneg ((p : ℝ) - 2)]
  have ht : t ≤ 1 / 4 := by
    dsimp [t]; rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hp2]
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  let l : ↑unitInterval := ⟨t, ht0, by linarith⟩
  let r : ↑unitInterval := ⟨1 - t, by linarith, by linarith⟩
  change (volume (Set.Ioo l r)).toReal = _
  rw [unitInterval.volume_Ioo, ENNReal.toReal_ofReal (show 0 ≤ (1 - t) - t by linarith)]
  change 1 - ((p : ℝ) ^ 2)⁻¹ - ((p : ℝ) ^ 2)⁻¹ = _; ring

private lemma neutralP_val {p : ℕ} (hp : 1 < p) {v : ↑unitInterval} (hv : v ∈ neutralIntervalP p) (b : Bool) :
    valuationQuantile p (if b then 1 - (v : ℝ) else (v : ℝ)) ≤ 1 := by
  have hlt (x : ↑unitInterval) (hx : ((p : ℝ) ^ 2)⁻¹ < (x : ℝ)) : valuationQuantile p x < 2 := by
    by_contra! h
    have hmem : x ∈ {v : ↑unitInterval | 2 ≤ valuationQuantile p v} := h
    rw [valuationQuantile_tail hp (by decide)] at hmem
    exact (not_le.mpr hx) hmem.2
  have hlow := hlt v hv.1
  have hhigh := hlt (unitInterval.symm v) (show ((p : ℝ) ^ 2)⁻¹ < 1 - (v : ℝ) by linarith [hv.2])
  cases b <;> [exact Nat.lt_succ_iff.mp hlow; exact Nat.lt_succ_iff.mp hhigh]

private lemma neutralP_measurable (p : ℕ) : MeasurableSet (neutralIntervalP p) :=
  measurable_subtype_coe measurableSet_Ioo

private lemma boxP_volume (s : Finset ℕ) (box : ℕ → Set ↑unitInterval) (hm : ∀ p ∈ s, MeasurableSet (box p)) :
    tauProductLaw.real (Set.pi s box) = ∏ p ∈ s, volume.real (box p) := by
  rw [Measure.real, Measure.infinitePi_pi _ hm, ENNReal.toReal_prod]; rfl

theorem cPiltz_pos {k : ℕ} (hk : 2 ≤ k) : 0 < cPiltz k := by
  let s := Nat.primesLE 6
  have hcut : Set.pi s neutralIntervalP ⊆
      {u | kCore k (piltzDivisorProduct k 6 u false) = kCore k (piltzDivisorProduct k 6 u true)} := by
    intro u hu
    have hcore (b : Bool) : kCore k (piltzDivisorProduct k 6 u b) = 1 := by
      let F (p : ℕ) : ℕ := valuationQuantile p (if b then 1 - (u p : ℝ) else (u p : ℝ))
      have hpow : piltzDivisorProduct k 6 u b = k ^ (∑ p ∈ s, F p) := by
        unfold piltzDivisorProduct; rw [← Finset.prod_pow_eq_pow_sum]
        apply prod_congr rfl; intro p hp
        have hv : F p ≤ 1 := neutralP_val (Nat.one_lt_of_mem_primesLE hp) (hu p hp) b
        change (F p + k - 1).choose (k - 1) = k ^ F p
        generalize F p = j at hv ⊢
        interval_cases j
        · simp
        · rw [pow_one, show 1 + k - 1 = k by omega, ← Nat.choose_symm (Nat.sub_le k 1),
              show k - (k - 1) = 1 by omega, Nat.choose_one_right]
      rw [hpow, show k ^ (∑ p ∈ s, F p) = k ^ (∑ p ∈ s, F p) * 1 by ring]
      have ⟨hc, _⟩ := kCore_mul_pow hk one_ne_zero (m := ∑ p ∈ s, F p)
      have h1 : kCore k 1 = 1 := by
        have hnd : ¬k ∣ 1 := by intro hd; have := Nat.le_of_dvd one_pos hd; omega
        exact (kVal_kCore_unique hk one_ne_zero (e := 0) (c := 1) (by simp) hnd).2.symm
      exact hc.trans h1
    exact (hcore false).trans (hcore true).symm
  have h := measureReal_mono (μ := tauProductLaw) hcut
  change tauProductLaw.real _ ≤ cPiltzCut k 6 at h
  rw [boxP_volume s _ (fun p _ => neutralP_measurable p), prod_congr rfl
    (fun p hp => neutralP_volume (Nat.two_le_of_mem_primesLE (show p ∈ Nat.primesLE 6 from hp)))] at h
  have hs : Nat.primesLE 6 = {2, 3, 5} := by decide +kernel
  rw [hs] at h; norm_num at h
  have herr := (abs_le.mp (cPiltz_truncation_error hk (w := 6) (by decide))).1
  linarith

private def exceptionalTwoP : Set ↑unitInterval :=
  Set.Ioo ⟨1 / 8, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩

private lemma two_jumpP {v : ↑unitInterval} (hv : v ∈ exceptionalTwoP) :
    valuationQuantile 2 v = 2 ∧ valuationQuantile 2 (1 - (v : ℝ)) = 0 := by
  obtain ⟨hl, hr⟩ : (1 / 8 : ℝ) < (v : ℝ) ∧ (v : ℝ) < 1 / 4 := hv
  have hh (j : ℕ) (hj : j ≠ 0) (x : ↑unitInterval) :
      j ≤ valuationQuantile 2 x ↔ 0 < (x : ℝ) ∧ (x : ℝ) ≤ ((2 : ℝ) ^ j)⁻¹ := by
    change x ∈ {u : ↑unitInterval | j ≤ valuationQuantile 2 u} ↔ _
    rw [valuationQuantile_tail (by decide : 1 < 2) hj]; rfl
  have h₂ := (hh 2 (by decide) v).mpr ⟨by linarith only [hl], by norm_num1; linarith only [hr]⟩
  have h₃ : ¬3 ≤ valuationQuantile 2 v := by
    rw [hh 3 (by decide)]; rintro ⟨_, h⟩; norm_num1 at h; linarith only [h, hl]
  have h₁ : ¬1 ≤ valuationQuantile 2 (unitInterval.symm v) := by
    rw [hh 1 (by decide)]; change ¬(0 < 1 - (v : ℝ) ∧ 1 - (v : ℝ) ≤ ((2 : ℝ) ^ 1)⁻¹)
    rintro ⟨_, h⟩; norm_num1 at h; linarith only [h, hr]
  change ¬1 ≤ valuationQuantile 2 (1 - (v : ℝ)) at h₁; omega

/-- Strict upper bound `cPiltz k < 1` for EVERY `k ≥ 2` (prime or composite):
since `k < C(k + 1, 2) < k^2`, `C(k + 1, 2)` is never a power of `k`, so its `k`-core is `≠ 1`. -/
theorem cPiltz_lt_one {k : ℕ} (hk : 2 ≤ k) : cPiltz k < 1 := by
  let s := Nat.primesLE 30
  let box (p : ℕ) := if p = 2 then exceptionalTwoP else neutralIntervalP p
  have hm (p : ℕ) : MeasurableSet (box p) := by
    unfold box; split <;> [exact measurableSet_Ioo; exact neutralP_measurable _]
  have h2 : 2 ∈ s := Nat.mem_primesLE.mpr ⟨by decide, Nat.prime_two⟩
  have hne_one : kCore k (Nat.choose (k + 1) (k - 1)) ≠ 1 := by
    have hch : Nat.choose (k + 1) (k - 1) = Nat.choose (k + 1) 2 := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ k + 1), show k + 1 - (k - 1) = 2 by omega]
    have h2ch : 2 * Nat.choose (k + 1) 2 = (k + 1) * k := by
      have := Nat.choose_two_right (k + 1)
      rw [show k + 1 - 1 = k by omega] at this
      have heven : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + m + 1) * m, by ring⟩
        · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      rw [this, Nat.mul_div_cancel' heven]
    have hpos : 0 < Nat.choose (k + 1) (k - 1) := Nat.choose_pos (by omega)
    intro hcore1
    obtain ⟨hspec, _⟩ := kVal_spec hk hpos.ne'
    set e := kVal k (Nat.choose (k + 1) (k - 1))
    rw [hcore1, mul_one, hch] at hspec
    have hlo : k < k ^ e := by
      have : 2 * k < 2 * Nat.choose (k + 1) 2 := by rw [h2ch]; nlinarith
      omega
    have hhi : k ^ e < k ^ 2 := by
      have : 2 * Nat.choose (k + 1) 2 < 2 * k ^ 2 := by rw [h2ch, sq]; nlinarith
      omega
    have he2 : e < 2 := by
      by_contra! hge
      have := Nat.pow_le_pow_right (by omega : 0 < k) hge; omega
    interval_cases e
    · simp only [pow_zero] at hlo; omega
    · simp only [pow_one] at hlo; omega
  have hbound : {u | kCore k (piltzDivisorProduct k 30 u false) = kCore k (piltzDivisorProduct k 30 u true)} ⊆
      (Set.pi s box)ᶜ := by
    intro u he hu
    have ht : u 2 ∈ exceptionalTwoP := by simpa [box] using hu 2 h2
    obtain ⟨hf, hr⟩ := two_jumpP ht
    have hcore_val (b : Bool) : kCore k (piltzDivisorProduct k 30 u b) =
        kCore k (Nat.choose (valuationQuantile 2 (if b then 1 - (u 2 : ℝ) else (u 2 : ℝ)) + k - 1) (k - 1)) := by
      let F (p : ℕ) : ℕ := valuationQuantile p (if b then 1 - (u p : ℝ) else (u p : ℝ))
      have hsplit : piltzDivisorProduct k 30 u b =
          (∏ p ∈ s.erase 2, Nat.choose (F p + k - 1) (k - 1)) * Nat.choose (F 2 + k - 1) (k - 1) := by
        unfold piltzDivisorProduct; rw [← Finset.mul_prod_erase s _ h2, mul_comm]
      have hpow : (∏ p ∈ s.erase 2, Nat.choose (F p + k - 1) (k - 1)) = k ^ (∑ p ∈ s.erase 2, F p) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        apply prod_congr rfl; intro p hp
        have hps := (mem_erase.mp hp).2; have hp2 := (mem_erase.mp hp).1
        have hv : F p ≤ 1 := neutralP_val (Nat.one_lt_of_mem_primesLE hps) (by simpa [box, hp2] using hu p hps) b
        change (F p + k - 1).choose (k - 1) = k ^ F p
        generalize F p = j at hv ⊢
        interval_cases j
        · simp
        · rw [pow_one, show 1 + k - 1 = k by omega, ← Nat.choose_symm (Nat.sub_le k 1),
              show k - (k - 1) = 1 by omega, Nat.choose_one_right]
      rw [hsplit, hpow]
      exact (kCore_mul_pow hk (Nat.choose_pos (by omega)).ne').1
    change kCore k (piltzDivisorProduct k 30 u false) = kCore k (piltzDivisorProduct k 30 u true) at he
    rw [hcore_val false, hcore_val true] at he
    simp only [Bool.false_eq_true, ↓reduceIte, hf, hr, show 2 + k - 1 = k + 1 by omega, zero_add,
      Nat.choose_self] at he
    have h1 : kCore k 1 = 1 := by
      have hnd : ¬k ∣ 1 := fun hd => by have := Nat.le_of_dvd one_pos hd; omega
      exact (kVal_kCore_unique hk one_ne_zero (e := 0) (c := 1) (by simp) hnd).2.symm
    rw [h1] at he; exact hne_one he
  have h := measureReal_mono (μ := tauProductLaw) hbound
  change cPiltzCut k 30 ≤ tauProductLaw.real (Set.pi s box)ᶜ at h
  rw [measureReal_compl (MeasurableSet.pi s.finite_toSet.countable (fun p _ => hm p)),
      probReal_univ, boxP_volume s box (fun p _ => hm p)] at h
  have hvals (p : ℕ) (hp : p ∈ s) : volume.real (box p) = if p = 2 then 1 / 8 else 1 - 2 / (p : ℝ) ^ 2 := by
    by_cases hp2 : p = 2
    · subst p; simp only [box, ↓reduceIte, Measure.real, exceptionalTwoP, unitInterval.volume_Ioo]; norm_num
    · simpa [box, hp2] using neutralP_volume (Nat.two_le_of_mem_primesLE hp)
  rw [prod_congr rfl hvals] at h
  have hs : s = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29} := by decide +kernel
  rw [hs] at h; norm_num at h
  have herr := (abs_le.mp (cPiltz_truncation_error hk (w := 30) (by decide))).2
  linarith

/-- For `k = 2`, `cPiltz 2` agrees identically with `cTau`. -/
theorem cPiltz_two_eq_cTau : cPiltz 2 = cTau := by
  have hcore_eq (w : ℕ) (u : ℕ → ↑unitInterval) (b : Bool) :
      kCore 2 (piltzDivisorProduct 2 w u b) = oddDivisorProduct w u b := by
    rw [(kCore_two_eq_oddPart _).1]
    unfold piltzDivisorProduct oddDivisorProduct
    have hmul (s : Finset ℕ) (f : ℕ → ℕ) : oddPart (∏ p ∈ s, f p) = ∏ p ∈ s, oddPart (f p) := by
      have hmul2 (x y : ℕ) : oddPart (x * y) = oddPart x * oddPart y := Nat.ordCompl_mul x y 2
      induction s using Finset.induction_on with
      | empty => simp [oddPart]
      | @insert a s ha ih => rw [prod_insert ha, prod_insert ha, hmul2, ih]
    rw [hmul]; apply prod_congr rfl; intro p _
    simp [Nat.choose_one_right]
  unfold cPiltz cTau tauProductLaw; simp_rw [hcore_eq]; rfl

/-- Measurable event in the signed prime-jump model matching `piltzCoreMatch k`. -/
def piltzCoreEvent (k w : ℕ) : Set (Nat.primesLE w → ℤ) :=
  {x | kCore k (∏ p : Nat.primesLE w, Nat.choose ((-x p).toNat + k - 1) (k - 1)) =
       kCore k (∏ p : Nat.primesLE w, Nat.choose ((x p).toNat + k - 1) (k - 1))}

theorem cPiltzCut_eq_jumpLaw (k w : ℕ) :
    cPiltzCut k w = (independentJumpLaw .total (fun p : Nat.primesLE w => (p : ℕ))).real (piltzCoreEvent k w) := by
  let S := Nat.primesLE w
  let f (u : ℕ → ↑unitInterval) (p : S) := quantileJump p (u p)
  let μ := independentJumpLaw .total (fun p : S => (p : ℕ))
  have hp (p : S) : Nat.Prime (p : ℕ) := Nat.prime_of_mem_primesLE p.2
  let probs (p : S) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp p).two_le))
  have hres : MeasurePreserving S.restrict tauProductLaw (Measure.pi (fun _ : S => (volume : Measure ↑unitInterval))) :=
    ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict ..⟩
  have hmap : MeasurePreserving f tauProductLaw μ :=
    (measurePreserving_pi (fun _ : S => (volume : Measure ↑unitInterval))
      (fun p : S => jumpLaw .total ((p : ℕ) : ℝ)⁻¹) (fun p => quantileJump_measurePreserving (hp p))).comp hres
  have hdisj (p : S) : ∀ᵐ u : ↑unitInterval, valuationQuantile p u = 0 ∨ valuationQuantile p (1 - (u : ℝ)) = 0 := by
    let mid : ↑unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    filter_upwards [(volume : Measure ↑unitInterval).ae_ne mid] with u hu
    by_contra! hb
    have bnd (x : ↑unitInterval) (hx : valuationQuantile p x ≠ 0) : (x : ℝ) ≤ ((p : ℕ) : ℝ)⁻¹ := by
      have he : x ∈ {v : ↑unitInterval | 1 ≤ valuationQuantile p v} := Nat.pos_of_ne_zero hx
      rw [valuationQuantile_tail (hp p).one_lt (by decide)] at he
      have h' : (x : ℝ) ≤ (((p : ℕ) : ℝ) ^ 1)⁻¹ := he.2
      simpa using h'
    have h1 := bnd u hb.1; have h2 := bnd (unitInterval.symm u) hb.2
    change 1 - (u : ℝ) ≤ ((p : ℕ) : ℝ)⁻¹ at h2
    have hhalf : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp p).two_le)
    apply hu; apply Subtype.ext; change (u : ℝ) = 1 / 2; linarith
  have ha : ∀ᵐ u ∂tauProductLaw, ∀ p : S, valuationQuantile p (u p) = 0 ∨ valuationQuantile p (1 - (u p : ℝ)) = 0 :=
    ae_all_iff.mpr fun p =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure ↑unitInterval)) (p : ℕ)).quasiMeasurePreserving.ae
        (hdisj p)
  have hset : {u | kCore k (piltzDivisorProduct k w u false) = kCore k (piltzDivisorProduct k w u true)} =ᵐ[tauProductLaw]
      f ⁻¹' piltzCoreEvent k w := by
    filter_upwards [ha] with u hu
    have hpt (p : S) : (-f u p).toNat = valuationQuantile p (u p) ∧
        (f u p).toNat = valuationQuantile p (1 - (u p : ℝ)) := by
      have hq_def : f u p = (valuationQuantile (p : ℕ) (1 - (u p : ℝ)) : ℤ) - (valuationQuantile (p : ℕ) (u p) : ℤ) := rfl
      rw [hq_def]
      rcases hu p with h0 | h0 <;> simp [h0]
    simp only [Set.mem_preimage, piltzCoreEvent, piltzDivisorProduct, Bool.false_eq_true, ↓reduceIte]
    change kCore k (∏ x ∈ S, (valuationQuantile x (u x) + k - 1).choose (k - 1)) =
        kCore k (∏ x ∈ S, (valuationQuantile x (1 - (u x : ℝ)) + k - 1).choose (k - 1)) ↔
      kCore k (∏ p : S, ((-f u p).toNat + k - 1).choose (k - 1)) =
        kCore k (∏ p : S, ((f u p).toNat + k - 1).choose (k - 1))
    have hL : (∏ p : S, Nat.choose ((-f u p).toNat + k - 1) (k - 1)) =
        ∏ p ∈ S, Nat.choose (valuationQuantile p (u p) + k - 1) (k - 1) := by
      rw [← Finset.prod_coe_sort S]; exact prod_congr rfl fun p _ => by rw [(hpt p).1]
    have hR : (∏ p : S, Nat.choose ((f u p).toNat + k - 1) (k - 1)) =
        ∏ p ∈ S, Nat.choose (valuationQuantile p (1 - (u p : ℝ)) + k - 1) (k - 1) := by
      rw [← Finset.prod_coe_sort S]; exact prod_congr rfl fun p _ => by rw [(hpt p).2]
    rw [hL, hR]
  rw [cPiltzCut, measureReal_congr hset, Measure.real,
      hmap.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  rfl

end
end AllScalesEPSElliott
