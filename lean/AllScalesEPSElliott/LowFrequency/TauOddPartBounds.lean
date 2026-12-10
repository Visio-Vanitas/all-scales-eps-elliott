import AllScalesEPSElliott.LowFrequency.TauOddPartTail
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open MeasureTheory Set Finset
noncomputable section

private def neutralInterval (p : ℕ) : Set ↑unitInterval :=
  {v | ((p:ℝ)^2)⁻¹ < (v:ℝ) ∧ (v:ℝ) < 1-((p:ℝ)^2)⁻¹}

private lemma neutral_volume {p : ℕ} (hp : 2 ≤ p) :
    (volume : Measure ↑unitInterval).real (neutralInterval p) = 1-2/(p:ℝ)^2 := by
  let t := ((p:ℝ)^2)⁻¹
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp2 : 4 ≤ (p:ℝ)^2 := by nlinarith only [hp', sq_nonneg ((p:ℝ)-2)]
  have ht : t ≤ 1/4 := by
    dsimp [t]
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hp2]
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  let l : ↑unitInterval := ⟨t,ht0,by linarith⟩
  let r : ↑unitInterval := ⟨1-t,by linarith,by linarith⟩
  change (volume (Set.Ioo l r)).toReal = _
  rw [unitInterval.volume_Ioo, ENNReal.toReal_ofReal (show 0 ≤ (1-t)-t by linarith)]
  change 1 - ((p:ℝ)^2)⁻¹ - ((p:ℝ)^2)⁻¹ = _
  ring

private lemma neutral_odd {p : ℕ} (hp : 1 < p) {v : ↑unitInterval} (hv : v ∈ neutralInterval p)
    (b : Bool) : oddPart (valuationQuantile p (if b then 1-(v:ℝ) else (v:ℝ))+1) = 1 := by
  have hlt (x : ↑unitInterval) (hx : ((p:ℝ)^2)⁻¹ < (x:ℝ)) : valuationQuantile p x < 2 := by
    by_contra! h
    have hmem : x ∈ {v : ↑unitInterval | 2 ≤ valuationQuantile p v} := h
    rw [valuationQuantile_tail hp (by decide)] at hmem
    exact (not_le.mpr hx) hmem.2
  have hlow := hlt v hv.1
  have hhigh := hlt (unitInterval.symm v) (show ((p:ℝ)^2)⁻¹ < 1-(v:ℝ) by linarith [hv.2])
  change valuationQuantile p (1-(v:ℝ)) < 2 at hhigh
  have hval : valuationQuantile p (if b then 1-(v:ℝ) else (v:ℝ)) < 2 := by
    cases b <;> assumption
  generalize valuationQuantile p _ = j at hval ⊢
  interval_cases j <;> norm_num [oddPart, Nat.prime_two.factorization_self]

private lemma box_volume (s : Finset ℕ) (box : ℕ → Set ↑unitInterval)
    (hm : ∀ p ∈ s, MeasurableSet (box p)) :
    tauProductLaw.real (Set.pi s box) = ∏ p ∈ s, volume.real (box p) := by
  rw [Measure.real, Measure.infinitePi_pi _ hm, ENNReal.toReal_prod]
  rfl

private lemma neutral_measurable (p : ℕ) : MeasurableSet (neutralInterval p) := by
  change MeasurableSet (_ ⁻¹' Set.Ioo _ _)
  exact measurable_subtype_coe measurableSet_Ioo

theorem cTau_pos : 0 < cTau := by
  let s := Nat.primesLE 6
  have hcut : Set.pi s neutralInterval ⊆
      {u | oddDivisorProduct 6 u false = oddDivisorProduct 6 u true} := by
    intro u hu
    have h (b : Bool) : oddDivisorProduct 6 u b = 1 :=
      prod_eq_one fun p hp => neutral_odd (Nat.one_lt_of_mem_primesLE hp) (hu p hp) b
    exact (h false).trans (h true).symm
  have h := measureReal_mono (μ:=tauProductLaw) hcut
  change tauProductLaw.real _ ≤ cTauCut 6 at h
  rw [box_volume s _ (fun p _ => neutral_measurable p), prod_congr rfl
    (fun p hp => neutral_volume (Nat.two_le_of_mem_primesLE (show p ∈ Nat.primesLE 6 from hp)))] at h
  have hs : Nat.primesLE 6 = {2,3,5} := by decide +kernel
  rw [hs] at h
  norm_num at h
  have herr := (abs_le.mp (cTau_truncation_error (w:=6) (by decide))).1
  linarith

private def exceptionalTwo : Set ↑unitInterval :=
  Set.Ioo ⟨1/8,by norm_num,by norm_num⟩ ⟨1/4,by norm_num,by norm_num⟩

private lemma two_jump {v : ↑unitInterval} (hv : v ∈ exceptionalTwo) :
    valuationQuantile 2 v = 2 ∧ valuationQuantile 2 (1-(v:ℝ)) = 0 := by
  obtain ⟨hl,hr⟩ : (1/8:ℝ) < (v:ℝ) ∧ (v:ℝ) < 1/4 := hv
  have hh (j : ℕ) (hj : j ≠ 0) (x : ↑unitInterval) :
      j ≤ valuationQuantile 2 x ↔ 0 < (x:ℝ) ∧ (x:ℝ) ≤ ((2:ℝ)^j)⁻¹ := by
    change x ∈ {u : ↑unitInterval | j ≤ valuationQuantile 2 u} ↔ _
    rw [valuationQuantile_tail (by decide : 1 < 2) hj]
    rfl
  have h₂ := (hh 2 (by decide) v).mpr ⟨by linarith only [hl], by norm_num1; linarith only [hr]⟩
  have h₃ : ¬3 ≤ valuationQuantile 2 v := by
    rw [hh 3 (by decide)]
    rintro ⟨_, h⟩
    norm_num1 at h
    linarith only [h,hl]
  have h₁ : ¬1 ≤ valuationQuantile 2 (unitInterval.symm v) := by
    rw [hh 1 (by decide)]
    change ¬(0 < 1-(v:ℝ) ∧ 1-(v:ℝ) ≤ ((2:ℝ)^1)⁻¹)
    rintro ⟨_, h⟩
    norm_num1 at h
    linarith only [h, hr]
  change ¬1 ≤ valuationQuantile 2 (1-(v:ℝ)) at h₁
  omega

theorem cTau_lt_one : cTau < 1 := by
  let s := Nat.primesLE 30
  let box (p : ℕ) := if p = 2 then exceptionalTwo else neutralInterval p
  have hm (p : ℕ) : MeasurableSet (box p) := by
    unfold box
    split
    · exact measurableSet_Ioo
    · exact neutral_measurable _
  have h2 : 2 ∈ s := Nat.mem_primesLE.mpr ⟨by decide, Nat.prime_two⟩
  have hbound : {u | oddDivisorProduct 30 u false = oddDivisorProduct 30 u true} ⊆
      (Set.pi s box)ᶜ := by
    intro u he hu
    have ht : u 2 ∈ exceptionalTwo := by simpa [box] using hu 2 h2
    obtain ⟨hf,hr⟩ := two_jump ht
    have hprod (b : Bool) : oddDivisorProduct 30 u b =
        oddPart (valuationQuantile 2 (if b then 1-(u 2:ℝ) else (u 2:ℝ))+1) := by
      apply prod_eq_single_of_mem 2 h2
      intro p hp hp2
      exact neutral_odd (Nat.one_lt_of_mem_primesLE hp) (by simpa [box,hp2] using hu p hp) b
    change oddDivisorProduct 30 u false = oddDivisorProduct 30 u true at he
    rw [hprod, hprod] at he
    simp only [Bool.false_eq_true, ↓reduceIte, hf,hr] at he
    norm_num [oddPart, Nat.Prime.factorization, Nat.prime_three] at he
  have h := measureReal_mono (μ:=tauProductLaw) hbound
  change cTauCut 30 ≤ tauProductLaw.real (Set.pi s box)ᶜ at h
  rw [measureReal_compl (MeasurableSet.pi s.finite_toSet.countable (fun p _ => hm p)),
    probReal_univ, box_volume s box (fun p _ => hm p)] at h
  have hvals (p : ℕ) (hp : p ∈ s) : volume.real (box p) =
      if p = 2 then 1/8 else 1-2/(p:ℝ)^2 := by
    by_cases hp2 : p = 2
    · subst p
      simp only [box, ↓reduceIte, Measure.real, exceptionalTwo, unitInterval.volume_Ioo]
      norm_num
    · simpa [box,hp2] using neutral_volume (Nat.two_le_of_mem_primesLE hp)
  rw [prod_congr rfl hvals] at h
  have hs : s = {2,3,5,7,11,13,17,19,23,29} := by decide +kernel
  rw [hs] at h
  norm_num at h
  have herr := (abs_le.mp (cTau_truncation_error (w:=30) (by decide))).2
  linarith

end
end AllScalesEPSElliott
