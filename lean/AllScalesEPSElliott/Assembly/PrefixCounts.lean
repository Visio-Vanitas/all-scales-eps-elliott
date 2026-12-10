import AllScalesEPSElliott.Assembly.DyadicToPrefix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Real
noncomputable section

private def strictPrefix (f : ℕ → ℕ) (m : ℤ) (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun (n : ℕ) => (n:ℝ) < x ∧ (f (n+1):ℤ) - f n = m

def dyadicDiffCount (f : ℕ → ℕ) (m : ℤ) (x : ℝ) : ℕ :=
  ((Icc 1 ⌊2*x⌋₊).filter fun (n : ℕ) => x ≤ (n:ℝ) ∧ (n:ℝ) < 2*x ∧ (f (n+1):ℤ)-f n=m).card

private theorem strict_bound (f : ℕ → ℕ) (m : ℤ) (x : ℝ) (hx : 0 ≤ x) :
    ((strictPrefix f m x).card:ℝ) ≤ x := by
  have h : (strictPrefix f m x).card ≤ ⌊x⌋₊ :=
    (card_le_card (filter_subset ..)).trans (by simp)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hx)

private theorem strict_dyadic (f : ℕ → ℕ) (m : ℤ) {x : ℝ} (_hx : 0 ≤ x) :
    ((strictPrefix f m (2*x)).card:ℝ)-(strictPrefix f m x).card = dyadicDiffCount f m x := by
  have hsub : strictPrefix f m x ⊆ strictPrefix f m (2*x) := by
    intro n hn
    obtain ⟨h,hn',hfm⟩ := mem_filter.mp hn
    have h₁ := (mem_Icc.mp h).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,Nat.le_floor (by linarith)⟩,by linarith,hfm⟩
  have heq : strictPrefix f m (2*x) \ strictPrefix f m x =
      (Icc 1 ⌊2*x⌋₊).filter fun (n : ℕ) => x ≤ (n:ℝ) ∧ (n:ℝ)<2*x ∧ (f (n+1):ℤ)-f n=m := by
    ext n
    simp only [mem_sdiff, strictPrefix, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hn, hn'⟩, h₁, h₂⟩, hnot⟩
      exact ⟨⟨hn,hn'⟩,le_of_not_gt (fun hh => hnot ⟨⟨hn,Nat.le_floor hh.le⟩,hh,h₂⟩),h₁,h₂⟩
    · rintro ⟨hb,hx',hn,hfm⟩
      exact ⟨⟨hb,hn,hfm⟩,fun h => (not_lt_of_ge hx') h.2.1⟩
  rw [dyadicDiffCount, ← heq, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]

private theorem endpoint_error (f : ℕ → ℕ) (m : ℤ) (X : ℝ) :
    |(countDiff f X m:ℝ) - (strictPrefix f m X).card| ≤ 1 := by
  let S := (Icc 1 ⌊X⌋₊).filter (fun n => (f (n+1):ℤ) - f n = m)
  have hs : strictPrefix f m X ⊆ S := fun n hn =>
    mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.2⟩
  have hsub : S \ strictPrefix f m X ⊆ {⌊X⌋₊} := by
    intro n hn
    obtain ⟨hn,hm⟩ := mem_sdiff.mp hn
    obtain ⟨hI,hf⟩ := mem_filter.mp hn
    have h1 := (mem_Icc.mp hI).1
    have hle := (mem_Icc.mp hI).2
    have hX : X ≤ (n:ℝ) := le_of_not_gt (fun hh => hm (mem_filter.mpr ⟨hI,hh,hf⟩))
    exact mem_singleton.mpr (le_antisymm hle (Nat.floor_le_of_le hX))
  have h := card_le_card hsub
  rw [card_sdiff_of_subset hs, card_singleton] at h
  change |(S.card:ℝ) - (strictPrefix f m X).card| ≤ 1
  rw [← Nat.cast_sub (card_le_card hs), abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast h

/-- A half-open dyadic counting estimate implies the closed-prefix estimate,
uniformly in any integer displacement m. -/
theorem countDiff_of_dyadic {X D E : ℝ} (hX : 1 ≤ X) (hE : 0 ≤ E)
    (f : ℕ → ℕ) (m : ℤ)
    (h : ∀ x ∈ Set.Icc (√X/2) (X/2), |(dyadicDiffCount f m x:ℝ)-x*D| ≤ x*E) :
    |(countDiff f X m:ℝ)-X*D| ≤ 1 + (X*E + √X*(1+|D|)) := by
  let F (x : ℝ) := ((strictPrefix f m x).card:ℝ)
  have hdy := dyadic_to_prefix hX hE F
    (fun y hy => by simpa only [F, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] using strict_bound f m y hy)
    (M:=D) (fun x hx => by
      have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
      simpa only [F, strict_dyadic f m hx0] using h x hx)
  exact (abs_sub_le (countDiff f X m:ℝ) (F X) (X*D)).trans (add_le_add (endpoint_error f m X) hdy)

end
end AllScalesEPSElliott
