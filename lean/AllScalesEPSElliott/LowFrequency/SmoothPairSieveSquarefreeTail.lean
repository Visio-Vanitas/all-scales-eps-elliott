import AllScalesEPSElliott.LowFrequency.SmoothPairSieve
import AllScalesEPSElliott.LowFrequency.TauOddPartConstant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset

noncomputable section

private theorem squarefree_failure {n w : ℕ} (hn : n ≠ 0) (h : ¬ Squarefree (roughPart w n)) :
    ∃ p ∈ Ioc w n, p^2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,hp2⟩ := h
  have hr : roughPart w n ∣ n := ⟨smoothPart w n,by rw [mul_comm,smooth_rough_product hn]⟩
  have hd := hp2.trans hr
  have hdiv : p ∣ n := (dvd_mul_right p p).trans hd
  have hpw : w < p := by
    by_contra! hsmall
    have hin := hp.mem_primeFactors hdiv hn
    have hexp := hp.factorization_pos_of_dvd hn hdiv
    have hpart : p ∣ smoothPart w n :=
      (dvd_pow_self p (Nat.ne_of_gt hexp)).trans
        (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) (Finset.mem_filter.mpr ⟨hin,hsmall⟩))
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpart ((dvd_mul_right p p).trans hp2)
      (smooth_rough_coprime hn)
  exact ⟨p, Finset.mem_Ioc.mpr ⟨hpw,Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv⟩,
    by simpa only [pow_two] using hd⟩

private theorem sum_squares_tail (w M : ℕ) (hw : 0 < w) :
    (∑ p ∈ Ioc w M, 1 / (p:ℝ)^2) ≤ 1 / (w:ℝ) := by
  by_cases hm : w ≤ M
  · suffices (∑ p ∈ Ioc w M, 1/(p:ℝ)^2) ≤ 1/(w:ℝ)-1/(M:ℝ) from
      this.trans (sub_le_self _ (by positivity))
    induction M, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hm,Finset.sum_insert (by simp)]
      have hm0 : 0 < (m:ℝ) := by exact_mod_cast hw.trans_le hm
      have hs : 1/((m:ℝ)+1)^2 ≤ 1/(m:ℝ)-1/((m:ℝ)+1) := by
        rw [show 1/(m:ℝ)-1/((m:ℝ)+1) = 1/((m:ℝ)*(m+1)) by field_simp; ring]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith only [hm0.le]
      push_cast
      linarith only [ih,hs]
  · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge hm),Finset.sum_empty]
    positivity

/-- Number of positive integers at most M whose rough part fails squarefreeness. -/
theorem rough_not_squarefree_count (w M : ℕ) (hw : 0 < w) :
    (((Ioc 0 M).filter (fun n => ¬Squarefree (roughPart w n))).card : ℝ) ≤ M / (w:ℝ) := by
  let F (p : ℕ) := (Ioc 0 M).filter (fun n => p^2 ∣ n)
  have hsub : ((Ioc 0 M).filter (fun n => ¬Squarefree (roughPart w n))) ⊆ (Ioc w M).biUnion F := by
    intro n hn
    obtain ⟨hi,hq⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0,hnM⟩ := Finset.mem_Ioc.mp hi
    obtain ⟨p,hp,h2⟩ := squarefree_failure hn0.ne' hq
    obtain ⟨hpw,hpn⟩ := Finset.mem_Ioc.mp hp
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_Ioc.mpr ⟨hpw,hpn.trans hnM⟩,
      Finset.mem_filter.mpr ⟨hi,h2⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have H (p : ℕ) : ((F p).card : ℝ) ≤ M * (1 / (p:ℝ)^2) := by
    dsimp [F]
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    convert (Nat.cast_div_le (α:=ℝ) (m:=M) (n:=p^2)) using 1
    push_cast
    ring
  refine (show (_:ℝ) ≤ ∑ p ∈ Ioc w M, ((F p).card:ℝ) by exact_mod_cast hcard).trans ?_
  refine (Finset.sum_le_sum (fun p _ => H p)).trans ?_
  rw [← Finset.mul_sum,div_eq_mul_inv]
  simpa only [one_div] using mul_le_mul_of_nonneg_left (sum_squares_tail w M hw) (Nat.cast_nonneg M)

/-- A single global exceptional set for both shifts, with an explicit dyadic O(N/w) bound. -/
theorem rough_squarefree_dyadic_exception {N w : ℕ} (hN : 0 < N) (hw : 0 < w) :
    (((Ico N (2*N)).filter (fun n =>
      ¬Squarefree (roughPart w n) ∨ ¬Squarefree (roughPart w (n+1)))).card : ℝ) ≤ 4*N/(w:ℝ) := by
  let S := (Finset.Ioc 0 (2*N)).filter (fun n => ¬Squarefree (roughPart w n))
  let T := (Finset.Ico N (2*N)).filter (fun n => ¬Squarefree (roughPart w (n+1)))
  have hT : T.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun n => n+1)
    · intro n hn
      obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.succ_pos n,(Finset.mem_Ico.mp hi).2⟩,hs⟩
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have hsub : ((Ico N (2*N)).filter (fun n =>
      ¬Squarefree (roughPart w n) ∨ ¬Squarefree (roughPart w (n+1)))) ⊆ S ∪ T := by
    intro n hn
    obtain ⟨hi,h|h⟩ := Finset.mem_filter.mp hn
    · obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hN.trans_le hlo,hhi.le⟩,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hh := (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left hT _))
  have hc := rough_not_squarefree_count w (2*N) hw
  change (S.card:ℝ) ≤ _ at hc
  push_cast at hc
  refine (show (_:ℝ) ≤ (S.card:ℝ)+S.card by exact_mod_cast hh).trans ?_
  calc
    (S.card:ℝ)+S.card ≤ 2*((2:ℝ)*N/w) := by linarith only [hc]
    _ = _ := by ring

end
end AllScalesEPSElliott
