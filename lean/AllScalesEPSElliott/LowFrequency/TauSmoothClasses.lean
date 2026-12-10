import AllScalesEPSElliott.LowFrequency.SmoothDeletion
import AllScalesEPSElliott.LowFrequency.SmoothPairSieveSquarefreeTail
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Filter Real

noncomputable section

/-- Required difference Ω(n+1)−Ω(n) of the rough factors for this smooth pair. -/
def tauClassShift (q : ℕ × ℕ) : ℤ :=
  ((tau q.1).factorization 2 : ℤ) - (tau q.2).factorization 2

def tauOddMatch (q : ℕ × ℕ) : Prop := oddPart (tau q.1) = oddPart (tau q.2)

private theorem tau_pos {d : ℕ} (hd : d ≠ 0) : 0 < tau d :=
  Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hd⟩

private theorem scaled_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (k j : ℕ) :
    a*2^k = b*2^j ↔ oddPart a = oddPart b ∧
      (j:ℤ)-k = (a.factorization 2 : ℤ) - b.factorization 2 := by
  constructor
  · intro h
    have hp := congrArg (fun n : ℕ => n.factorization 2) h
    simp only [Nat.factorization_mul ha (pow_ne_zero _ (by decide : 2 ≠ 0)),
      Nat.factorization_mul hb (pow_ne_zero _ (by decide : 2 ≠ 0)), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two] at hp
    have ho := congrArg oddPart h
    rw [Nat.mul_comm a, Nat.mul_comm b] at ho
    have heq (n m : ℕ) : oddPart (2^m*n) = oddPart n := Nat.ordCompl_self_pow_mul n m Nat.prime_two
    exact ⟨(heq a k).symm.trans (ho.trans (heq b j)),by omega⟩
  · rintro ⟨ho,hk⟩
    have hpow : a.factorization 2 + k = b.factorization 2 + j := by omega
    calc
      _ = 2^(a.factorization 2 + k) * oddPart a := by
        rw [pow_add, mul_right_comm, show 2 ^ a.factorization 2 * oddPart a = a from
          Nat.ordProj_mul_ordCompl_eq_self a 2]
      _ = 2^(b.factorization 2 + j) * oddPart b := by rw [hpow,ho]
      _ = b*2^j := by
        rw [pow_add, mul_right_comm, show 2 ^ b.factorization 2 * oddPart b = b from
          Nat.ordProj_mul_ordCompl_eq_self b 2]

/-- The integer shift is fixed by the two smooth divisor counts, including its sign. -/
theorem tau_eq_iff_smooth_class {n w : ℕ} (hn : n ≠ 0)
    (h0 : Squarefree (roughPart w n)) (h1 : Squarefree (roughPart w (n+1))) :
    tau n = tau (n+1) ↔
      tauOddMatch (smoothPart w n,smoothPart w (n+1)) ∧
      (bigOmegaAbove w (n+1):ℤ)-bigOmegaAbove w n = tauClassShift (smoothPart w n,smoothPart w (n+1)) := by
  rw [tau_smooth_rough_squarefree hn h0,tau_smooth_rough_squarefree (Nat.succ_ne_zero n) h1]
  exact scaled_eq (tau_pos (ne_zero_of_dvd_ne_zero hn (smoothPart_dvd w n))).ne'
    (tau_pos (ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero n) (smoothPart_dvd w (n+1)))).ne' _ _

/-- Prescribed pairs retained after deleting large smooth parts or large smooth divisor counts. -/
def tauClasses (T H : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Icc 1 ⌊T⌋₊) ×ˢ (Icc 1 ⌊T⌋₊)).filter (fun j => j.1.Coprime j.2 ∧
      (tau j.1:ℝ) ≤ H ∧ (tau j.2:ℝ) ≤ H ∧ tauOddMatch j)

private theorem class_mem (j : ℕ × ℕ) (T H : ℝ) :
    j ∈ tauClasses T H ↔
    (0 < j.1 ∧ j.1 ≤ ⌊T⌋₊) ∧ (0 < j.2 ∧ j.2 ≤ ⌊T⌋₊) ∧ j.1.Coprime j.2 ∧
      (tau j.1:ℝ) ≤ H ∧ (tau j.2:ℝ) ≤ H ∧ tauOddMatch j := by
  simp only [tauClasses,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  tauto

theorem tauClasses_card_le (T H : ℝ) : (tauClasses T H).card ≤ ⌊T⌋₊ ^ 2 := by
  classical
  unfold tauClasses
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  simp [Nat.card_Icc,pow_two]

theorem tauClassShift_bound {T H : ℝ} {j : ℕ × ℕ} (hj : j ∈ tauClasses T H) :
    |(tauClassShift j : ℝ)| ≤ 2*log H := by
  obtain ⟨⟨hd,_⟩,⟨he,_⟩,_,h1,h2,_⟩ := (class_mem j T H).mp hj
  have hbound (v : ℕ) (hv : 0 < v) (hvH : (v:ℝ) ≤ H) :
      (v.factorization 2:ℝ) ≤ 2*log H := by
    have hle := Nat.ordProj_le 2 hv.ne'
    change 2 ^ v.factorization 2 ≤ v at hle
    have hl := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _)
      ((show (2:ℝ)^v.factorization 2 ≤ v by exact_mod_cast hle).trans hvH)
    rw [Real.log_pow] at hl
    have hh := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ log 2 by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α:=ℝ) (v.factorization 2))
    linarith only [hl,hh]
  unfold tauClassShift
  push_cast
  rw [abs_le]
  constructor <;> linarith only [hbound _ (tau_pos hd.ne') h1,hbound _ (tau_pos he.ne') h2,
    Nat.cast_nonneg (α:=ℝ) ((tau j.1).factorization 2),Nat.cast_nonneg (α:=ℝ) ((tau j.2).factorization 2)]

private def pairAt (w n : ℕ) := (smoothPart w n,smoothPart w (n+1))

def tauClassStarts (N w : ℕ) (T H : ℝ) : Finset ℕ := by
  classical
  exact (Ico N (2*N)).filter (fun n => pairAt w n ∈ tauClasses T H ∧
    (bigOmegaAbove w (n+1):ℤ)-bigOmegaAbove w n = tauClassShift (pairAt w n))

/-- Exact partition of the retained sum into disjoint arithmetic smooth classes. -/
theorem tauClassStarts_sum (N w : ℕ) (T H : ℝ) :
    (tauClassStarts N w T H).card = ∑ j ∈ tauClasses T H,
      ((Ico N (2*N)).filter (fun n => (smoothPart w n,smoothPart w (n+1)) = j ∧
        (bigOmegaAbove w (n+1):ℤ)-bigOmegaAbove w n = tauClassShift j)).card := by
  let A := (Ico N (2*N)).filter (fun n => (bigOmegaAbove w (n+1):ℤ)-bigOmegaAbove w n = tauClassShift (pairAt w n))
  have hh := Finset.sum_card_fiberwise_eq_card_filter A (tauClasses T H) (pairAt w)
  have he : A.filter (fun n => pairAt w n ∈ tauClasses T H) = tauClassStarts N w T H := by
    ext n; simp only [A,tauClassStarts,Finset.mem_filter]; tauto
  rw [← he,← hh]
  refine Finset.sum_congr rfl fun j _ => congrArg Finset.card ?_
  ext n
  simp only [A, Finset.mem_filter]
  change (_ ∧ _ = tauClassShift (pairAt w n)) ∧ pairAt w n = j ↔ _ ∧ pairAt w n = j ∧ _
  by_cases hj : pairAt w n = j <;> simp [hj,and_comm]

theorem tau_shifted_divisor_tail (w N : ℕ) (hN : 0 < N) (H : ℝ) :
    let D := (range (2*N)).filter (fun k => H < (tau (smoothPart w (k+1)):ℝ))
    let E := (Ico N (2*N)).filter (fun n =>
      H < (tau (smoothPart w n):ℝ) ∨ H < (tau (smoothPart w (n+1)):ℝ))
    E.card ≤ D.card + D.card := by
  intro D E
  let A := (Ico N (2*N)).filter fun n => H < (tau (smoothPart w n):ℝ)
  let B := (Ico N (2*N)).filter fun n => H < (tau (smoothPart w (n+1)):ℝ)
  have hsub : E ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hi,h|h⟩ := Finset.mem_filter.mp hn
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hA : A.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun n => n-1)
    · intro n hn
      obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hn
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
      have he : n-1+1 = n := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show n-1<2*N by omega),by simpa only [he] using hh⟩
    · intro i hi j hj he
      have ha := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
      have hb := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
      change i-1 = j-1 at he
      omega
  have hB : B ⊆ D := by
    intro n hn
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2,h⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans
    (Nat.add_le_add hA (Finset.card_le_card hB)))

/-- Remove all three exceptional events once, before summing the smooth classes. -/
theorem tau_smooth_class_reduction (hM : MertensInput) (hR : SmoothNumberTailInput) :
    ∃ B > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ w : ℕ in atTop,
      ∀ (N : ℕ) (T H : ℝ), 0 < N → 2 ≤ w → (w:ℝ) ≤ T → T ≤ 2*N+1 → 0 < H →
      |(((Ico N (2*N)).filter (fun n => tau n = tau (n+1))).card:ℝ) -
        (tauClassStarts N w T H).card| ≤
        4*N/w + B*(2*N+1)*exp (-c*log T/log w) + 4*D*N*log w/H := by
  obtain ⟨B,hB,c,hc,hsize⟩ := global_smooth_deletion hR
  obtain ⟨D,hD,hdiv⟩ := smooth_tau_truncation hM
  refine ⟨B,hB,c,hc,D,hD,hdiv.mono ?_⟩
  intro w hw N T H hN hw2 hwT hT hH
  let I := Ico N (2*N)
  let S := I.filter (fun n => tau n = tau (n+1))
  let P := tauClassStarts N w T H
  let R := I.filter (fun n => ¬Squarefree (roughPart w n) ∨ ¬Squarefree (roughPart w (n+1)))
  let A := smoothExceptional (2*N) w T
  let F := I.filter (fun n => H < (tau (smoothPart w n):ℝ) ∨ H < (tau (smoothPart w (n+1)):ℝ))
  let E := (R ∪ A) ∪ F
  have agree (n : ℕ) (hn : n ∈ I) (hne : n ∉ E) : n ∈ S ↔ n ∈ P := by
    have hn' := Finset.mem_Ico.mp hn
    have hn0 := hN.trans_le hn'.1
    have hbad : n ∉ R ∧ n ∉ A ∧ n ∉ F := by simpa [E, or_assoc] using hne
    have hR' : Squarefree (roughPart w n) ∧ Squarefree (roughPart w (n+1)) := by
      simpa [R,hn] using hbad.1
    have hn1 : n ∈ Icc 1 (2*N) := Finset.mem_Icc.mpr ⟨hn0,hn'.2.le⟩
    have hA' : (smoothPart w n:ℝ) ≤ T ∧ (smoothPart w (n+1):ℝ) ≤ T := by
      simpa [A,smoothExceptional,hn1] using hbad.2.1
    have hF' : (tau (smoothPart w n):ℝ) ≤ H ∧ (tau (smoothPart w (n+1)):ℝ) ≤ H := by
      simpa [F,hn] using hbad.2.2
    have hd := smoothPart_dvd w n
    have he := smoothPart_dvd w (n+1)
    have hdpos := Nat.pos_of_dvd_of_pos hd hn0
    have hepos := Nat.pos_of_dvd_of_pos he (Nat.succ_pos n)
    have hco := Nat.Coprime.of_dvd hd he (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))
    have hclass : pairAt w n ∈ tauClasses T H ↔ tauOddMatch (pairAt w n) := by
      rw [class_mem]
      simp only [pairAt, hdpos, hepos, Nat.le_floor hA'.1, Nat.le_floor hA'.2,
        hF'.1,hF'.2,true_and]
      exact and_iff_right hco
    have hnI : n ∈ Ico N (2*N) := hn
    simp only [S,P,tauClassStarts,Finset.mem_filter,hn,hnI,true_and,hclass]
    exact tau_eq_iff_smooth_class hn0.ne' hR'.1 hR'.2
  have sub (S' P' : Finset ℕ) (hi : S' ⊆ I) (h : ∀ n ∈ I, n ∉ E → n ∈ S' → n ∈ P') :
      (S'.card:ℝ) ≤ (P'.card:ℝ)+E.card := by
    have Hsub : S' ⊆ P' ∪ E := by
      intro n hn
      by_cases he : n ∈ E
      · exact Finset.mem_union_right _ he
      · exact Finset.mem_union_left _ (h n (hi hn) he hn)
    exact_mod_cast (Finset.card_le_card Hsub).trans (Finset.card_union_le ..)
  have hl := sub S P (Finset.filter_subset _ _) (fun n hn he => (agree n hn he).mp)
  have hr := sub P S (Finset.filter_subset _ _) (fun n hn he => (agree n hn he).mpr)
  have hs := hsize (2*N) w T hw2 hwT (by simpa using hT)
  change (A.card:ℝ) ≤ _ at hs
  have hrough := rough_squarefree_dyadic_exception (w:=w) hN (by omega)
  change (R.card:ℝ) ≤ _ at hrough
  have hfst := hw (2*N) H hH
  let Hset := (range (2*N)).filter (fun k => H < (tau (smoothPart w (k+1)):ℝ))
  change (Hset.card:ℝ) ≤ _ at hfst
  have hsh : F.card ≤ Hset.card + Hset.card := tau_shifted_divisor_tail w N hN H
  have hsum : E.card ≤ R.card+A.card+F.card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)
  have hh : (E.card:ℝ) ≤ R.card+(A.card:ℝ)+(F.card:ℝ) := by exact_mod_cast hsum
  have hsh' : (F.card:ℝ) ≤ Hset.card+(Hset.card:ℝ) := by exact_mod_cast hsh
  push_cast at hfst hs
  change |(S.card:ℝ)-(P.card:ℝ)| ≤ _
  rw [abs_le]
  rw [show 4*D*N*log w/H = 2*(D*(2*N)*log w/H) by ring]
  constructor <;> linarith only [hh,hsh',hl,hr,hfst,hs,hrough]

end
end AllScalesEPSElliott
