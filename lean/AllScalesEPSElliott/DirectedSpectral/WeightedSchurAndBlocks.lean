import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Block multiplicity and prefix comparison. The counting argument and real estimate
are adapted from `UniformDyadicChowla.Spectral.StridedBlockMultiplicity` and
`UniformDyadicChowla.Spectral.PrefixComparison`. The final estimate allows complex rows
and, more generally, coefficients in any real normed space. -/

namespace AllScalesEPSElliott.DirectedSpectral

/-- The block starts one stride after its origin. -/
def stridedBlock (t M h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).image (fun j => t + j * h)

/-- Origins below the prefix cut whose block contains both endpoints of the edge. -/
def edgeOrigins (N M h n r : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun t =>
    n ∈ stridedBlock t M h ∧ n + r * h ∈ stridedBlock t M h)

def edgeMultiplicity (N M h n r : ℕ) : ℕ := (edgeOrigins N M h n r).card

private lemma mem_origins_iff {N M h n r t : ℕ} (hh : 0 < h) :
    t ∈ edgeOrigins N M h n r ↔
    t < N ∧ ∃ j, 1 ≤ j ∧ j + r ≤ M ∧ t + j * h = n := by
  rw [edgeOrigins, Finset.mem_filter]
  simp only [Finset.mem_range, stridedBlock,
    Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨ht, ⟨j, ⟨hj, _⟩, he⟩, k, ⟨_, hk⟩, he'⟩
    have heq : k * h = (j + r) * h := by rw [Nat.add_mul]; omega
    have hkj := Nat.eq_of_mul_eq_mul_right hh heq
    exact ⟨ht, j, hj, by omega, he⟩
  · rintro ⟨ht, j, hj, hjr, rfl⟩
    exact ⟨ht, ⟨j, ⟨hj, by omega⟩, rfl⟩,
      j + r, ⟨by omega, hjr⟩, by rw [Nat.add_mul, Nat.add_assoc]⟩

private def indices (N M h n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (M-r)).filter (fun j => j * h ≤ n ∧ n - j * h < N)

private lemma origins_card {N M h n r : ℕ} (hh : 0 < h) :
    edgeMultiplicity N M h n r = (indices N M h n r).card := by
  symm
  apply Finset.card_nbij (fun j => n - j * h)
  · intro j hj
    simp only [indices, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
    exact (mem_origins_iff hh).2 ⟨hj.2.2, j, hj.1.1, by omega, Nat.sub_add_cancel hj.2.1⟩
  · intro j hj k hk he
    simp only [indices, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj hk
    exact Nat.eq_of_mul_eq_mul_right hh (by dsimp at he; omega)
  · intro t ht
    obtain ⟨htN, j, hj, hjr, he⟩ := (mem_origins_iff hh).1 ht
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, by omega⟩, by omega⟩, by dsimp; omega⟩

theorem edgeMultiplicity_le {N M h n r : ℕ} (hh : 0 < h) :
    edgeMultiplicity N M h n r ≤ M - r := by
  rw [origins_card hh]
  exact (Finset.card_le_card (Finset.filter_subset ..)).trans (by simp)

theorem edgeMultiplicity_interior {N M h n r : ℕ} (hh : 0 < h)
    (hleft : M * h ≤ n) (hright : n ≤ N) :
    edgeMultiplicity N M h n r = M - r := by
  rw [origins_card hh, indices, Finset.filter_true_of_mem]
  · simp
  · intro j hj
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hj
    have hprod := Nat.mul_le_mul_right h (show j ≤ M by omega)
    have hs := Nat.mul_pos hpos hh
    omega

theorem edgeMultiplicity_eq_zero_of_gt {N M h n r : ℕ} (hcut : N + M*h ≤ n) :
    edgeMultiplicity N M h n r = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, hmem, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hmem
  have hprod := Nat.mul_le_mul_right h (Finset.mem_Icc.mp hj).2
  have htN := Finset.mem_range.mp ht
  omega


open Finset

/-- Double counting the restrictions of a directed edge to the blocks multiplies
its original coefficient by the number of origins containing both endpoints. -/
theorem sum_overlapping_blocks {ι E : Type*} [AddCommMonoid E] (s : Finset ℕ)
    (labels : Finset ι) (r : ι → ℕ) (c : ℕ → ι → E) (N M h : ℕ) :
    ∑ t ∈ range N, ∑ n ∈ s, ∑ i ∈ labels,
        (if n ∈ stridedBlock t M h ∧ n + r i * h ∈ stridedBlock t M h then c n i else 0) =
      ∑ n ∈ s, ∑ i ∈ labels, edgeMultiplicity N M h n (r i) • c n i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp [edgeMultiplicity, edgeOrigins]

private theorem abs_row {ι : Type*} (I : Finset ι) (a c : ι → ℝ) {B D : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i ∈ I, |a i| ≤ B) (hc : ∑ i ∈ I, |c i| ≤ D) :
    |∑ i ∈ I, a i * c i| ≤ B * D := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ I, B * |c i| := sum_le_sum fun i hi => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha i hi) (abs_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hc hB

private theorem abs_range {f : ℕ → ℝ} {B : ℝ} (k : ℕ) (hf : ∀ n < k, |f n| ≤ B) :
    |∑ n ∈ range k, f n| ≤ (k : ℝ) * B := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa using (sum_le_sum (s := range k) (g := fun _ => B) (fun n hn => hf n (mem_range.mp hn)))

/-- The cut `N ≤ T ≤ N+1` covers `N = floor T`. Rows are indexed by their positive
initial endpoint. The sum extends past `N` to include every block endpoint. -/
theorem prefix_comparison {ι : Type*} (I : Finset ι) (r : ι → ℕ) (c : ℕ → ι → ℝ)
    {N M h R : ℕ} {D T : ℝ} (hh : 0 < h) (hM : 0 < M) (hN : 0 < N)
    (hfit : M*h ≤ N) (hR : ∀ i ∈ I, r i ≤ R) (hD : 0 ≤ D)
    (hrow : ∀ n, ∑ i ∈ I, |c n i| ≤ D) (hT : (N : ℝ) ≤ T) (hfloor : T ≤ N+1) :
    |(∑ k ∈ range (N + M*h), ∑ i ∈ I,
       (edgeMultiplicity N M h (k+1) (r i) : ℝ) * c (k+1) i) / ((M : ℝ) * N) -
     (∑ k ∈ range N, ∑ i ∈ I, c (k+1) i) / T| ≤
       D * ((R : ℝ) / M + 2 * (M*h : ℕ) / N + 1 / T) := by
  let b := M*h
  let W (k : ℕ) := ∑ i ∈ I, (edgeMultiplicity N M h (k+1) (r i) : ℝ) * c (k+1) i
  let F (k : ℕ) := ∑ i ∈ I, c (k+1) i
  let E (k : ℕ) := W k - M * F k
  have eRep (k : ℕ) : E k = ∑ i ∈ I,
      ((edgeMultiplicity N M h (k+1) (r i) : ℝ) - M) * c (k+1) i := by
    simp only [E, W, F, mul_sum, sub_mul, sum_sub_distrib]
  have small (k i : ℕ) : edgeMultiplicity N M h (k+1) i ≤ M :=
    (edgeMultiplicity_le hh).trans (Nat.sub_le ..)
  have wBound (k : ℕ) : |W k| ≤ M * D := by
    apply abs_row I _ _ (Nat.cast_nonneg _) _ (hrow _)
    intro i _
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast small k (r i)
  have eBound (k : ℕ) : |E k| ≤ M * D := by
    rw [eRep]; apply abs_row I _ _ (Nat.cast_nonneg _) _ (hrow _)
    intro i _
    have he : (edgeMultiplicity N M h (k+1) (r i) : ℝ) ≤ M := by exact_mod_cast small k (r i)
    rw [abs_of_nonpos (sub_nonpos.mpr he)]
    linarith only [Nat.cast_nonneg (α := ℝ) (edgeMultiplicity N M h (k+1) (r i))]
  have interior (k : ℕ) (hk : b ≤ k+1) (hkN : k+1 ≤ N) : |E k| ≤ R * D := by
    rw [eRep]; apply abs_row I _ _ (Nat.cast_nonneg _) _ (hrow _)
    intro i hi
    rw [edgeMultiplicity_interior hh hk hkN]
    have ha : ((M-r i : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M (r i)
    have hb : (M : ℝ) ≤ (M-r i : ℕ) + (R : ℝ) := by
      exact_mod_cast (show M ≤ M-r i + R by have := hR i hi; omega)
    rw [abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith only [hb]
  have hdecomp : b + (N-b) = N := by dsimp [b]; omega
  have sumE : |∑ k ∈ range N, E k| ≤ (b : ℝ)*(M*D) + N*(R*D) := by
    conv_lhs => rw [← hdecomp, sum_range_add]
    apply (abs_add_le ..).trans
    apply add_le_add (abs_range b (fun k _ => eBound k))
    apply (abs_range (N-b) (fun k hk => interior _ (by omega) (by omega))).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N b) (by positivity)
  let P := ∑ k ∈ range N, F k
  let B := ∑ k ∈ range (N+b), W k
  have raw : |B - M*P| ≤ (b : ℝ)*(M*D) + N*(R*D) + b*(M*D) := by
    have hid : B - M*P = (∑ k ∈ range N, E k) + ∑ k ∈ range b, W (N+k) := by
      simp only [B, P, E, sum_range_add, sum_sub_distrib, mul_sum]
      ring
    rw [hid]
    exact (abs_add_le ..).trans (add_le_add sumE (abs_range b (fun k _ => wBound _)))
  have pBound : |P| ≤ N * D := abs_range N (fun k _ =>
    (abs_sum_le_sum_abs _ I).trans (hrow (k+1)))
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hTp : 0 < T := hNp.trans_le hT
  have hMN := mul_pos hMp hNp
  have hNT := mul_pos hNp hTp
  have hn : |P * (T-N)| ≤ N * D := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hT)]
    calc
      _ ≤ |P| * 1 := mul_le_mul_of_nonneg_left (by linarith only [hfloor]) (abs_nonneg _)
      _ ≤ _ := by simpa using pBound
  change |B / (M * (N : ℝ)) - P/T| ≤ _
  rw [show B / (M * (N : ℝ)) - P/T =
    (B-M*P)/(M*N) + (P*(T-N))/(N*T) by field_simp; ring]
  apply (abs_add_le ..).trans
  rw [abs_div, abs_div, abs_of_pos hMN, abs_of_pos hNT]
  apply (add_le_add (div_le_div_of_nonneg_right raw hMN.le)
    (div_le_div_of_nonneg_right hn hNT.le)).trans_eq
  change _ = D * ((R : ℝ) / M + 2 * (b : ℝ) / N + 1 / T)
  field_simp
  ring

/-- Weighted row coefficients may lie in any real normed space, including the complex
numbers. The norming functional is chosen only after taking the prefix difference. -/
theorem prefix_comparison_norm {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) (r : ι → ℕ) (c : ℕ → ι → E)
    {N M h R : ℕ} {D T : ℝ} (hh : 0 < h) (hM : 0 < M) (hN : 0 < N)
    (hfit : M*h ≤ N) (hR : ∀ i ∈ I, r i ≤ R) (hD : 0 ≤ D)
    (hrow : ∀ n, ∑ i ∈ I, ‖c n i‖ ≤ D) (hT : (N : ℝ) ≤ T) (hfloor : T ≤ N+1) :
    ‖((M : ℝ) * N)⁻¹ • (∑ k ∈ range (N + M*h), ∑ i ∈ I,
       (edgeMultiplicity N M h (k+1) (r i) : ℝ) • c (k+1) i) -
      T⁻¹ • (∑ k ∈ range N, ∑ i ∈ I, c (k+1) i)‖ ≤
       D * ((R : ℝ) / M + 2 * (M*h : ℕ) / N + 1 / T) := by
  let x := ((M : ℝ) * N)⁻¹ • (∑ k ∈ range (N + M*h), ∑ i ∈ I,
       (edgeMultiplicity N M h (k+1) (r i) : ℝ) • c (k+1) i) -
      T⁻¹ • (∑ k ∈ range N, ∑ i ∈ I, c (k+1) i)
  change ‖x‖ ≤ _
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℝ x
  have hrow' (n : ℕ) : ∑ i ∈ I, |g (c n i)| ≤ D := by
    refine (sum_le_sum fun i _ => ?_).trans (hrow n)
    exact (g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg)
  have hp := prefix_comparison I r (fun n i => g (c n i)) hh hM hN hfit hR hD hrow' hT hfloor
  change g x = ‖x‖ at hx
  rw [← hx]
  apply (le_abs_self _).trans
  simpa only [x, map_sub, map_smul, map_sum, smul_eq_mul, div_eq_inv_mul] using hp

end AllScalesEPSElliott.DirectedSpectral

namespace AllScalesEPSElliott.DirectedSpectral

open Finset

/-- A localized weighted Schur test on a finite set. The multiplier `b` may vary
between connected components. Only the entry norms have to be symmetric. -/
theorem weighted_schur_sq {ι : Type*} (s : Finset ι) (A : ι → ι → ℂ)
    (w b : ι → ℝ) (v : ι → ℂ) (hw : ∀ i ∈ s, 0 < w i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, ‖A i j‖ = ‖A j i‖)
    (hlevel : ∀ i ∈ s, ∀ j ∈ s, A i j ≠ 0 → b i = b j)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, ‖A i j‖ * w j ≤ b i * w i) :
    ∑ i ∈ s, ‖∑ j ∈ s, A i j * v j‖ ^ 2 ≤ ∑ i ∈ s, (b i) ^ 2 * ‖v i‖ ^ 2 := by
  let g (i j : ι) := ‖A i j‖ * ‖v j‖ ^ 2 / w j
  have hg (i j : ι) (hj : j ∈ s) : 0 ≤ g i j :=
    div_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (hw j hj).le
  have hfirst (i : ι) (hi : i ∈ s) :
      ‖∑ j ∈ s, A i j * v j‖ ^ 2 ≤ b i * w i * ∑ j ∈ s, g i j := by
    have htriangle := norm_sum_le s (fun j => A i j * v j)
    simp only [norm_mul] at htriangle
    apply (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans
    apply (sum_sq_le_sum_mul_sum_of_sq_le_mul s (f := fun j => ‖A i j‖ * w j)
      (g := g i) (fun j hj => mul_nonneg (norm_nonneg _) (hw j hj).le)
      (fun j hj => hg i j hj) ?_).trans
    · exact mul_le_mul_of_nonneg_right (hrow i hi) (sum_nonneg fun j hj => hg i j hj)
    · intro j hj
      dsimp [g]
      apply le_of_eq
      field_simp [(hw j hj).ne']
  calc
    _ ≤ ∑ i ∈ s, b i * w i * ∑ j ∈ s, g i j := sum_le_sum hfirst
    _ = ∑ j ∈ s, (b j * ‖v j‖ ^ 2 / w j) * ∑ i ∈ s, ‖A j i‖ * w i := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      by_cases haz : A i j = 0
      · simp [g, ← hsym i hi j hj, haz]
      · rw [← hsym i hi j hj, hlevel i hi j hj haz]
        dsimp [g]
        ring
    _ ≤ ∑ j ∈ s, (b j * ‖v j‖ ^ 2 / w j) * (b j * w j) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hrow j hj)
        (div_nonneg (mul_nonneg (hb j hj) (sq_nonneg _)) (hw j hj).le)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      field_simp [(hw j hj).ne']

/-- The projected square estimate only needs the degree bound on the support of
the vector. The matrices may move the vector off the retained sites. -/
theorem sum_weighted_schur_sq {ι D : Type*} (sites : Finset ι) (labels : Finset D)
    (A : D → ι → ι → ℂ) (w : ι → ℝ) (b : D → ι → ℝ) (v : ι → ℂ)
    (hw : ∀ i ∈ sites, 0 < w i) (hb : ∀ d ∈ labels, ∀ i ∈ sites, 0 ≤ b d i)
    (hsym : ∀ d ∈ labels, ∀ i ∈ sites, ∀ j ∈ sites, ‖A d i j‖ = ‖A d j i‖)
    (hlevel : ∀ d ∈ labels, ∀ i ∈ sites, ∀ j ∈ sites, A d i j ≠ 0 → b d i = b d j)
    (hrow : ∀ d ∈ labels, ∀ i ∈ sites, ∑ j ∈ sites, ‖A d i j‖ * w j ≤ b d i * w i)
    {B : ℝ} (hdeg : ∀ i ∈ sites, v i ≠ 0 → ∑ d ∈ labels, (b d i) ^ 2 ≤ B) :
    ∑ d ∈ labels, ∑ i ∈ sites, ‖∑ j ∈ sites, A d i j * v j‖ ^ 2 ≤
      B * ∑ i ∈ sites, ‖v i‖ ^ 2 := by
  calc
    _ ≤ ∑ d ∈ labels, ∑ i ∈ sites, (b d i) ^ 2 * ‖v i‖ ^ 2 :=
      sum_le_sum fun d hd => weighted_schur_sq sites (A d) w (b d) v hw
        (hb d hd) (hsym d hd) (hlevel d hd) (hrow d hd)
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro i hi
      rw [← sum_mul]
      by_cases hv : v i = 0
      · simp [hv]
      · exact mul_le_mul_of_nonneg_right (hdeg i hi hv) (sq_nonneg _)

/-- Testing the good blocks allows different input and output vectors. Their squared
norms are summed separately, as required for a directed matrix. -/
theorem two_vector_block_test {T E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset T) (A : T → E →L[ℂ] E) (v₁ v₂ : T → E)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ s, ‖A t‖ ≤ K) :
    ‖∑ t ∈ s, inner ℂ (v₁ t) (A t (v₂ t))‖ ≤
      K * (Real.sqrt (∑ t ∈ s, ‖v₁ t‖ ^ 2) * Real.sqrt (∑ t ∈ s, ‖v₂ t‖ ^ 2)) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ t ∈ s, K * (‖v₁ t‖ * ‖v₂ t‖) := by
      apply sum_le_sum
      intro t ht
      apply (norm_inner_le_norm ..).trans
      calc
        _ ≤ ‖v₁ t‖ * (K * ‖v₂ t‖) :=
          mul_le_mul_of_nonneg_left ((A t).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt ..) hK

end AllScalesEPSElliott.DirectedSpectral
