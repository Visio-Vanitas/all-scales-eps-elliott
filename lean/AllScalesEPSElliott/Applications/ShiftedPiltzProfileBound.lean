import AllScalesEPSElliott.Applications.ShiftedPiltzCRT
import AllScalesEPSElliott.LowFrequency.TauArithmeticPhase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Per-profile low-frequency joint-band transfer, high-frequency unsmoothing, and main-term
comparison for the shifted `k`-fold Piltz divisor equation `d_k(n) = d_k(n + h)` on `n ≡ b [ZMOD l]`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap FourierTransform

noncomputable section

private def totalJLaw (S : Finset ℕ) := independentJumpLaw .total (fun p : S => (p : ℕ))
private def bandSLaw (S : Finset ℕ) := primeModelSum .total (fun p : S => (p : ℕ))

private theorem split_jlaw (S B : Finset ℕ) (hd : Disjoint S B) (hp : ∀ p ∈ S ∪ B, p.Prime) :
    MeasurePreserving (MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℤ) hd)
      ((totalJLaw S).prod (totalJLaw B)) (totalJLaw (S ∪ B)) := by
  let μ (i : ℕ) := if i.Prime then jumpLaw .total (i : ℝ)⁻¹ else Measure.dirac (0 : ℤ)
  have (i : ℕ) : IsProbabilityMeasure (μ i) := by
    by_cases hi : i.Prime
    · simp only [μ, hi, ite_true]
      exact jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hi.two_le))
    · simpa only [μ, hi, ite_false] using (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : ℤ)))
  simpa only [totalJLaw, independentJumpLaw, μ, hp _ (mem_union_left _ (Subtype.property _)),
    hp _ (mem_union_right _ (Subtype.property _)), hp _ (Subtype.property _), ite_true]
    using measurePreserving_piFinsetUnion hd μ

private theorem split_jintegral {S B T : Finset ℕ} (hd : Disjoint S B) (h : S ∪ B = T)
    (hp : ∀ p ∈ T, p.Prime) (hs : S ⊆ T) (hb : B ⊆ T) (a : S → ℤ) (G : ℤ → ℂ) :
    (∫ x, if (fun i : S => x ⟨(i : ℕ), hs i.2⟩) = a then G (∑ j : B, x ⟨(j : ℕ), hb j.2⟩) else 0 ∂totalJLaw T) =
      ((totalJLaw S).real {a} : ℂ) * ∫ y, G y ∂bandSLaw B := by
  subst T
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℤ) hd
  let F (x : ↥(S ∪ B) → ℤ) := if (fun i : S => x ⟨i, hs i.2⟩) = a then G (∑ j : B, x ⟨j, hb j.2⟩) else 0
  change (∫ x, F x ∂_) = _
  rw [← (split_jlaw S B hd hp).map_eq, integral_map e.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  let A (x : S → ℤ) : ℂ := if x = a then 1 else 0
  let g (y : B → ℤ) := G (∑ i, y i)
  have point (x : (S → ℤ) × (B → ℤ)) : F (e x) = A x.1 * g x.2 := by
    obtain ⟨x, y⟩ := x
    have h1 (i : S) : e (x, y) ⟨i, hs i.2⟩ = x i := Equiv.piFinsetUnion_left (fun _ : ℕ => ℤ) hd (f := x) (g := y) i.2 (hs i.2)
    have h2 (i : B) : e (x, y) ⟨i, hb i.2⟩ = y i := Equiv.piFinsetUnion_right (fun _ : ℕ => ℤ) hd (f := x) (g := y) i.2 (hb i.2)
    simp only [F, A, g, h1, h2]; split_ifs <;> simp
  change (∫ x, F (e x) ∂(totalJLaw S).prod (totalJLaw B)) = _
  simp_rw [point]; rw [integral_prod_mul]
  have hA : (∫ x, A x ∂totalJLaw S) = ((totalJLaw S).real {a} : ℂ) := by
    simpa [A, Set.indicator, Complex.real_smul] using integral_indicator_const (μ := totalJLaw S) (1 : ℂ) (measurableSet_singleton a)
  rw [hA, bandSLaw, primeModelSum, integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]; rfl

private theorem combined_finset_test_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (a : α → β) (ha : Set.InjOn a S) (g : α → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ j ∈ S, ‖g j‖ ≤ B) (x : β) :
    ‖∑ j ∈ S, if x = a j then g j else 0‖ ≤ B := by
  by_cases h : ∃ j ∈ S, x = a j
  · obtain ⟨i, hi, rfl⟩ := h
    rw [sum_eq_single_of_mem i hi (fun j hj hji => ite_eq_right (fun he => hji (ha hi hj he).symm)), ite_eq_left rfl]
    exact hg i hi
  · rw [sum_eq_zero (fun j hj => ite_eq_right (fun he => h ⟨j, hj, he⟩)), norm_zero]; exact hB

private theorem bigOmegaBand_eq_sum_sdiff (w z m : ℕ) :
    bigOmegaBand w z m = ∑ p ∈ z.primesLE \ w.primesLE, m.factorization p := by
  unfold bigOmegaBand
  have hsub : m.primeFactors.filter (fun p => w < p ∧ p ≤ z) ⊆ z.primesLE \ w.primesLE := fun p hp => by
    obtain ⟨hm, hw, hz⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hz, Nat.prime_of_mem_primeFactors hm⟩, fun h => hw.not_ge (Nat.mem_primesLE.mp h).1⟩
  refine Finset.sum_subset hsub fun p hp hnot => Finsupp.notMem_support_iff.mp fun h => ?_
  obtain ⟨hz, hw⟩ := mem_sdiff.mp hp
  exact hnot (mem_filter.mpr ⟨h, lt_of_not_ge fun hle => hw (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primeFactors h⟩),
    (Nat.mem_primesLE.mp hz).1⟩)

/-- Joint-band low-frequency transfer on a single residue class `n ≡ r₀ [ZMOD Mac]`,
splitting `shiftedPrimes z Mac h = shiftedPrimes w l h ∪ (z.primesLE \ w.primesLE)`. -/
theorem shifted_piltz_joint_band_residue
    {Ktr ctr v : ℝ} {N z w l h M : ℕ} {r₀ : ℤ}
    (hN1 : 1 < (N : ℝ)) (hv16 : 16 ≤ v) (hvN8 : v ≤ log N / 8)
    (hz2 : 2 ≤ z) (hzle : (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ))
    (hl : 1 ≤ l) (hh : 1 ≤ h) (hhN : h ≤ N) (hM1 : 1 ≤ M) (hMle : (M : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ))
    (hwlh : l * h ≤ w) (hwz : w ≤ z) (hPeq : shiftedPrimes z M h = shiftedPrimes z l h)
    (htr : ∀ {N z M h : ℕ} {b : ℤ} {v : ℝ},
      1 < (N : ℝ) → 16 ≤ v → v ≤ log N / 8 → 2 ≤ z → (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) →
      1 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) → 1 ≤ h → h ≤ N →
      ∀ (F : (shiftedPrimes z M h → ℤ) → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖F x‖ ≤ B) →
        ‖(∑ n ∈ (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (M : ℤ)],
            F (shiftedSmoothState z M h (shiftedSmoothPair z M h n))) -
          ((N : ℂ) / (M : ℂ)) * (∫ x, F x ∂independentJumpLaw .total (fun p : shiftedPrimes z M h => (p : ℕ)))‖ ≤
          B * Ktr * N * exp (-ctr * v))
    (S : Finset (ℕ × ℕ)) (hS : ∀ j ∈ S, goodAdmissible w l h j)
    (G : ℕ × ℕ → ℤ → ℂ) {B : ℝ} (hB : 0 ≤ B) (hG : ∀ j ∈ S, ∀ k : ℤ, ‖G j k‖ ≤ B) :
    let band := z.primesLE \ w.primesLE
    let Ir := (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ r₀ [ZMOD (M : ℤ)]
    ‖(∑ n ∈ Ir, goodClassTest w l h S G n ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n)) -
      ((N : ℂ) / (M : ℂ)) * (∑ j ∈ S, (goodPairModelMass w l h j : ℂ) *
        ∫ k, G j k ∂primeModelSum .total (fun p : band => (p : ℕ)))‖ ≤ B * Ktr * N * exp (-ctr * v) := by
  intro band Ir
  let W := shiftedPrimes w l h
  let P := shiftedPrimes z M h
  have hsW : W ⊆ P := by
    dsimp only [W, P]; rw [hPeq]; intro p hp; obtain ⟨hpw, hnd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.primesLE_mono hwz hpw, hnd⟩
  have hband_eq : P \ W = band := by dsimp only [W, P, band]; rw [hPeq]; exact shiftedPrimes_sdiff_eq_primesLE_sdiff hl hh hwlh
  have hbP : band ⊆ P := by rw [← hband_eq]; exact sdiff_subset
  have hdisj : Disjoint W band := by rw [← hband_eq]; exact Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1
  have hun : W ∪ band = P := by rw [← hband_eq]; exact union_sdiff_of_subset hsW
  let small (x : P → ℤ) (p : W) : ℤ := x ⟨p.1, hsW p.2⟩
  let bsum (x : P → ℤ) : ℤ := ∑ p : band, x ⟨p.1, hbP p.2⟩
  let test (j : ℕ × ℕ) (x : P → ℤ) : ℂ := if small x = shiftedSmoothState w l h j then G j (bsum x) else 0
  have hinj : Set.InjOn (shiftedSmoothState w l h) S := fun i hi j hj hh => goodAdmissible_injective (hS i hi) (hS j hj) hh
  have hbdd (x : P → ℤ) : ‖∑ j ∈ S, test j x‖ ≤ B :=
    combined_finset_test_bound S _ hinj (fun j => G j (bsum x)) hB (fun j hj => hG j hj _) _
  have hT := htr (b := r₀) hN1 hv16 hvN8 hz2 hzle hM1 hMle hh hhN (fun x => ∑ j ∈ S, test j x) hB hbdd
  have hcoord (n : ℕ) (hn : 0 < n) (p : W) :
      small (shiftedSmoothState z M h (shiftedSmoothPair z M h n)) p = shiftedSmoothState w l h (shiftedSmoothPair w l h n) p := by
    dsimp only [small, shiftedSmoothState, shiftedSmoothPair]
    rw [pairValuation_smoothPartOn_eq hn (hsW p.2),
      pairValuation_smoothPartOn_eq hn p.2]
  have hbsum_eq (n : ℕ) (hn : 0 < n) :
      bsum (shiftedSmoothState z M h (shiftedSmoothPair z M h n)) = (bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n := by
    dsimp only [bsum, shiftedSmoothState, shiftedSmoothPair]
    rw [Finset.sum_congr rfl fun p _ => pairValuation_smoothPartOn_eq hn (hbP p.2),
      Finset.sum_sub_distrib,
      Finset.sum_coe_sort band (fun p : ℕ => ((n + h).factorization p : ℤ)),
      Finset.sum_coe_sort band (fun p : ℕ => (n.factorization p : ℤ)),
      bigOmegaBand_eq_sum_sdiff, bigOmegaBand_eq_sum_sdiff, Nat.cast_sum, Nat.cast_sum]
  have heval (n : ℕ) (hn : n ∈ Ir) :
      (∑ j ∈ S, test j (shiftedSmoothState z M h (shiftedSmoothPair z M h n))) =
        goodClassTest w l h S G n ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n) := by
    have hn0 : 0 < n := (show 0 < N by exact_mod_cast zero_lt_one.trans hN1).trans_le (mem_Ico.mp (mem_filter.mp hn).1).1
    have hsmall : small (shiftedSmoothState z M h (shiftedSmoothPair z M h n)) = shiftedSmoothState w l h (shiftedSmoothPair w l h n) :=
      funext (hcoord n hn0)
    have hterm (j : ℕ × ℕ) (hj : j ∈ S) : test j (shiftedSmoothState z M h (shiftedSmoothPair z M h n)) =
        if shiftedSmoothPair w l h n = j then G j ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n) else 0 := by
      have hiff : shiftedSmoothState w l h (shiftedSmoothPair w l h n) = shiftedSmoothState w l h j ↔ shiftedSmoothPair w l h n = j :=
        ⟨goodAdmissible_injective (shiftedSmoothPair_goodAdmissible hn0) (hS j hj), congrArg _⟩
      simp only [test, hsmall, hiff, hbsum_eq n hn0]
    rw [sum_congr rfl hterm]; unfold goodClassTest; simp only [sum_ite_eq]
  have hprobP (p : P) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp p.2).1).two_le))
  have hprob' : IsProbabilityMeasure (totalJLaw P) := by unfold totalJLaw independentJumpLaw; infer_instance
  have hint (j : ℕ × ℕ) (hj : j ∈ S) : Integrable (test j) (totalJLaw P) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B (.of_forall fun x => by dsimp [test]; split_ifs <;> simp [hG j hj, hB])
  have hind (j : ℕ × ℕ) : (∫ x, test j x ∂totalJLaw P) =
      (goodPairModelMass w l h j : ℂ) * ∫ k, G j k ∂bandSLaw band :=
    split_jintegral hdisj hun (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1) hsW hbP _ _
  change ‖(∑ n ∈ Ir, ∑ j ∈ S, test j _) - ((N : ℂ) / (M : ℂ)) * ∫ x, ∑ j ∈ S, test j x ∂totalJLaw P‖ ≤ _ at hT
  rw [sum_congr rfl heval, integral_finsetSum S hint] at hT
  simpa only [hind, bandSLaw] using hT

/-- Per-profile smoothed transfer bound for `d_k(n) = d_k(n + h)` on `n ∈ Bac`,
with perturbation from `tauRoughDiffShift w h n` to `bigOmegaBand w z`. -/
theorem shifted_piltz_profile_transfer
    {η : 𝓢(ℝ, ℂ)} {Ktr ctr Kper Bmod U v R : ℝ} {k N z w l h T_Q : ℕ} {b : ℤ}
    {ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)}
    (hKtr : 0 ≤ Ktr) (hKper : 0 ≤ Kper) (hBmod : 0 < Bmod) (hN1 : 1 < (N : ℝ)) (_hU16 : 16 ≤ U)
    (hv16 : 16 ≤ v) (hR4 : 4 < R) (_hU16p : U = v ^ 16) (h58 : U ^ (5 / 8 : ℝ) = v ^ 10)
    (hvN8 : v ≤ log N / 8) (hz2 : 2 ≤ z) (hzle : (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ))
    (hl : 1 ≤ l) (hh : 1 ≤ h) (hhN : h ≤ N) (hwlh : l * h ≤ w) (hwz : w ≤ z) (hTQ1 : 1 ≤ T_Q)
    (hTQhi : (T_Q : ℝ) ≤ 2 * U ^ 2)
    (hMN8 : (l : ℝ) * ((l * h : ℕ) : ℝ) * (2 * U ^ 2) ^ (badPrimes l h).card ≤ (N : ℝ) ^ (1 / 8 : ℝ))
    (hε_le : log (3 * N) / (log z * R) ≤ 4 / v ^ 2) (hε1 : 4 / v ^ 2 ≤ 1)
    (hper : ∀ {R : ℝ}, 0 < R → ∀ (j : ℤ) (e : ℝ), |e / R| ≤ 1 →
      ‖smoothingKernel η R ((j : ℝ) + e) - smoothingKernel η R (j : ℝ)‖ ≤ Kper * |e / R| * latticeEnvelope R j)
    (htr : ∀ {N z M h : ℕ} {b : ℤ} {v : ℝ},
      1 < (N : ℝ) → 16 ≤ v → v ≤ log N / 8 → 2 ≤ z → (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) →
      1 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) → 1 ≤ h → h ≤ N →
      ∀ (F : (shiftedPrimes z M h → ℤ) → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖F x‖ ≤ B) →
        ‖(∑ n ∈ (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (M : ℤ)],
            F (shiftedSmoothState z M h (shiftedSmoothPair z M h n))) -
          ((N : ℂ) / (M : ℂ)) * (∫ x, F x ∂independentJumpLaw .total (fun p : shiftedPrimes z M h => (p : ℕ)))‖ ≤
          B * Ktr * N * exp (-ctr * v))
    (hbandCap : ∀ m : ℤ, (primeModelSum .total (fun p : ↥(z.primesLE \ w.primesLE) => (p : ℕ))).real {m} ≤ (Bmod + 1) / v ^ 8)
    (hac : ac ∈ badProfiles l h T_Q) :
    let band := z.primesLE \ w.primesLE
    let Mband := primeModelSum .total (fun p : band => (p : ℕ))
    let Bη := (SchwartzMap.seminorm ℝ 0 0) (𝓕 η)
    let S := piltzGoodRetained k l h w (exp R) U ac
    let Bac := (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n
    ‖(∑ n ∈ Bac, goodClassTest w l h S (fun j m => smoothingKernel η R ((m : ℝ) - piltzGoodShift k l h ac j)) n (tauRoughDiffShift w h n)) -
      ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) *
        ∑ j ∈ S, (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j)‖ ≤
      (badValidResidues l h b ac.1 ac.2).card * (Bη * Ktr + 4 * Kper * Ktr) * N * exp (-ctr * v) +
      (badProfileWeight l h b ac.1 ac.2) * (16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ)) := by
  intro band Mband Bη S Bac
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hv0 : 0 < v := by linarith only [hv16]
  have hR0 : 0 < R := by linarith only [hR4]
  have hR1 : 1 ≤ R := by linarith only [hR4]
  have hBη : 0 ≤ Bη := apply_nonneg _ _
  have hSadm : ∀ j ∈ S, goodAdmissible w l h j := fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2.1
  have hker_bdd (t : ℝ) : ‖smoothingKernel η R t‖ ≤ Bη := by
    dsimp only [smoothingKernel]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hR0).mpr hR1)).trans (SchwartzMap.norm_le_seminorm ℝ _ _)
  have hprobB (p : band) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE (mem_sdiff.mp p.2).1))
  have hMprob : IsProbabilityMeasure Mband := by
    dsimp only [Mband]; unfold primeModelSum independentJumpLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  let Mac := badProfileMod l h ac.1 ac.2
  have hMac1 : 1 ≤ Mac := badProfileMod_pos hl ac.1 ac.2
  have hMac_le : (Mac : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := badProfileMod_le hl hh hac; rw [max_eq_left hTQ1] at h1
    have h2 : (Mac : ℝ) ≤ (l : ℝ) * ((l * h : ℕ) : ℝ) * (T_Q : ℝ) ^ (badPrimes l h).card := by exact_mod_cast h1
    exact (h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hTQhi _) (by positivity))).trans hMN8
  have hPeq : shiftedPrimes z Mac h = shiftedPrimes z l h := shiftedPrimes_badProfileMod_eq z hl hh ac.1 ac.2
  have hBac_eq : Bac = (badValidResidues l h b ac.1 ac.2).biUnion fun r =>
      (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (Mac : ℤ)] :=
    filter_hasBadProfile_eq_biUnion (fun n hn => (show 0 < N by exact_mod_cast hN0).trans_le (mem_Ico.mp hn).1) hl ac.1 ac.2
  rw [hBac_eq, sum_biUnion (pairwiseDisjoint_badValidResidues ..)]
  have hmain_eq : ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) *
        (∑ j ∈ S, (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j)) =
      ∑ _r ∈ badValidResidues l h b ac.1 ac.2, ((N : ℂ) / (Mac : ℂ)) *
        ∑ j ∈ S, (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j) := by
    rw [sum_const, nsmul_eq_mul]; unfold badProfileWeight; push_cast; ring
  rw [hmain_eq, ← sum_sub_distrib]; refine (norm_sum_le ..).trans ?_
  let φ (j : ℕ × ℕ) (m : ℤ) : ℂ := smoothingKernel η R ((m : ℝ) - piltzGoodShift k l h ac j)
  let E (j : ℕ × ℕ) (m : ℤ) : ℝ := latticeEnvelope R (m - piltzGoodShift k l h ac j)
  have heM : (∑ j ∈ S, goodPairModelMass w l h j * ∫ m, E j m ∂Mband) ≤ 4 * ((Bmod + 1) / v ^ 8) := by
    calc _ ≤ ∑ j ∈ S, goodPairModelMass w l h j * (4 * ((Bmod + 1) / v ^ 8)) :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (integral_latticeEnvelope_le Mband hR1 (by positivity) hbandCap _) measureReal_nonneg
      _ = (∑ j ∈ S, goodPairModelMass w l h j) * _ := (sum_mul ..).symm
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (goodPairModelMass_sum_le_one w l h S hSadm)
  have hper_r (r : Fin Mac) (_hr : r ∈ badValidResidues l h b ac.1 ac.2) :
      let Ir := (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (Mac : ℤ)]
      ‖(∑ n ∈ Ir, goodClassTest w l h S φ n (tauRoughDiffShift w h n)) -
        ((N : ℂ) / (Mac : ℂ)) * ∑ j ∈ S, (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j)‖ ≤
        (Bη * Ktr + 4 * Kper * Ktr) * N * exp (-ctr * v) +
        (1 / (Mac : ℝ)) * (16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ)) := by
    intro Ir
    have htrK := shifted_piltz_joint_band_residue (r₀ := (r.1 : ℤ)) hN1 hv16 hvN8 hz2 hzle hl hh hhN hMac1 hMac_le hwlh hwz hPeq htr S hSadm φ hBη (fun _ _ _ => hker_bdd _)
    have htrK' : ‖(∑ n ∈ Ir, goodClassTest w l h S φ n ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n)) -
        ((N : ℂ) / (Mac : ℂ)) * ∑ j ∈ S, (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j)‖ ≤
        Bη * Ktr * N * exp (-ctr * v) := by
      have hsm (j : ℕ × ℕ) : (∫ k, φ j k ∂Mband) = smoothedPointMass Mband η R (piltzGoodShift k l h ac j) :=
        integral_smoothingKernel_eq Mband η hR1 (piltzGoodShift k l h ac j)
      simpa only [Mband, band, Ir, hsm] using htrK
    have htrE := shifted_piltz_joint_band_residue (r₀ := (r.1 : ℤ)) hN1 hv16 hvN8 hz2 hzle hl hh hhN hMac1 hMac_le hwlh hwz hPeq htr S hSadm
      (fun j m => (E j m : ℂ)) zero_le_one (fun _ _ _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (latticeEnvelope_range hR1 _).1]
        exact (latticeEnvelope_range hR1 _).2)
    let ER (n : ℕ) : ℝ := if shiftedSmoothPair w l h n ∈ S then
      E (shiftedSmoothPair w l h n) ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n) else 0
    have hEcast (n : ℕ) : goodClassTest w l h S (fun j m => (E j m : ℂ)) n ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n) =
        (ER n : ℂ) := by
      unfold goodClassTest; dsimp only [ER]; split_ifs <;> simp
    have htrE' : |(∑ n ∈ Ir, ER n) - ((N : ℝ) / Mac) * ∑ j ∈ S, goodPairModelMass w l h j * ∫ k, E j k ∂Mband| ≤
        Ktr * N * exp (-ctr * v) := by
      have h1 : (∑ n ∈ Ir, goodClassTest w l h S (fun j m => (E j m : ℂ)) n ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n)) -
          ((N : ℂ) / (Mac : ℂ)) * ∑ j ∈ S, (goodPairModelMass w l h j : ℂ) * ∫ k, (E j k : ℂ) ∂Mband =
          (((∑ n ∈ Ir, ER n) - ((N : ℝ) / Mac) * ∑ j ∈ S, goodPairModelMass w l h j * ∫ k, E j k ∂Mband : ℝ) : ℂ) := by
        simp_rw [hEcast, integral_complex_ofReal]; push_cast; rfl
      have htrE0 : ‖(∑ n ∈ Ir, goodClassTest w l h S (fun j m => (E j m : ℂ)) n ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n)) -
          ((N : ℂ) / (Mac : ℂ)) * ∑ j ∈ S, (goodPairModelMass w l h j : ℂ) * ∫ k, (E j k : ℂ) ∂Mband‖ ≤
          Ktr * N * exp (-ctr * v) := by simpa only [one_mul, Mband, band, Ir] using htrE
      rwa [h1, Complex.norm_real, Real.norm_eq_abs] at htrE0
    have henv : (∑ n ∈ Ir, ER n) ≤
        ((N : ℝ) / Mac) * (4 * ((Bmod + 1) / v ^ 8)) + Ktr * N * exp (-ctr * v) := by
      have h1 := (abs_le.mp htrE').2
      have h2 := mul_le_mul_of_nonneg_left heM (by positivity : (0 : ℝ) ≤ (N : ℝ) / Mac)
      linarith only [h1, h2]
    have hpert : ‖(∑ n ∈ Ir, goodClassTest w l h S φ n (tauRoughDiffShift w h n)) -
        ∑ n ∈ Ir, goodClassTest w l h S φ n ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n)‖ ≤
        Kper * (4 / v ^ 2) * (((N : ℝ) / Mac) * (4 * ((Bmod + 1) / v ^ 8)) + Ktr * N * exp (-ctr * v)) := by
      rw [← sum_sub_distrib]; refine (norm_sum_le ..).trans ?_
      have hpt (n : ℕ) (hn : n ∈ Ir) :
          ‖goodClassTest w l h S φ n (tauRoughDiffShift w h n) -
            goodClassTest w l h S φ n ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n)‖ ≤
          Kper * (4 / v ^ 2) * ER n := by
        unfold goodClassTest; dsimp only [ER]
        split_ifs with hkeep
        · obtain ⟨hIco, _⟩ := mem_filter.mp hn; obtain ⟨hnlo, hnhi⟩ := mem_Ico.mp hIco
          have hn0 : 0 < n := (show 0 < N by exact_mod_cast hN0).trans_le hnlo
          have hzlog : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
          let bval : ℤ := (bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n
          let t : ℝ := (tauRoughDiffShift w h n : ℝ) - (bval : ℝ)
          have ht_le : |t| ≤ log (3 * N) / log z := by
            have h0 := bigOmegaAbove_log_bound (by omega : 1 < z) hn0.ne'
            have h1 := bigOmegaAbove_log_bound (by omega : 1 < z) (by omega : n + h ≠ 0)
            have hle1 : (n : ℝ) ≤ 3 * N := by exact_mod_cast (show n ≤ 3 * N by omega)
            have hle2 : ((n + h : ℕ) : ℝ) ≤ 3 * N := by exact_mod_cast (show n + h ≤ 3 * N by omega)
            have hl1 := div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hn0) hle1) hzlog.le
            have hl2 := div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast (show 0 < n + h by omega)) hle2) hzlog.le
            dsimp only [t, tauRoughDiffShift, bval]
            rw [bigOmegaAbove_band_add hwz (by omega : n + h ≠ 0), bigOmegaAbove_band_add hwz hn0.ne']
            push_cast at h0 h1 hl2 ⊢; rw [abs_le]
            constructor <;> linarith only [h0, h1, hl1, hl2, Nat.cast_nonneg (α := ℝ) (bigOmegaAbove z n),
              Nat.cast_nonneg (α := ℝ) (bigOmegaAbove z (n + h))]
          have htR : |t / R| ≤ 4 / v ^ 2 := by
            rw [abs_div, abs_of_pos hR0]
            calc |t| / R ≤ (log (3 * N) / log z) / R := div_le_div_of_nonneg_right ht_le hR0.le
              _ = log (3 * N) / (log z * R) := by rw [div_div]
              _ ≤ 4 / v ^ 2 := hε_le
          have hs := hper hR0 (bval - piltzGoodShift k l h ac (shiftedSmoothPair w l h n)) t (htR.trans hε1)
          have harg : ((bval - piltzGoodShift k l h ac (shiftedSmoothPair w l h n) : ℤ) : ℝ) + t =
              (tauRoughDiffShift w h n : ℝ) - piltzGoodShift k l h ac (shiftedSmoothPair w l h n) := by dsimp [t]; push_cast; ring
          rw [harg, Int.cast_sub] at hs
          exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htR hKper) (latticeEnvelope_range hR1 _).1)
        · simp
      refine (sum_le_sum hpt).trans ?_
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left henv (by positivity)
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (∑ n ∈ Ir, goodClassTest w l h S φ n (tauRoughDiffShift w h n))
      (∑ n ∈ Ir, goodClassTest w l h S φ n ((bigOmegaBand w z (n + h) : ℤ) - bigOmegaBand w z n))
      (((N : ℂ) / (Mac : ℂ)) * ∑ j ∈ S, (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j))
    have hv2le : 1 / v ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hv0)).mpr (one_le_pow₀ (by linarith only [hv16]))
    have hmul1 : Kper * (4 / v ^ 2) * (((N : ℝ) / Mac) * (4 * ((Bmod + 1) / v ^ 8))) =
        (1 / (Mac : ℝ)) * (16 * Kper * (Bmod + 1) * N / U ^ (5 / 8 : ℝ)) := by
      rw [h58]; field_simp [hv0.ne', (show (Mac : ℝ) ≠ 0 by positivity)]; ring
    have hmul2 : Kper * (4 / v ^ 2) * (Ktr * N * exp (-ctr * v)) ≤ 4 * Kper * Ktr * N * exp (-ctr * v) := by
      have h4 : Kper * (4 / v ^ 2) ≤ 4 * Kper := by
        have := mul_le_mul_of_nonneg_left hv2le hKper
        linarith only [this, show Kper * (4 / v ^ 2) = 4 * (Kper * (1 / v ^ 2)) by ring]
      exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by ring)
    rw [mul_add, hmul1] at hpert
    linarith only [htri, hpert, htrK', hmul2,
      show (Bη * Ktr + 4 * Kper * Ktr) * N * exp (-ctr * v) =
        Bη * Ktr * N * exp (-ctr * v) + 4 * Kper * Ktr * N * exp (-ctr * v) by ring]
  refine (sum_le_sum hper_r).trans ?_
  rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  dsimp only [Mac]; unfold badProfileWeight; ring_nf; exact le_rfl

/-- Per-profile high-frequency unsmoothing bound for `d_k(n) = d_k(n + h)` on `n ∈ Bac`. -/
theorem shifted_piltz_profile_unsmoothing
    {η : 𝓢(ℝ, ℂ)} (heven : Function.Even (η : ℝ → ℂ))
    (hone : ∀ y : ℝ, |y| ≤ 1 → η y = 1) (hoff : ∀ y : ℝ, 2 < |y| → η y = 0)
    {k N w l h : ℕ} {b : ℤ} {R H E : ℝ} (hN : 0 < N) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hR : 4 < R) (hE : 0 ≤ E)
    (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ))
    (hHF : ∀ (a : ℝ), 1 / R ≤ |a| → |a| ≤ 1 / 2 → ∀ (M : ℕ) (t : ℤ), 1 ≤ M →
      ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
        (∀ p : ℕ, p.Prime → w < p → f p = additiveChar a 1) →
        ‖∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ t [ZMOD (M : ℤ)] then f n * g (n + h) else 0‖ ≤ E) :
    let S := piltzGoodRetained k l h w (exp R) H ac
    let Bac := (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n
    let P_ac := Bac.filter fun n => shiftedSmoothPair w l h n ∈ S ∧
      tauRoughDiffShift w h n = piltzGoodShift k l h ac (shiftedSmoothPair w l h n)
    ‖(P_ac.card : ℂ) - ∑ n ∈ Bac, goodClassTest w l h S
        (fun j m => smoothingKernel η R ((m : ℝ) - piltzGoodShift k l h ac j)) n (tauRoughDiffShift w h n)‖ ≤
      (1 + SchwartzMap.seminorm ℝ 0 0 η) * ((badValidResidues l h b ac.1 ac.2).card * ((exp R) ^ 2 * H ^ 2 * E)) := by
  intro S Bac P_ac
  let Mac := badProfileMod l h ac.1 ac.2
  have hBac_eq : Bac = (badValidResidues l h b ac.1 ac.2).biUnion fun r =>
      (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (Mac : ℤ)] :=
    filter_hasBadProfile_eq_biUnion (fun n hn => hN.trans_le (mem_Ico.mp hn).1) hl ac.1 ac.2
  have hPac_eq : P_ac = (badValidResidues l h b ac.1 ac.2).biUnion fun r =>
      ((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (Mac : ℤ)]).filter fun n =>
        shiftedSmoothPair w l h n ∈ S ∧ tauRoughDiffShift w h n = piltzGoodShift k l h ac (shiftedSmoothPair w l h n) := by
    dsimp only [P_ac]; rw [hBac_eq, filter_biUnion]
  have hdisjP : (badValidResidues l h b ac.1 ac.2 : Set (Fin Mac)).PairwiseDisjoint fun r =>
      ((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (Mac : ℤ)]).filter fun n =>
        shiftedSmoothPair w l h n ∈ S ∧ tauRoughDiffShift w h n = piltzGoodShift k l h ac (shiftedSmoothPair w l h n) := by
    intro r₁ hr₁ r₂ hr₂ hne
    exact (pairwiseDisjoint_badValidResidues (Ico N (2 * N)) l h b ac.1 ac.2 hr₁ hr₂ hne).mono (filter_subset _ _) (filter_subset _ _)
  rw [hPac_eq, card_biUnion hdisjP, Nat.cast_sum, hBac_eq, sum_biUnion (pairwiseDisjoint_badValidResidues ..),
    ← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have hper_r (r₀ : Fin Mac) (_hr₀ : r₀ ∈ badValidResidues l h b ac.1 ac.2) :
      let Ir := (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (Mac : ℤ)]
      ‖((Ir.filter fun n => shiftedSmoothPair w l h n ∈ S ∧
            tauRoughDiffShift w h n = piltzGoodShift k l h ac (shiftedSmoothPair w l h n)).card : ℂ) -
          ∑ n ∈ Ir, goodClassTest w l h S (fun j m => smoothingKernel η R ((m : ℝ) - piltzGoodShift k l h ac j)) n (tauRoughDiffShift w h n)‖ ≤
        (1 + SchwartzMap.seminorm ℝ 0 0 η) * ((exp R) ^ 2 * H ^ 2 * E) := by
    intro Ir
    let A := Ir.filter fun n => shiftedSmoothPair w l h n ∈ S
    let v (n : ℕ) := tauRoughDiffShift w h n - piltzGoodShift k l h ac (shiftedSmoothPair w l h n)
    let M : Measure ℤ := ∑ n ∈ A, Measure.dirac (v n)
    have : IsFiniteMeasure M := by unfold M; infer_instance
    have hint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : ℤ → F) :
        (∫ x, G x ∂M) = ∑ n ∈ A, G (v n) := by
      rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]; simp only [integral_dirac]
    have hmass : M.real {0} = ((Ir.filter fun n => shiftedSmoothPair w l h n ∈ S ∧
        tauRoughDiffShift w h n = piltzGoodShift k l h ac (shiftedSmoothPair w l h n)).card : ℝ) := by
      rw [← integral_indicator_one (measurableSet_singleton 0), hint]
      simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply, sum_boole]
      exact congrArg ((↑) : ℕ → ℝ) (congrArg Finset.card (by ext n; simp [A, v, sub_eq_zero, and_assoc]))
    have hsm : smoothedPointMass M η R 0 =
        ∑ n ∈ Ir, goodClassTest w l h S (fun j m => smoothingKernel η R ((m : ℝ) - piltzGoodShift k l h ac j)) n (tauRoughDiffShift w h n) := by
      rw [← integral_smoothingKernel_eq M η (by linarith only [hR]) 0, hint]; simp [A, v, goodClassTest, sum_filter]
    have hchar (a : ℝ) (ha : 1 / R ≤ |a|) (ha' : |a| ≤ 1 / 2) :
        ‖charFun (M.map ((↑) : ℤ → ℝ)) (2 * π * a)‖ ≤ (exp R) ^ 2 * H ^ 2 * E := by
      rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop), hint]
      have hsum_eq : (∑ n ∈ A, Complex.exp (((2 * π * a : ℝ) : ℂ) * ((v n : ℝ) : ℂ) * Complex.I)) =
          ∑ j ∈ S, additiveChar a (-piltzGoodShift k l h ac j) *
            ∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (Mac : ℤ)] ∧
              smoothPartOn (shiftedPrimes w l h) n = j.1 ∧ smoothPartOn (shiftedPrimes w l h) (n + h) = j.2 then
              tauRoughPhase w (-a) n * tauRoughPhase w a (n + h) else 0 := by
        simp only [mul_sum, sum_filter, A, Ir]; rw [sum_comm]; apply sum_congr rfl; intro n _
        by_cases hmod : (n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (Mac : ℤ)]
        · simp only [hmod, true_and, ↓reduceIte, mul_ite, mul_zero]
          have hpair (j : ℕ × ℕ) : (smoothPartOn (shiftedPrimes w l h) n = j.1 ∧ smoothPartOn (shiftedPrimes w l h) (n + h) = j.2) ↔
              shiftedSmoothPair w l h n = j := by
            simp only [shiftedSmoothPair, Prod.ext_iff]
          simp_rw [hpair]; rw [sum_ite_eq]; split_ifs
          · simp only [v, tauRoughDiffShift, tauRoughPhase, additiveChar]
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          · rfl
        · simp [hmod]
      rw [hsum_eq]
      have hScard : (S.card : ℝ) ≤ (exp R) ^ 2 := by
        have hc : S.card ≤ ⌊exp R⌋₊ ^ 2 :=
          (card_le_card (filter_subset _ _)).trans ((card_le_card (filter_subset _ _)).trans (by simp [pow_two]))
        exact (by exact_mod_cast hc : (S.card : ℝ) ≤ (⌊exp R⌋₊ : ℝ) ^ 2).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos _).le) _)
      refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => H ^ 2 * E) fun j hj => ?_).trans ?_)
      · rw [norm_mul, show ‖additiveChar a (-piltzGoodShift k l h ac j)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
        obtain ⟨d, e⟩ := j; obtain ⟨_, hadm, hdH, heH⟩ := mem_filter.mp (mem_filter.mp hj).1
        have hgs := good_smooth_class_from_progressions hN hl hh ac r₀ hadm (tauRoughPhase w (-a)) (tauRoughPhase w a) hE
          (fun M t hM => hHF (-a) (by simpa only [abs_neg] using ha) (by simpa only [abs_neg] using ha') M t hM _ _
            (coprimeGate_multiplicative (tauRoughPhase_multiplicative w (-a)) _)
            (coprimeGate_multiplicative (tauRoughPhase_multiplicative w a) _)
            (fun q hq hwq => (coprimeGate_unusedGood_large_prime hq hwq _).trans (tauRoughPhase_prime (-a) hq hwq)))
        have hH : 0 ≤ H := (Nat.cast_nonneg _).trans hdH
        have hde : (tau d : ℝ) * (tau e : ℝ) ≤ H ^ 2 := by
          rw [pow_two]; exact mul_le_mul hdH heH (Nat.cast_nonneg _) hH
        exact hgs.trans (mul_le_mul_of_nonneg_right hde hE)
      · simpa [mul_assoc] using mul_le_mul_of_nonneg_right hScard (mul_nonneg (sq_nonneg H) hE)
    have hk := point_mass_unsmoothing M η heven hone hoff hR (by positivity) hchar 0
    rwa [hmass, hsm, Complex.ofReal_natCast] at hk
  refine (sum_le_sum hper_r).trans ?_
  rw [sum_const, nsmul_eq_mul]; ring_nf; exact le_rfl

end
end AllScalesEPSElliott
