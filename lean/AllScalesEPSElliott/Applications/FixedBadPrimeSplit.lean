import AllScalesEPSElliott.Applications.ShiftedSmoothPairTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Polynomial-in-`T` truncation and exact residue decomposition for the fixed bad primes
`Q = (l * h).primeFactors` associated to a fixed shift `h ≥ 1` and fixed arithmetic
progression `n ≡ b [ZMOD l]` (`l ≥ 1`).

For any truncation threshold `T ≥ 1`, truncating `p^{v_p(n)} ≤ T` and `p^{v_p(n + h)} ≤ T`
for every `p ∈ Q` gives:
1. Elementary union-bound deletion `≤ 2 * |Q| * (N / T + 1)` on `[N, 2N)`.
2. Polynomial profile count `|(badProfiles l h T)| ≤ (T + 1)^{2 |Q|}` and polynomial modulus
   `badProfileMod l h a c ≤ l * (l * h) * (max T 1)^{|Q|}`.
3. Exact disjoint residue partition for each fixed `Q`-valuation profile `(a, c)` modulo
   `badProfileMod l h a c`, with `shiftedPrimes z (badProfileMod l h a c) h = shiftedPrimes z l h`.
4. Exact weight mass identity `0 ≤ 1 / l - ∑_{ac ∈ badProfiles l h T} badProfileWeight ≤ 4 |Q| / T`.
-/

namespace AllScalesEPSElliott

open Finset Real
open scoped Classical

noncomputable section

/-- The fixed finite set of bad primes dividing `l * h`. -/
def badPrimes (l h : ℕ) : Finset ℕ := (l * h).primeFactors

/-- Truncated exponent tuples on `badPrimes l h` satisfying `p ^ (a p) ≤ T`. -/
def badExps (l h T : ℕ) : Finset (badPrimes l h → ℕ) :=
  Fintype.piFinset fun p : badPrimes l h => Iic (Nat.log (p : ℕ) T)

/-- Truncated pairs of exponent tuples `(a, c)` on `badPrimes l h` at threshold `T`. -/
def badProfiles (l h T : ℕ) : Finset ((badPrimes l h → ℕ) × (badPrimes l h → ℕ)) :=
  badExps l h T ×ˢ badExps l h T

/-- Exact modulus determining `n ≡ b [ZMOD l]` and all `Q`-valuations `(a, c)` of `(n, n + h)`. -/
def badProfileMod (l h : ℕ) (a c : badPrimes l h → ℕ) : ℕ :=
  l * ∏ p : badPrimes l h, (p : ℕ) ^ (max (a p) (c p) + 1)

/-- Residue classes modulo `badProfileMod l h a c` realizing `n ≡ b [ZMOD l]` and `Q`-profile `(a, c)`. -/
def badValidResidues (l h : ℕ) (b : ℤ) (a c : badPrimes l h → ℕ) :
    Finset (Fin (badProfileMod l h a c)) :=
  Finset.univ.filter fun r =>
    (r.1 : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
    ∀ p : badPrimes l h,
      (p : ℕ) ^ (a p) ∣ r.1 ∧ ¬ (p : ℕ) ^ (a p + 1) ∣ r.1 ∧
      (p : ℕ) ^ (c p) ∣ (r.1 + h) ∧ ¬ (p : ℕ) ^ (c p + 1) ∣ (r.1 + h)

/-- Local density weight of the `Q`-valuation profile `(a, c)` in the progression `n ≡ b [ZMOD l]`. -/
def badProfileWeight (l h : ℕ) (b : ℤ) (a c : badPrimes l h → ℕ) : ℝ :=
  ((badValidResidues l h b a c).card : ℝ) / (badProfileMod l h a c : ℝ)

/-- Predicate stating that `(n, n + h)` has `Q`-valuation profile `(a, c)`. -/
def hasBadProfile (l h : ℕ) (a c : badPrimes l h → ℕ) (n : ℕ) : Prop :=
  ∀ p : badPrimes l h, n.factorization (p : ℕ) = a p ∧ (n + h).factorization (p : ℕ) = c p

theorem badProfileMod_pos {l h : ℕ} (hl : 1 ≤ l) (a c : badPrimes l h → ℕ) :
    1 ≤ badProfileMod l h a c := by
  unfold badProfileMod
  have hprod : 0 < ∏ p : badPrimes l h, (p : ℕ) ^ (max (a p) (c p) + 1) :=
    Finset.prod_pos fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
  exact Nat.mul_pos hl hprod

theorem badProfileWeight_nonneg (l h : ℕ) (b : ℤ) (a c : badPrimes l h → ℕ) :
    0 ≤ badProfileWeight l h b a c := by
  unfold badProfileWeight; positivity

theorem shiftedPrimes_badProfileMod_eq (z : ℕ) {l h : ℕ} (_hl : 1 ≤ l) (_hh : 1 ≤ h)
    (a c : badPrimes l h → ℕ) :
    shiftedPrimes z (badProfileMod l h a c) h = shiftedPrimes z l h := by
  ext p
  simp only [shiftedPrimes, mem_filter]
  refine and_congr_right fun hpz => not_congr ?_
  have hpr := Nat.prime_of_mem_primesLE hpz
  constructor
  · intro hd
    rcases hpr.dvd_mul.mp hd with h1 | h2
    · unfold badProfileMod at h1
      rcases hpr.dvd_mul.mp h1 with hl' | hprod
      · exact dvd_mul_of_dvd_left hl' h
      · have hfind : ∀ s : Finset (badPrimes l h),
            p ∣ ∏ q ∈ s, (q : ℕ) ^ (max (a q) (c q) + 1) →
            ∃ q ∈ s, p ∣ (q : ℕ) ^ (max (a q) (c q) + 1) := fun s =>
          Finset.induction_on s (fun h1 => (hpr.not_dvd_one h1).elim) fun x s hx ih hd => by
            rw [Finset.prod_insert hx] at hd
            rcases hpr.dvd_mul.mp hd with h1 | h2
            · exact ⟨x, mem_insert_self .., h1⟩
            · obtain ⟨q, hq, hqd⟩ := ih h2; exact ⟨q, mem_insert_of_mem hq, hqd⟩
        obtain ⟨q, _, hq⟩ := hfind Finset.univ hprod
        have hqp : p ∣ (q : ℕ) := hpr.dvd_of_dvd_pow hq
        have heq : p = (q : ℕ) := (Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors q.2)).mp hqp
        rw [heq]; exact Nat.dvd_of_mem_primeFactors q.2
    · exact dvd_mul_of_dvd_right h2 l
  · intro hd
    have hdiv : l * h ∣ badProfileMod l h a c * h :=
      mul_dvd_mul_right (dvd_mul_right l _) h
    exact hd.trans hdiv

theorem badProfiles_mono {l h T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    badProfiles l h T₁ ⊆ badProfiles l h T₂ := by
  intro ac hac
  simp only [badProfiles, mem_product, badExps, Fintype.mem_piFinset, mem_Iic] at hac ⊢
  exact ⟨fun p => (hac.1 p).trans (Nat.log_mono_right hT),
    fun p => (hac.2 p).trans (Nat.log_mono_right hT)⟩

theorem card_badProfiles_le (l h T : ℕ) :
    (badProfiles l h T).card ≤ (T + 1) ^ (2 * (badPrimes l h).card) := by
  have hexp : (badExps l h T).card ≤ (T + 1) ^ (badPrimes l h).card := by
    rw [badExps, Fintype.card_piFinset]
    calc ∏ p : badPrimes l h, (Iic (Nat.log (p : ℕ) T)).card
        = ∏ p : badPrimes l h, (Nat.log (p : ℕ) T + 1) := by
            apply Finset.prod_congr rfl; intro p _; rw [Nat.card_Iic]
      _ ≤ ∏ _p : badPrimes l h, (T + 1) :=
            Finset.prod_le_prod fun p _ => Nat.succ_le_succ (Nat.log_le_self _ _)
      _ = (T + 1) ^ (badPrimes l h).card := by simp
  rw [badProfiles, card_product, two_mul, pow_add]
  exact Nat.mul_le_mul hexp hexp

theorem badProfileMod_le {l h T : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h)
    {a c : badPrimes l h → ℕ} (hac : (a, c) ∈ badProfiles l h T) :
    badProfileMod l h a c ≤ l * (l * h) * (max T 1) ^ (badPrimes l h).card := by
  simp only [badProfiles, mem_product, badExps, Fintype.mem_piFinset, mem_Iic] at hac
  have hprod : (∏ p : badPrimes l h, (p : ℕ) ^ (max (a p) (c p) + 1)) ≤
      (l * h) * (max T 1) ^ (badPrimes l h).card := by
    have hpt (p : badPrimes l h) : (p : ℕ) ^ (max (a p) (c p) + 1) ≤ (p : ℕ) * max T 1 := by
      rw [pow_succ, mul_comm]
      apply Nat.mul_le_mul_left
      have hpr := Nat.prime_of_mem_primeFactors p.2
      have hle : max (a p) (c p) ≤ Nat.log (p : ℕ) T := max_le (hac.1 p) (hac.2 p)
      calc (p : ℕ) ^ max (a p) (c p) ≤ (p : ℕ) ^ Nat.log (p : ℕ) T := Nat.pow_le_pow_right hpr.pos hle
        _ ≤ max T 1 := by
            by_cases hT0 : T = 0
            · subst hT0; simp
            · exact (Nat.pow_log_le_self (p : ℕ) hT0).trans (le_max_left T 1)
    calc ∏ p : badPrimes l h, (p : ℕ) ^ (max (a p) (c p) + 1)
        ≤ ∏ p : badPrimes l h, ((p : ℕ) * max T 1) := Finset.prod_le_prod fun p _ => hpt p
      _ = (∏ p : badPrimes l h, (p : ℕ)) * (max T 1) ^ (badPrimes l h).card := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ ≤ (l * h) * (max T 1) ^ (badPrimes l h).card := by
            apply Nat.mul_le_mul_right
            rw [Finset.prod_coe_sort (badPrimes l h) (fun p => p)]
            exact Nat.le_of_dvd (Nat.mul_pos hl hh) (Nat.prod_primeFactors_dvd (l * h))
  unfold badProfileMod
  calc l * ∏ p : badPrimes l h, (p : ℕ) ^ (max (a p) (c p) + 1)
      ≤ l * ((l * h) * (max T 1) ^ (badPrimes l h).card) := Nat.mul_le_mul_left l hprod
    _ = l * (l * h) * (max T 1) ^ (badPrimes l h).card := by ring

/-- Exact equivalence between having `Q`-profile `(a, c)` in `n ≡ b [ZMOD l]` and falling
in one of the residues `badValidResidues l h b a c` modulo `badProfileMod l h a c`. -/
theorem hasBadProfile_iff_exists_residue {l h n : ℕ} {b : ℤ} (hl : 1 ≤ l) (hn : 1 ≤ n)
    (a c : badPrimes l h → ℕ) :
    ((n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h a c n) ↔
      ∃ r ∈ badValidResidues l h b a c, (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (badProfileMod l h a c : ℤ)] := by
  let M := badProfileMod l h a c
  have hM : 0 < M := badProfileMod_pos hl a c
  have hlM : l ∣ M := dvd_mul_right l _
  have hpM (p : badPrimes l h) : (p : ℕ) ^ (max (a p) (c p) + 1) ∣ M :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ p)) l
  have hpa (p : badPrimes l h) : (p : ℕ) ^ (a p) ∣ M :=
    (Nat.pow_dvd_pow _ (by omega : a p ≤ max (a p) (c p) + 1)).trans (hpM p)
  have hpa1 (p : badPrimes l h) : (p : ℕ) ^ (a p + 1) ∣ M :=
    (Nat.pow_dvd_pow _ (by omega : a p + 1 ≤ max (a p) (c p) + 1)).trans (hpM p)
  have hpc (p : badPrimes l h) : (p : ℕ) ^ (c p) ∣ M :=
    (Nat.pow_dvd_pow _ (by omega : c p ≤ max (a p) (c p) + 1)).trans (hpM p)
  have hpc1 (p : badPrimes l h) : (p : ℕ) ^ (c p + 1) ∣ M :=
    (Nat.pow_dvd_pow _ (by omega : c p + 1 ≤ max (a p) (c p) + 1)).trans (hpM p)
  have hfac (m : ℕ) (hm : m ≠ 0) (p : badPrimes l h) (k : ℕ) :
      m.factorization (p : ℕ) = k ↔ (p : ℕ) ^ k ∣ m ∧ ¬ (p : ℕ) ^ (k + 1) ∣ m := by
    have hpr := Nat.prime_of_mem_primeFactors p.2
    rw [hpr.pow_dvd_iff_le_factorization hm, hpr.pow_dvd_iff_le_factorization hm]; omega
  have hdvd_iff {m₁ m₂ d : ℕ} (hd : d ∣ M) (hmod : (m₁ : ℤ) ≡ (m₂ : ℤ) [ZMOD (M : ℤ)]) :
      d ∣ m₁ ↔ d ∣ m₂ := by
    have hnat : m₁ ≡ m₂ [MOD d] := (Int.natCast_modEq_iff.mp (hmod.of_dvd (Int.natCast_dvd_natCast.mpr hd)))
    exact Nat.ModEq.dvd_iff hnat dvd_rfl
  constructor
  · rintro ⟨hnb, hprof⟩
    let r : Fin M := ⟨n % M, Nat.mod_lt n hM⟩
    have hnr : (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (M : ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq n M).symm
    have hnhr : ((n + h : ℕ) : ℤ) ≡ ((r.1 + h : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
      push_cast; exact hnr.add_right (h : ℤ)
    refine ⟨r, mem_filter.mpr ⟨mem_univ r, ?_, fun p => ?_⟩, hnr⟩
    · exact (hnr.of_dvd (Int.natCast_dvd_natCast.mpr hlM)).symm.trans hnb
    · obtain ⟨h1, h2⟩ := hprof p
      obtain ⟨h1a, h1b⟩ := (hfac n (by omega) p (a p)).mp h1
      obtain ⟨h2a, h2b⟩ := (hfac (n + h) (by omega) p (c p)).mp h2
      exact ⟨(hdvd_iff (hpa p) hnr).mp h1a, mt (hdvd_iff (hpa1 p) hnr).mpr h1b,
        (hdvd_iff (hpc p) hnhr).mp h2a, mt (hdvd_iff (hpc1 p) hnhr).mpr h2b⟩
  · rintro ⟨r, hr, hnr⟩
    obtain ⟨_, hrb, hcond⟩ := mem_filter.mp hr
    have hnhr : ((n + h : ℕ) : ℤ) ≡ ((r.1 + h : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
      push_cast; exact hnr.add_right (h : ℤ)
    refine ⟨(hnr.of_dvd (Int.natCast_dvd_natCast.mpr hlM)).trans hrb, fun p => ?_⟩
    obtain ⟨h1a, h1b, h2a, h2b⟩ := hcond p
    exact ⟨(hfac n (by omega) p (a p)).mpr ⟨(hdvd_iff (hpa p) hnr).mpr h1a, mt (hdvd_iff (hpa1 p) hnr).mp h1b⟩,
      (hfac (n + h) (by omega) p (c p)).mpr ⟨(hdvd_iff (hpc p) hnhr).mpr h2a, mt (hdvd_iff (hpc1 p) hnhr).mp h2b⟩⟩

/-- Disjoint `biUnion` decomposition of any positive finite set restricted to `(n ≡ b mod l)` and profile `(a, c)`. -/
theorem filter_hasBadProfile_eq_biUnion {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    {l h : ℕ} {b : ℤ} (hl : 1 ≤ l) (a c : badPrimes l h → ℕ) :
    S.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h a c n) =
      (badValidResidues l h b a c).biUnion fun r =>
        S.filter fun n : ℕ => (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (badProfileMod l h a c : ℤ)] := by
  ext n; simp only [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨hnS, hcond⟩
    obtain ⟨r, hr, hnr⟩ := (hasBadProfile_iff_exists_residue hl (hS n hnS) a c).mp hcond
    exact ⟨r, hr, hnS, hnr⟩
  · rintro ⟨r, hr, hnS, hnr⟩
    exact ⟨hnS, (hasBadProfile_iff_exists_residue hl (hS n hnS) a c).mpr ⟨r, hr, hnr⟩⟩

theorem pairwiseDisjoint_badValidResidues (S : Finset ℕ) (l h : ℕ) (b : ℤ) (a c : badPrimes l h → ℕ) :
    (badValidResidues l h b a c : Set (Fin (badProfileMod l h a c))).PairwiseDisjoint
      fun r => S.filter fun n : ℕ => (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (badProfileMod l h a c : ℤ)] := by
  intro r₁ _ r₂ _ hne
  refine Finset.disjoint_left.mpr fun n hn1 hn2 => hne ?_
  have h1 := (mem_filter.mp hn1).2
  have h2 := (mem_filter.mp hn2).2
  have hmod : r₁.1 ≡ r₂.1 [MOD badProfileMod l h a c] := Int.natCast_modEq_iff.mp (h1.symm.trans h2)
  exact Fin.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hmod; exact hmod)

/-- Elementary count of multiples of `q ≥ 1` among `n + s` for `n ∈ [N, 2N)`. -/
private theorem card_multiples_shift_Ico {N s q : ℕ} (hq : 1 ≤ q) :
    ((Ico N (2 * N)).filter fun n : ℕ => q ∣ n + s).card ≤ N / q + 1 := by
  let k₀ := (N + s + q - 1) / q
  have hinj : Set.InjOn (fun n : ℕ => (n + s) / q)
      (((Ico N (2 * N)).filter fun n : ℕ => q ∣ n + s) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have hd1 := (mem_filter.mp (Finset.mem_coe.mp hn₁)).2
    have hd2 := (mem_filter.mp (Finset.mem_coe.mp hn₂)).2
    have h1 := Nat.mul_div_cancel' hd1
    have h2 := Nat.mul_div_cancel' hd2
    dsimp only at heq; rw [heq] at h1; omega
  have hmaps : Set.MapsTo (fun n : ℕ => (n + s) / q)
      (((Ico N (2 * N)).filter fun n : ℕ => q ∣ n + s) : Set ℕ)
      (Ico k₀ (k₀ + (N / q + 1)) : Set ℕ) := by
    intro n hn
    obtain ⟨hIco, hd⟩ := mem_filter.mp (Finset.mem_coe.mp hn)
    obtain ⟨hnlo, hnhi⟩ := mem_Ico.mp hIco
    rw [Finset.mem_coe, mem_Ico]
    have hmul : q * ((n + s) / q) = n + s := Nat.mul_div_cancel' hd
    have hlo : k₀ ≤ (n + s) / q := by
      dsimp [k₀]; rw [Nat.div_le_iff_le_mul_add_pred hq]
      have : N + s ≤ q * ((n + s) / q) := by omega
      omega
    have hk0_ge : N + s ≤ q * k₀ := by
      dsimp [k₀]
      have hrem := Nat.div_add_mod (N + s + q - 1) q
      have hlt := Nat.mod_lt (N + s + q - 1) hq
      omega
    have hdiff : q * ((n + s) / q - k₀) < N := by
      rw [Nat.mul_sub]; omega
    have hlt_div : (n + s) / q - k₀ < N / q + 1 := by
      have hle : (n + s) / q - k₀ ≤ N / q := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega)
      omega
    dsimp only; omega
  calc ((Ico N (2 * N)).filter fun n : ℕ => q ∣ n + s).card
      ≤ (Ico k₀ (k₀ + (N / q + 1))).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = N / q + 1 := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Elementary union-bound deletion of elements in `[N, 2N)` failing `Q`-boundedness at `T`. -/
theorem card_unbounded_badProfile_Ico_le {N l h T : ℕ} (_hN : 1 ≤ N) (hT : 1 ≤ T) :
    ((Ico N (2 * N)).filter fun n : ℕ => ¬ ∃ ac ∈ badProfiles l h T, hasBadProfile l h ac.1 ac.2 n).card ≤
      2 * (badPrimes l h).card * (N / T + 1) := by
  let S := (Ico N (2 * N)).filter fun n : ℕ => ¬ ∃ ac ∈ badProfiles l h T, hasBadProfile l h ac.1 ac.2 n
  have hsub : S ⊆ (badPrimes l h).biUnion fun p =>
      ((Ico N (2 * N)).filter fun n => p ^ (Nat.log p T + 1) ∣ n) ∪
      ((Ico N (2 * N)).filter fun n => p ^ (Nat.log p T + 1) ∣ n + h) := by
    intro n hn
    obtain ⟨hIco, hnot⟩ := mem_filter.mp hn
    obtain ⟨hnlo, _⟩ := mem_Ico.mp hIco
    let ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ) :=
      (fun p => n.factorization (p : ℕ), fun p => (n + h).factorization (p : ℕ))
    have hac_not : ac ∉ badProfiles l h T := fun hmem => hnot ⟨ac, hmem, fun _ => ⟨rfl, rfl⟩⟩
    simp only [badProfiles, mem_product, badExps, Fintype.mem_piFinset, mem_Iic, not_and_or, not_forall, not_le] at hac_not
    rw [mem_biUnion]
    rcases hac_not with ⟨p, hp⟩ | ⟨p, hp⟩
    · refine ⟨(p : ℕ), p.2, mem_union.mpr (Or.inl (mem_filter.mpr ⟨hIco, ?_⟩))⟩
      exact ((Nat.prime_of_mem_primeFactors p.2).pow_dvd_iff_le_factorization (by omega)).mpr hp
    · refine ⟨(p : ℕ), p.2, mem_union.mpr (Or.inr (mem_filter.mpr ⟨hIco, ?_⟩))⟩
      exact ((Nat.prime_of_mem_primeFactors p.2).pow_dvd_iff_le_factorization (by omega)).mpr hp
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  calc ∑ p ∈ badPrimes l h,
        (((Ico N (2 * N)).filter fun n => p ^ (Nat.log p T + 1) ∣ n) ∪
         ((Ico N (2 * N)).filter fun n => p ^ (Nat.log p T + 1) ∣ n + h)).card
      ≤ ∑ _p ∈ badPrimes l h, (2 * (N / T + 1)) := by
        apply Finset.sum_le_sum; intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hqgt : T < p ^ (Nat.log p T + 1) := Nat.lt_pow_succ_log_self hpr.one_lt T
        have hq1 : 1 ≤ p ^ (Nat.log p T + 1) := by omega
        have h1 : ((Ico N (2 * N)).filter fun n => p ^ (Nat.log p T + 1) ∣ n).card ≤ N / T + 1 := by
          have := card_multiples_shift_Ico (N := N) (s := 0) hq1
          simp only [add_zero] at this
          exact this.trans (Nat.succ_le_succ (Nat.div_le_div_left hqgt.le hT))
        have h2 : ((Ico N (2 * N)).filter fun n => p ^ (Nat.log p T + 1) ∣ n + h).card ≤ N / T + 1 :=
          (card_multiples_shift_Ico (N := N) (s := h) hq1).trans (Nat.succ_le_succ (Nat.div_le_div_left hqgt.le hT))
        exact (card_union_le ..).trans (by omega)
    _ = 2 * (badPrimes l h).card * (N / T + 1) := by simp; ring

/-- Exact count of a single residue class `r (mod d)` in `[M, 2M)` whenever `d ∣ M`. -/
private theorem card_residue_Ico_exact {M d : ℕ} (hd : 1 ≤ d) (hdM : d ∣ M) (b : ℤ) :
    ((Ico M (2 * M)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (d : ℤ)]).card = M / d := by
  let r₀ := Int.toNat (b % (d : ℤ))
  have hr0 : r₀ < d := by
    have h0 : 0 ≤ b % (d : ℤ) := Int.emod_nonneg b (by omega)
    have hlt : b % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos b (by omega)
    omega
  have hr0_mod : (r₀ : ℤ) ≡ b [ZMOD (d : ℤ)] := by
    have h0 : 0 ≤ b % (d : ℤ) := Int.emod_nonneg b (by omega)
    show (r₀ : ℤ) % (d : ℤ) = b % (d : ℤ)
    rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  obtain ⟨q, rfl⟩ := hdM
  have hbij : ((Ico (d * q) (2 * (d * q))).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (d : ℤ)]) =
      (Ico q (2 * q)).image (fun k => d * k + r₀) := by
    ext n; simp only [mem_filter, mem_Ico, mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hmod⟩
      have hnr : n ≡ r₀ [MOD d] := Int.natCast_modEq_iff.mp (hmod.trans hr0_mod.symm)
      have hrem : n % d = r₀ := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hr0] at hnr
      refine ⟨n / d, ⟨?_, ?_⟩, ?_⟩
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hlo)
      · exact (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
      · have := Nat.div_add_mod n d; omega
    · rintro ⟨k, ⟨hklo, hkhi⟩, rfl⟩
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      have h1 : ((d * k + r₀ : ℕ) : ℤ) ≡ (r₀ : ℤ) [ZMOD (d : ℤ)] := by
        rw [Int.natCast_modEq_iff]; show (d * k + r₀) % d = r₀ % d; simp
      exact h1.trans hr0_mod
  rw [hbij, card_image_of_injective _ (fun k₁ k₂ h => by nlinarith), Nat.card_Ico, Nat.mul_div_cancel_left q hd]; omega

/-- Exact mass identity for truncated `Q`-profile weights:
`0 ≤ 1 / l - ∑_{ac ∈ badProfiles l h T} badProfileWeight l h b ac.1 ac.2 ≤ 4 |Q| / T`. -/
theorem sum_badProfileWeight_bounds {l h T : ℕ} (hl : 1 ≤ l) (_hh : 1 ≤ h) (hT : 1 ≤ T) (b : ℤ) :
    (0 : ℝ) ≤ (1 : ℝ) / l - ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2 ∧
    (1 : ℝ) / l - ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2 ≤
      4 * ((badPrimes l h).card : ℝ) / (T : ℝ) := by
  let Mmax := l * ∏ p : badPrimes l h, (p : ℕ) ^ (Nat.log (p : ℕ) T + 1)
  have hMmax_pos : 1 ≤ Mmax := Nat.mul_pos hl (Finset.prod_pos fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _)
  have hMmax_r : (0 : ℝ) < (Mmax : ℝ) := by exact_mod_cast hMmax_pos
  let I := (Ico Mmax (2 * Mmax)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]
  have hI_card : I.card = Mmax / l := card_residue_Ico_exact hl (dvd_mul_right l _) b
  have hdisj : (badProfiles l h T : Set ((badPrimes l h → ℕ) × (badPrimes l h → ℕ))).PairwiseDisjoint
      fun ac => (Ico Mmax (2 * Mmax)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n := by
    intro ac₁ _ ac₂ _ hne
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => hne ?_
    have h1 := (mem_filter.mp hn1).2.2; have h2 := (mem_filter.mp hn2).2.2
    ext p
    · exact ((h1 p).1.symm.trans (h2 p).1)
    · exact ((h1 p).2.symm.trans (h2 p).2)
  let B := (badProfiles l h T).biUnion fun ac =>
    (Ico Mmax (2 * Mmax)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n
  have hBsub : B ⊆ I := by
    intro n hn; obtain ⟨ac, _, hn'⟩ := mem_biUnion.mp hn
    obtain ⟨hIco, hnb, _⟩ := mem_filter.mp hn'; exact mem_filter.mpr ⟨hIco, hnb⟩
  have hBcard : (B.card : ℝ) = (Mmax : ℝ) * ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2 := by
    rw [card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ac hac
    have hmod_dvd : badProfileMod l h ac.1 ac.2 ∣ Mmax := by
      simp only [badProfiles, mem_product, badExps, Fintype.mem_piFinset, mem_Iic] at hac
      exact Nat.mul_dvd_mul_left l (Finset.prod_dvd_prod_of_dvd _ _ fun p _ =>
        Nat.pow_dvd_pow (p : ℕ) (Nat.succ_le_succ (max_le (hac.1 p) (hac.2 p))))
    rw [filter_hasBadProfile_eq_biUnion (fun n hn => (mem_Ico.mp hn).1.trans' hMmax_pos) hl ac.1 ac.2,
      card_biUnion (pairwiseDisjoint_badValidResidues ..)]
    have hsum_eq : ∑ r ∈ badValidResidues l h b ac.1 ac.2,
        ((Ico Mmax (2 * Mmax)).filter fun n : ℕ => (n : ℤ) ≡ (r.1 : ℤ) [ZMOD (badProfileMod l h ac.1 ac.2 : ℤ)]).card =
        (badValidResidues l h b ac.1 ac.2).card * (Mmax / badProfileMod l h ac.1 ac.2) := by
      rw [Finset.sum_congr rfl fun r _ => card_residue_Ico_exact (badProfileMod_pos hl ac.1 ac.2) hmod_dvd (r.1 : ℤ),
        Finset.sum_const, smul_eq_mul]
    rw [hsum_eq, Nat.cast_mul, Nat.cast_div hmod_dvd (by have := badProfileMod_pos hl ac.1 ac.2; positivity)]
    unfold badProfileWeight; ring
  have hI_real : (I.card : ℝ) = (Mmax : ℝ) / (l : ℝ) := by
    rw [hI_card, Nat.cast_div (dvd_mul_right l _) (by positivity)]
  have hle_mass : ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2 ≤ (1 : ℝ) / l := by
    have h1 : (B.card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast card_le_card hBsub
    rw [hBcard, hI_real] at h1
    have := (mul_le_mul_iff_right₀ hMmax_r).mp (h1.trans_eq (by ring : (Mmax : ℝ) / l = (Mmax : ℝ) * ((1 : ℝ) / l)))
    exact this
  refine ⟨by linarith only [hle_mass], ?_⟩
  by_cases hQ : (badPrimes l h).card = 0
  · have hQ_empty : badPrimes l h = ∅ := card_eq_zero.mp hQ
    have hIsub : I ⊆ B := by
      intro n hn; obtain ⟨hIco, hnb⟩ := mem_filter.mp hn
      have huniq : (fun p : badPrimes l h => n.factorization (p : ℕ),
          fun p : badPrimes l h => (n + h).factorization (p : ℕ)) ∈ badProfiles l h T := by
        simp only [badProfiles, mem_product, badExps, Fintype.mem_piFinset, mem_Iic]
        exact ⟨fun p => False.elim (by simpa [hQ_empty] using p.2),
          fun p => False.elim (by simpa [hQ_empty] using p.2)⟩
      exact mem_biUnion.mpr ⟨_, huniq, mem_filter.mpr ⟨hIco, hnb, fun p => ⟨rfl, rfl⟩⟩⟩
    have hBI : B = I := Finset.Subset.antisymm hBsub hIsub
    have heq : (Mmax : ℝ) * ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2 = (Mmax : ℝ) * ((1 : ℝ) / l) := by
      rw [← hBcard, hBI, hI_real]; ring
    have heq2 := mul_left_cancel₀ hMmax_r.ne' heq
    rw [heq2, sub_self, hQ]; simp
  · have hTleM : T ≤ Mmax := by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hQ)
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hlt : T < p ^ (Nat.log p T + 1) := Nat.lt_pow_succ_log_self hpr.one_lt T
      have hdvd : p ^ (Nat.log p T + 1) ∣ Mmax :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨p, hp⟩ : badPrimes l h))) l
      exact hlt.le.trans (Nat.le_of_dvd hMmax_pos hdvd)
    have hdiff_sub : I \ B ⊆ (Ico Mmax (2 * Mmax)).filter fun n : ℕ =>
        ¬ ∃ ac ∈ badProfiles l h T, hasBadProfile l h ac.1 ac.2 n := by
      intro n hn
      obtain ⟨hnI, hnB⟩ := mem_sdiff.mp hn
      obtain ⟨hIco, hnb⟩ := mem_filter.mp hnI
      refine mem_filter.mpr ⟨hIco, fun ⟨ac, hac, hprof⟩ => hnB ?_⟩
      exact mem_biUnion.mpr ⟨ac, hac, mem_filter.mpr ⟨hIco, hnb, hprof⟩⟩
    have hdiff_card : (I.card : ℝ) - (B.card : ℝ) ≤ 2 * ((badPrimes l h).card : ℝ) * ((Mmax : ℝ) / T + 1) := by
      have h1 : I.card - B.card = (I \ B).card := (Finset.card_sdiff_of_subset hBsub).symm
      have h2 : (I \ B).card ≤ 2 * (badPrimes l h).card * (Mmax / T + 1) :=
        (card_le_card hdiff_sub).trans (card_unbounded_badProfile_Ico_le hMmax_pos hT)
      have h3 : (I.card : ℝ) - (B.card : ℝ) = ((I.card - B.card : ℕ) : ℝ) :=
        (Nat.cast_sub (card_le_card hBsub)).symm
      rw [h3, h1]
      have h4 : ((I \ B).card : ℝ) ≤ (2 * (badPrimes l h).card * (Mmax / T + 1) : ℕ) := by exact_mod_cast h2
      have hdiv : ((Mmax / T : ℕ) : ℝ) ≤ (Mmax : ℝ) / (T : ℝ) := Nat.cast_div_le
      push_cast at h4; nlinarith [Nat.cast_nonneg (α := ℝ) (badPrimes l h).card]
    have hM1 : (1 : ℝ) ≤ (Mmax : ℝ) / (T : ℝ) := (one_le_div (by exact_mod_cast hT : (0 : ℝ) < T)).mpr (by exact_mod_cast hTleM)
    have hstep : (Mmax : ℝ) * ((1 : ℝ) / l - ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2) ≤
        (Mmax : ℝ) * (4 * ((badPrimes l h).card : ℝ) / (T : ℝ)) := by
      have hlhs : (Mmax : ℝ) * ((1 : ℝ) / l - ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2) =
          (I.card : ℝ) - (B.card : ℝ) := by rw [hI_real, hBcard]; ring
      rw [hlhs]
      calc (I.card : ℝ) - (B.card : ℝ)
          ≤ 2 * ((badPrimes l h).card : ℝ) * ((Mmax : ℝ) / T + 1) := hdiff_card
        _ ≤ 2 * ((badPrimes l h).card : ℝ) * ((Mmax : ℝ) / T + (Mmax : ℝ) / T) := by gcongr
        _ = (Mmax : ℝ) * (4 * ((badPrimes l h).card : ℝ) / (T : ℝ)) := by ring
    exact (mul_le_mul_iff_right₀ hMmax_r).mp hstep

end
end AllScalesEPSElliott
