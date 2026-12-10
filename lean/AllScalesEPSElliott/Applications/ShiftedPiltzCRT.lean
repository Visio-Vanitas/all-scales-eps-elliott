import AllScalesEPSElliott.Applications.ShiftedPiltzTransfer
import AllScalesEPSElliott.LowFrequency.TauArithmeticCRT
import AllScalesEPSElliott.Assembly.FourierAssembly
import AllScalesEPSElliott.LowFrequency.DyadicSmoothing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Exact Möbius-CRT progression reduction for good-prime smooth classes inside bad-prime
residue classes, plus the exact band equality `shiftedPrimes z l h \ shiftedPrimes w l h = z.primesLE \ w.primesLE`.
-/

namespace AllScalesEPSElliott

open Finset Real
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

/-- Unused good primes `p ∈ shiftedPrimes w l h` not dividing `d * e`. -/
def unusedGoodPrimes (w l h d e : ℕ) : ℕ :=
  ∏ p ∈ (shiftedPrimes w l h).filter (fun p => ¬ p ∣ d * e), p

theorem coprimeGate_unusedGood_large_prime {w l h d e p : ℕ} (hp : p.Prime) (hwp : w < p) (f : ℕ → ℂ) :
    coprimeGate (unusedGoodPrimes w l h d e) f p = f p := by
  apply ite_eq_left; apply hp.coprime_iff_not_dvd.mpr; intro hdvd
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff
    (S := (shiftedPrimes w l h).filter (fun q => ¬ q ∣ d * e)) id).mp hdvd
  have hq' := Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hq).1).1
  have heq := ((Nat.dvd_prime hq'.2).mp hpq).resolve_left hp.ne_one
  omega

private theorem mobius_exact_val_sum {m a : ℕ} (hm : m ≠ 0) (ha0 : a ≠ 0) :
    (∑ r₁ ∈ (primeRadical a).divisors, (μ r₁ : ℂ) * if a * r₁ ∣ m then (1 : ℂ) else 0) =
      if a ∣ m ∧ ∀ p ∈ a.primeFactors, m.factorization p = a.factorization p then (1 : ℂ) else 0 := by
  by_cases had : a ∣ m
  · let q := m / a
    have hmq : m = a * q := (Nat.mul_div_cancel' had).symm
    have hq0 : q ≠ 0 := fun h0 => hm (by rw [hmq, h0, mul_zero])
    have hrad0 : primeRadical a ≠ 0 :=
      (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd a) (Nat.pos_of_ne_zero ha0)).ne'
    have hg0 : (primeRadical a).gcd q ≠ 0 := Nat.gcd_ne_zero_right hq0
    have hfeq : (primeRadical a).divisors.filter (fun r₁ => a * r₁ ∣ m) = ((primeRadical a).gcd q).divisors := by
      ext r₁; simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hrad0, hg0, ne_eq, not_false_eq_true, and_true]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero ha0)).mp (hmq ▸ h2)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, hmq.symm ▸ Nat.mul_dvd_mul_left a h2⟩⟩
    have hsum_eq : (∑ r₁ ∈ (primeRadical a).divisors, (μ r₁ : ℂ) * if a * r₁ ∣ m then (1 : ℂ) else 0) =
        ∑ r₁ ∈ ((primeRadical a).gcd q).divisors, (μ r₁ : ℂ) := by
      have hite : ∀ r₁ ∈ (primeRadical a).divisors,
          ((μ r₁ : ℂ) * if a * r₁ ∣ m then (1 : ℂ) else 0) = if a * r₁ ∣ m then (μ r₁ : ℂ) else 0 := by
        intro r₁ _; split_ifs <;> simp
      rw [sum_congr rfl hite, ← Finset.sum_filter, hfeq]
    have hmu_int : (∑ r₁ ∈ ((primeRadical a).gcd q).divisors, μ r₁) = if (primeRadical a).gcd q = 1 then 1 else 0 := by
      simp only [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
    have hmu_c : (∑ r₁ ∈ ((primeRadical a).gcd q).divisors, (μ r₁ : ℂ)) =
        if (primeRadical a).gcd q = 1 then (1 : ℂ) else 0 := by
      have := congrArg (fun z : ℤ => (z : ℂ)) hmu_int
      simpa only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] using this
    have hrad_cop : (primeRadical a).gcd q = 1 ↔ ∀ p ∈ a.primeFactors, m.factorization p = a.factorization p := by
      constructor
      · intro h1 p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hnd : ¬ p ∣ q := fun hpq => by
          have hprad : p ∣ primeRadical a := Finset.dvd_prod_of_mem id hp
          have := Nat.dvd_gcd hprad hpq; rw [h1] at this; exact hpr.not_dvd_one this
        rw [hmq, Nat.factorization_mul ha0 hq0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
      · intro hfac
        by_contra hne
        obtain ⟨p, hpr, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp (by rwa [Nat.coprime_iff_gcd_eq_one])
        have hpa : p ∈ a.primeFactors := by
          obtain ⟨p', hp', hpp'⟩ := (hpr.prime.dvd_finsetProd_iff (S := a.primeFactors) id).mp hp1
          rwa [((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hp')).mp hpp').resolve_left hpr.ne_one]
        have h0 := hfac p hpa
        rw [hmq, Nat.factorization_mul ha0 hq0, Finsupp.add_apply] at h0
        have hpos := hpr.factorization_pos_of_dvd hq0 hp2; omega
    rw [hsum_eq, hmu_c]
    by_cases h1 : (primeRadical a).gcd q = 1
    · rw [ite_eq_left h1, ite_eq_left ⟨had, hrad_cop.mp h1⟩]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hrad_cop.mpr h.2))]
  · rw [ite_eq_right (fun h : a ∣ m ∧ _ => had h.1)]
    exact Finset.sum_eq_zero fun r₁ _ => by rw [ite_eq_right (fun hd => had ((dvd_mul_right a r₁).trans hd)), mul_zero]

/-- Exact Möbius-CRT expansion of a good-prime smooth class inside a bad-prime residue class. -/
theorem good_smooth_class_from_progressions {N w l h d e : ℕ} (hN : 0 < N) (hl : 1 ≤ l) (_hh : 1 ≤ h)
    (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) (r₀ : Fin (badProfileMod l h ac.1 ac.2))
    (ha : goodAdmissible w l h (d, e)) (f g : ℕ → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hAP : ∀ (M : ℕ) (t : ℤ), 1 ≤ M →
      ‖∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ t [ZMOD (M : ℤ)] then
        coprimeGate (unusedGoodPrimes w l h d e) f n * coprimeGate (unusedGoodPrimes w l h d e) g (n + h)
        else 0‖ ≤ E) :
    ‖∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (badProfileMod l h ac.1 ac.2 : ℤ)] ∧
        smoothPartOn (shiftedPrimes w l h) n = d ∧ smoothPartOn (shiftedPrimes w l h) (n + h) = e then
      f n * g (n + h) else 0‖ ≤ ((tau d : ℝ) * tau e) * E := by
  obtain ⟨hd, he, hde, hsd, hse⟩ := ha
  let W := shiftedPrimes w l h
  let B := unusedGoodPrimes w l h d e
  let Mac := badProfileMod l h ac.1 ac.2
  have hMac : 1 ≤ Mac := badProfileMod_pos hl ac.1 ac.2
  have hind (n : ℕ) (hn : n ≠ 0) :
      (if smoothPartOn W n = d ∧ smoothPartOn W (n + h) = e then (1 : ℂ) else 0) =
        (if n.Coprime B then (1 : ℂ) else 0) * (if (n + h).Coprime B then (1 : ℂ) else 0) *
        (∑ r₁ ∈ (primeRadical d).divisors, ∑ s₁ ∈ (primeRadical e).divisors,
          ((μ r₁ : ℂ) * (μ s₁ : ℂ)) * (if d * r₁ ∣ n ∧ e * s₁ ∣ n + h then (1 : ℂ) else 0)) := by
    have hprod_sum : (∑ r₁ ∈ (primeRadical d).divisors, ∑ s₁ ∈ (primeRadical e).divisors,
          ((μ r₁ : ℂ) * (μ s₁ : ℂ)) * (if d * r₁ ∣ n ∧ e * s₁ ∣ n + h then (1 : ℂ) else 0)) =
        (∑ r₁ ∈ (primeRadical d).divisors, (μ r₁ : ℂ) * if d * r₁ ∣ n then (1 : ℂ) else 0) *
        (∑ s₁ ∈ (primeRadical e).divisors, (μ s₁ : ℂ) * if e * s₁ ∣ n + h then (1 : ℂ) else 0) := by
      rw [Finset.sum_mul]; apply sum_congr rfl; intro r₁ _
      rw [Finset.mul_sum]; apply sum_congr rfl; intro s₁ _
      by_cases h1 : d * r₁ ∣ n <;> by_cases h2 : e * s₁ ∣ n + h
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hprod_sum, mobius_exact_val_sum hn hd, mobius_exact_val_sum (by omega) he]
    have hiff : (smoothPartOn W n = d ∧ smoothPartOn W (n + h) = e) ↔
        (n.Coprime B ∧ (n + h).Coprime B ∧
          (d ∣ n ∧ ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p) ∧
          (e ∣ n + h ∧ ∀ p ∈ e.primeFactors, (n + h).factorization p = e.factorization p)) := by
      constructor
      · rintro ⟨hsn, hsnh⟩
        have hcop_m (m c : ℕ) (hm : m ≠ 0) (hc_eq : smoothPartOn W m = c) (hc_dvd : c ∣ d * e) : m.Coprime B := by
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
          obtain ⟨p, hpr, hpm, hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp (by rwa [Nat.coprime_iff_gcd_eq_one])
          obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finsetProd_iff (S := W.filter (fun q => ¬ q ∣ d * e)) id).mp hpB
          have hqW := (mem_filter.mp hq).1; have hqnd := (mem_filter.mp hq).2
          have heq := ((Nat.dvd_prime (Nat.prime_of_mem_primesLE (mem_filter.mp hqW).1)).mp hpq).resolve_left hpr.ne_one
          subst heq
          have hpos : 0 < c.factorization p := by
            rw [← hc_eq, smoothPartOn_factorization hm, ite_eq_left hqW]; exact hpr.factorization_pos_of_dvd hm hpm
          have hpc : p ∣ c := by
            have := (hpr.pow_dvd_iff_le_factorization (hc_eq ▸ (smoothPartOn_pos' W m).ne')).mpr hpos
            simpa using this
          exact hqnd (hpc.trans hc_dvd)
        refine ⟨hcop_m n d hn hsn (dvd_mul_right d e), hcop_m (n + h) e (by omega) hsnh (dvd_mul_left e d),
          ⟨hsn ▸ smoothPartOn_dvd W n, fun p hp => by
            have := congrArg (fun x => x.factorization p) hsn
            rwa [smoothPartOn_factorization hn, ite_eq_left (hsd p hp)] at this⟩,
          ⟨hsnh ▸ smoothPartOn_dvd W (n + h), fun p hp => by
            have := congrArg (fun x => x.factorization p) hsnh
            rwa [smoothPartOn_factorization (by omega), ite_eq_left (hse p hp)] at this⟩⟩
      · rintro ⟨hcn, hcnh, ⟨hdn, hfn⟩, ⟨henh, hfnh⟩⟩
        have hrec (m c : ℕ) (hm : m ≠ 0) (hc : c ≠ 0) (hfac : ∀ p ∈ c.primeFactors, m.factorization p = c.factorization p)
            (hzero : ∀ p ∈ W, p ∉ c.primeFactors → m.factorization p = 0) (hcs : ∀ p ∈ c.primeFactors, p ∈ W) :
            smoothPartOn W m = c := by
          apply Nat.eq_of_factorization_eq (smoothPartOn_pos' W m).ne' hc; intro p
          rw [smoothPartOn_factorization hm]
          by_cases hpW : p ∈ W
          · rw [ite_eq_left hpW]
            by_cases hpc : p ∈ c.primeFactors
            · exact hfac p hpc
            · rw [hzero p hpW hpc, Finsupp.notMem_support_iff.mp hpc]
          · rw [ite_eq_right hpW]; exact (Finsupp.notMem_support_iff.mp fun h => hpW (hcs p h)).symm
        refine ⟨hrec n d hn hd hfn (fun p hpW hpnd => ?_) hsd,
          hrec (n + h) e (by omega) he hfnh (fun p hpW hpne => ?_) hse⟩
        · have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hpW).1
          by_cases hpe : p ∈ e.primeFactors
          · have hp_nh : p ∣ n + h := (Nat.dvd_of_mem_primeFactors hpe).trans henh
            apply Nat.factorization_eq_zero_of_not_dvd; intro hpn
            exact (mem_filter.mp hpW).2 (dvd_mul_of_dvd_right ((Nat.dvd_add_right hpn).mp hp_nh) l)
          · have hpB : p ∣ B := Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨hpW, fun hde' => by
              rcases hpr.dvd_mul.mp hde' with h1 | h2
              · exact hpnd (hpr.mem_primeFactors h1 hd)
              · exact hpe (hpr.mem_primeFactors h2 he)⟩)
            exact Nat.factorization_eq_zero_of_not_dvd fun hpn =>
              Nat.not_coprime_of_dvd_of_dvd hpr.one_lt hpn hpB hcn
        · have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hpW).1
          by_cases hpd : p ∈ d.primeFactors
          · have hp_n : p ∣ n := (Nat.dvd_of_mem_primeFactors hpd).trans hdn
            apply Nat.factorization_eq_zero_of_not_dvd; intro hpnh
            exact (mem_filter.mp hpW).2 (dvd_mul_of_dvd_right ((Nat.dvd_add_right hp_n).mp hpnh) l)
          · have hpB : p ∣ B := Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨hpW, fun hde' => by
              rcases hpr.dvd_mul.mp hde' with h1 | h2
              · exact hpd (hpr.mem_primeFactors h1 hd)
              · exact hpne (hpr.mem_primeFactors h2 he)⟩)
            exact Nat.factorization_eq_zero_of_not_dvd fun hpnh =>
              Nat.not_coprime_of_dvd_of_dvd hpr.one_lt hpnh hpB hcnh
    by_cases hcond : smoothPartOn W n = d ∧ smoothPartOn W (n + h) = e
    · have ⟨h1, h2, h3, h4⟩ := hiff.mp hcond
      rw [ite_eq_left hcond, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4]; ring
    · rw [ite_eq_right hcond]
      by_cases h1 : n.Coprime B
      · by_cases h2 : (n + h).Coprime B
        · by_cases h3 : d ∣ n ∧ ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p
          · have h4 : ¬(e ∣ n + h ∧ ∀ p ∈ e.primeFactors, (n + h).factorization p = e.factorization p) :=
              fun h4 => hcond (hiff.mpr ⟨h1, h2, h3, h4⟩)
            rw [ite_eq_right h4, mul_zero, mul_zero]
          · rw [ite_eq_right h3, zero_mul, mul_zero]
        · rw [ite_eq_right h2, mul_zero, zero_mul]
      · rw [ite_eq_right h1, zero_mul, zero_mul]
  have hexp : (∑ n ∈ Ico N (2 * N), if (n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (Mac : ℤ)] ∧
        smoothPartOn W n = d ∧ smoothPartOn W (n + h) = e then f n * g (n + h) else 0) =
      ∑ r₁ ∈ (primeRadical d).divisors, ∑ s₁ ∈ (primeRadical e).divisors,
        ((μ r₁ : ℂ) * (μ s₁ : ℂ)) * ∑ n ∈ Ico N (2 * N),
          if (n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (Mac : ℤ)] ∧ d * r₁ ∣ n ∧ e * s₁ ∣ n + h then
            coprimeGate B f n * coprimeGate B g (n + h) else 0 := by
    have hpt (n : ℕ) (hn : n ∈ Ico N (2 * N)) :
        (if (n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (Mac : ℤ)] ∧ smoothPartOn W n = d ∧ smoothPartOn W (n + h) = e then f n * g (n + h) else 0) =
          ∑ r₁ ∈ (primeRadical d).divisors, ∑ s₁ ∈ (primeRadical e).divisors,
            ((μ r₁ : ℂ) * (μ s₁ : ℂ)) * if (n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (Mac : ℤ)] ∧ d * r₁ ∣ n ∧ e * s₁ ∣ n + h then
              coprimeGate B f n * coprimeGate B g (n + h) else 0 := by
      have hn0 : n ≠ 0 := (hN.trans_le (mem_Ico.mp hn).1).ne'
      have hi := hind n hn0
      by_cases hmod : (n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (Mac : ℤ)]
      · have h1 : (if (n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (Mac : ℤ)] ∧ smoothPartOn W n = d ∧ smoothPartOn W (n + h) = e then f n * g (n + h) else 0) =
            (if smoothPartOn W n = d ∧ smoothPartOn W (n + h) = e then (1 : ℂ) else 0) * (f n * g (n + h)) := by
          by_cases h2 : smoothPartOn W n = d ∧ smoothPartOn W (n + h) = e <;> simp [hmod, h2]
        rw [h1, hi, mul_assoc]
        simp only [sum_mul, mul_sum]
        apply sum_congr rfl; intro r₁ _; apply sum_congr rfl; intro s₁ _
        dsimp only [coprimeGate]
        by_cases hc1 : n.Coprime B <;> by_cases hc2 : (n + h).Coprime B <;>
          by_cases hd1 : d * r₁ ∣ n <;> by_cases hd2 : e * s₁ ∣ n + h <;> simp [hmod, hc1, hc2, hd1, hd2]
      · simp [hmod]
    rw [sum_congr rfl hpt, sum_comm]
    apply sum_congr rfl; intro r₁ _; rw [sum_comm]; apply sum_congr rfl; intro s₁ _; exact (mul_sum ..).symm
  rw [hexp]
  have hD : ((primeRadical d).divisors.card : ℝ) ≤ tau d := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hd d.prod_primeFactors_dvd)
  have hF : ((primeRadical e).divisors.card : ℝ) ≤ tau e := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd he e.prod_primeFactors_dvd)
  have hmu (x : ℕ) : ‖(μ x : ℂ)‖ ≤ 1 := by rcases ArithmeticFunction.moebius_eq_or x with hx | hx | hx <;> simp [hx]
  have hcop_Mac (c r₁ : ℕ) (hc0 : c ≠ 0) (hc : ∀ p ∈ c.primeFactors, p ∈ W) (hr₁ : r₁ ∈ (primeRadical c).divisors) :
      (c * r₁).Coprime Mac := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hpr, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp (by rwa [Nat.coprime_iff_gcd_eq_one])
    have hpW : p ∈ W := by
      rcases hpr.dvd_mul.mp hp1 with h1 | h2
      · exact hc p (hpr.mem_primeFactors h1 hc0)
      · have hprad : p ∣ primeRadical c := h2.trans (Nat.dvd_of_mem_divisors hr₁)
        obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finsetProd_iff (S := c.primeFactors) id).mp hprad
        have heq := ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hpq).resolve_left hpr.ne_one
        rw [heq]; exact hc q hq
    have hplh : p ∣ l * h := by
      unfold Mac badProfileMod at hp2
      rcases hpr.dvd_mul.mp hp2 with hl' | hprod
      · exact dvd_mul_of_dvd_left hl' h
      · obtain ⟨q, _, hq⟩ := (hpr.prime.dvd_finsetProd_iff (S := Finset.univ)
          (fun q : badPrimes l h => (q : ℕ) ^ (max (ac.1 q) (ac.2 q) + 1))).mp hprod
        have heq := (Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors q.2)).mp (hpr.dvd_of_dvd_pow hq)
        rw [heq]; exact Nat.dvd_of_mem_primeFactors q.2
    exact (mem_filter.mp hpW).2 hplh
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => ((primeRadical e).divisors.card : ℝ) * E) ?_).trans ?_)
  · intro r₁ hr₁
    refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => E) ?_).trans_eq (by simp))
    intro s₁ hs₁
    have hco1 : (d * r₁).Coprime (e * s₁) := (smoothPart_crt_moduli hde hr₁ hs₁).1
    have hco2 : (d * r₁).Coprime Mac := hcop_Mac d r₁ hd hsd hr₁
    have hco3 : (e * s₁).Coprime Mac := hcop_Mac e s₁ he hse hs₁
    have hco12 : ((d * r₁) * (e * s₁)).Coprime Mac := hco2.mul_left hco3
    have hM1 : 1 ≤ d * r₁ := Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_mem_divisors hr₁)
    have hM2 : 1 ≤ e * s₁ := Nat.mul_pos (Nat.pos_of_ne_zero he) (Nat.pos_of_mem_divisors hs₁)
    set M2 := e * s₁
    let hrem := (M2 - h % M2) % M2
    let crt1 := Nat.chineseRemainder hco1 0 hrem
    let crt2 := Nat.chineseRemainder hco12 crt1.1 r₀.1
    have hcrt_iff (n : ℕ) :
        ((n : ℤ) ≡ (r₀.1 : ℤ) [ZMOD (Mac : ℤ)] ∧ d * r₁ ∣ n ∧ M2 ∣ n + h) ↔
        (n : ℤ) ≡ (crt2.1 : ℤ) [ZMOD ((d * r₁ * M2 * Mac : ℕ) : ℤ)] := by
      have hdiv_e : M2 ∣ n + h ↔ n ≡ hrem [MOD M2] := by
        rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
        have hlt : h % M2 < M2 := Nat.mod_lt h hM2
        constructor
        · intro h0; dsimp [hrem]; rw [Nat.mod_mod]
          have hadd := Nat.add_mod n h M2; rw [h0] at hadd
          have hnlt := Nat.mod_lt n hM2
          by_cases hhm : h % M2 = 0
          · rw [hhm, add_zero, Nat.mod_eq_of_lt hnlt] at hadd; simp [hhm, hadd.symm]
          · have hsum : n % M2 + h % M2 = M2 := by
              have hle : n % M2 + h % M2 < 2 * M2 := by omega
              have hpos : 0 < n % M2 + h % M2 := by omega
              obtain ⟨k, hk⟩ := Nat.dvd_iff_mod_eq_zero.mpr hadd.symm
              have hk1 : k = 1 := by
                have hk0 : k ≠ 0 := by rintro rfl; omega
                have hk2 : k < 2 := by by_contra! hge; have := Nat.mul_le_mul_left M2 hge; omega
                omega
              rw [hk1, mul_one] at hk; exact hk
            have hlt2 : M2 - h % M2 < M2 := by omega
            rw [Nat.mod_eq_of_lt hlt2]; omega
        · intro hme; dsimp [hrem] at hme; rw [Nat.mod_mod] at hme
          rw [Nat.add_mod, hme]
          by_cases hhm : h % M2 = 0
          · simp [hhm]
          · have hmod : (M2 - h % M2) % M2 = M2 - h % M2 := Nat.mod_eq_of_lt (by omega)
            rw [hmod, show M2 - h % M2 + h % M2 = M2 by omega, Nat.mod_self]
      rw [Int.natCast_modEq_iff, Int.natCast_modEq_iff, ← Nat.modEq_zero_iff_dvd, hdiv_e]
      constructor
      · rintro ⟨hmM, hmd, hme⟩
        have hc1 : n ≡ crt1.1 [MOD d * r₁ * M2] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hco1).mp ⟨hmd.trans crt1.2.1.symm, hme.trans crt1.2.2.symm⟩
        exact (Nat.modEq_and_modEq_iff_modEq_mul hco12).mp ⟨hc1.trans crt2.2.1.symm, hmM.trans crt2.2.2.symm⟩
      · intro hall
        obtain ⟨hc1, hmM⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hco12).mpr hall
        obtain ⟨hmd, hme⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hco1).mpr (hc1.trans crt2.2.1)
        exact ⟨hmM.trans crt2.2.2, hmd.trans crt1.2.1, hme.trans crt1.2.2⟩
    simp_rw [hcrt_iff]
    rw [norm_mul, norm_mul]
    have hMtot : 1 ≤ d * r₁ * M2 * Mac := Nat.mul_pos (Nat.mul_pos hM1 hM2) hMac
    exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hmu r₁)).trans (hmu s₁))).trans
      (hAP _ (crt2.1 : ℤ) hMtot)
  · simp only [sum_const, nsmul_eq_mul]
    change ((primeRadical d).divisors.card : ℝ) * (((primeRadical e).divisors.card : ℝ) * E) ≤ _
    rw [← mul_assoc]; gcongr

/-- Once `l * h ≤ w ≤ z`, the medium prime band `shiftedPrimes z l h \ shiftedPrimes w l h`
equals `z.primesLE \ w.primesLE` identically. -/
theorem shiftedPrimes_sdiff_eq_primesLE_sdiff {w z l h : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) (hw : l * h ≤ w) :
    shiftedPrimes z l h \ shiftedPrimes w l h = z.primesLE \ w.primesLE := by
  ext p
  simp only [Finset.mem_sdiff, shiftedPrimes, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨⟨hpz, hpr⟩, hnd⟩, hnot⟩
    exact ⟨⟨hpz, hpr⟩, fun ⟨hpw, _⟩ => hnot ⟨⟨hpw, hpr⟩, hnd⟩⟩
  · rintro ⟨⟨hpz, hpr⟩, hnot⟩
    have hpw : w < p := by by_contra! hle; exact hnot ⟨hle, hpr⟩
    have hnd : ¬ p ∣ l * h := fun hd => by have := Nat.le_of_dvd (Nat.mul_pos hl hh) hd; omega
    exact ⟨⟨⟨hpz, hpr⟩, hnd⟩, fun ⟨⟨hpw', _⟩, _⟩ => hnot ⟨hpw', hpr⟩⟩

end
end AllScalesEPSElliott
