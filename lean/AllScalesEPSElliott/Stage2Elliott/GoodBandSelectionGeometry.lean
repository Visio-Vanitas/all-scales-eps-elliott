import AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassLabels
import AllScalesEPSElliott.HighFrequency.PrimeMassScales

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real Filter
noncomputable section

private theorem tuple_primes_lower (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {d : ℕ} (hd : d ∈ G.D) {p : ℕ} (hp : p ∈ d.primeFactors) :
    exp (G.L^(199/200:ℝ)) ≤ p := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  change p ∈ (G.tupleProduct x).primeFactors at hp
  rw [G.tuple_primeFactors ha] at hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨_,_,hY⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  exact (le_log_iff_exp_le (by exact_mod_cast (G.tuple_entry_prime ha x i).pos)).mp
    (hY _ _ (x i).2).2.2.1

theorem partial_divisor_geometry (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hL : 1 < G.L) {d z : ℕ} (hd : d ∈ G.D) (hz : z ∣ d) (hz1 : 1 < z) :
    exp (G.L^(199/200:ℝ)) ≤ z ∧ (z:ℝ) ≤ exp (2*G.L) ∧
      ∀ p ∈ primesTo (exp (G.L^(99/100:ℝ))), ¬p ∣ z := by
  obtain ⟨x,_,hxd⟩ := mem_image.mp hd
  change G.tupleProduct x = d at hxd
  have hdpos : 0 < d := hxd ▸ prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
  have hmin (p : ℕ) (hpp : p.Prime) (hpz : p ∣ z) :=
    G.tuple_primes_lower ha hd (hpp.mem_primeFactors (hpz.trans hz) hdpos.ne')
  obtain ⟨p,hpp,hpz⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
  have hupper := (log_le_iff_le_exp (by exact_mod_cast hdpos)).mp (hxd ▸ (G.tuple_log_bound ha x).le)
  refine ⟨(hmin p hpp hpz).trans (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < z) hpz),
    (by exact_mod_cast Nat.le_of_dvd hdpos hz : (z:ℝ) ≤ d).trans hupper,?_⟩
  intro p hp hpz
  obtain ⟨hpp,hpx⟩ := mem_primesTo.mp hp
  exact (not_le_of_gt (exp_lt_exp.mpr (rpow_lt_rpow_of_exponent_lt hL
    (by norm_num : (99/100:ℝ) < 199/200)))) ((hmin p hpp hpz).trans hpx)

set_option maxRecDepth 2048 in
theorem partial_divisor_support :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.Admissible A → 1 ≤ G.W →
      ∀ (j : ℕ) (e : ℕ × ℕ), e ∈ G.binPairs j → ∀ z : ℕ, z ∣ e.1 →
      let r := e.2 * (e.1 / z)
      (∀ p ∈ r.primeFactors, L^(100:ℕ) < (p:ℝ)) ∧
        (r.primeFactors.card:ℝ) ≤ 101*log L := by
  have ht := (isLittleO_log_rpow_atTop (r:=199/200) (by norm_num)).bound
    (show (0:ℝ)<1/200 by norm_num)
  filter_upwards [ht,eventually_gt_atTop (1:ℝ)] with L ht hL G A hGL ha hW j e he z hz r
  obtain ⟨hep,hdeg,_,_⟩ := mem_filter.mp he
  obtain ⟨hd,hq⟩ := mem_product.mp hep
  obtain ⟨x,_,hxd⟩ := mem_image.mp hd
  change G.tupleProduct x = e.1 at hxd
  have hdpos : 0 < e.1 := hxd ▸ prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
  have hdz := Nat.div_dvd_of_dvd hz
  obtain ⟨s,hs,hsq⟩ := mem_image.mp hq
  have hsqfac : e.2.primeFactors = s := hsq ▸ G.q_paddingFactors ha (mem_powerset.mp hs)
  have hsplit : r.primeFactors ⊆ e.2.primeFactors ∪ e.1.primeFactors := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    rcases hp'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h | h
    · have hqpos : 0 < e.2 := hsq ▸ prod_pos fun p hp => (G.q_prime ha ((mem_powerset.mp hs) hp)).1.pos
      exact mem_union_left _ (hp'.mem_primeFactors h hqpos.ne')
    · exact mem_union_right _ (hp'.mem_primeFactors (h.trans hdz) hdpos.ne')
  have hj : (G.J:ℝ) ≤ log L := by
    have hb := ha.2.2.2.2.2.2.2.2.2.2.1
    rw [hGL] at hb
    exact hb.trans (div_le_self (log_nonneg hL.le) (by linarith only [hW]))
  have hsize : e.1.primeFactors.card ≤ G.J := by
    rw [← hxd,G.tuple_primeFactors ha]
    simpa using card_image_le (f:=fun i => (x i:ℕ)) (s:=univ)
  refine ⟨?_,?_⟩
  · intro p hp
    rcases mem_union.mp (hsplit hp) with h | h
    · rw [hsqfac] at h
      have hpQ := (mem_powerset.mp hs) h
      rw [ha.2.2.2.2.2.2.1,hGL] at hpQ
      exact (mem_filter.mp hpQ).2.1
    · have hlower := G.tuple_primes_lower ha hd h
      rw [hGL] at hlower
      have hLp := zero_lt_one.trans hL
      have hv := rpow_pos_of_pos hLp (199/200:ℝ)
      simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL.le),abs_of_pos hv] at ht
      refine (lt_of_lt_of_le ?_ hlower)
      rw [← log_lt_iff_lt_exp (pow_pos hLp _),log_pow]
      norm_num
      linarith only [ht,hv]
  · have hc := (card_le_card hsplit).trans (card_union_le ..)
    have ht : (r.primeFactors.card:ℝ) ≤ e.2.primeFactors.card+e.1.primeFactors.card := by exact_mod_cast hc
    rw [hGL] at hdeg
    linarith only [ht,hj,hdeg, (Nat.cast_le.mpr hsize : (e.1.primeFactors.card:ℝ) ≤ G.J)]

end
end AllScalesEPSElliott.Stage2Graph.Data
