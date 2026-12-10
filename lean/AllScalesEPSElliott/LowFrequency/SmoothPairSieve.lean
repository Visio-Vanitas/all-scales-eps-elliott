import AllScalesEPSElliott.LowFrequency.SmoothPairSieveFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset

noncomputable section

def smoothPairStarts (A B z d e : ℕ) : Finset ℕ :=
  (Ioc A B).filter (fun n => smoothPart z n = d ∧ smoothPart z (n+1) = e)

private theorem pair_on_class {d e u v z : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hsd : ∀ p ∈ d.primeFactors, p ≤ z) (hse : ∀ p ∈ e.primeFactors, p ≤ z)
    (hh : d*u+1 = e*v) (k : ℕ) (hn : 0 < d*u+d*e*k) :
    (smoothPart z (d*u+d*e*k) = d ∧ smoothPart z (d*u+d*e*k+1) = e) ↔
      ∀ p ∈ Nat.primesLE z, ¬(p:ℤ) ∣ u+(e:ℤ)*(k:ℤ) ∧ ¬(p:ℤ) ∣ v+(d:ℤ)*(k:ℤ) := by
  have h0 : d*u+d*e*k = d*(u+e*k) := by ring
  have h1 : d*u+d*e*k+1 = e*(v+d*k) := by linarith only [hh]
  have hu : u+e*k ≠ 0 := by intro hz; rw [h0,hz,mul_zero] at hn; exact hn.false
  have hv : v+d*k ≠ 0 := by intro hz; rw [hz,mul_zero] at h1; lia
  rw [h1,h0,smoothPart_mul_eq_iff hd hu hsd,smoothPart_mul_eq_iff he hv hse]
  have hcast (a b p : ℕ) : (p:ℤ) ∣ a+(b:ℤ)*(k:ℤ) ↔ p ∣ a+b*k := by exact_mod_cast Iff.rfl
  simp only [hcast, Nat.mem_primesLE]
  aesop

private theorem pair_parameter_card {A B d e u v z : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hsd : ∀ p ∈ d.primeFactors, p ≤ z) (hse : ∀ p ∈ e.primeFactors, p ≤ z)
    (hh : d*u+1=e*v) (hr : d*u < d*e) (hA : d*u ≤ A) (hAB : A ≤ B)
    (hcrt : ∀ n, (d ∣ n ∧ e ∣ n+1) ↔ n ≡ d*u [MOD d*e]) :
    (smoothPairStarts A B z d e).card =
      ((Ioc (((A-d*u)/(d*e):ℕ):ℤ) (((B-d*u)/(d*e):ℕ):ℤ)).filter
        (fun k => ∀ p ∈ Nat.primesLE z, ¬(p:ℤ) ∣ u+(e:ℤ)*k ∧ ¬(p:ℤ) ∣ v+(d:ℤ)*k)).card := by
  let r := d*u
  let q := d*e
  have hq : 0 < q := Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he)
  have hB : r ≤ B := hA.trans hAB
  have hint (k : ℕ) : A < r+q*k ∧ r+q*k ≤ B ↔
      (A-r)/q < k ∧ k ≤ (B-r)/q := by
    rw [Nat.div_lt_iff_lt_mul hq, Nat.le_div_iff_mul_le hq, Nat.mul_comm k q]
    omega
  have hnEq (n : ℕ) (hn : n ∈ smoothPairStarts A B z d e) : n = r+q*(n/q) := by
    obtain ⟨_,hs,ht⟩ := Finset.mem_filter.mp hn
    have hmod := (hcrt n).mp ⟨hs ▸ smoothPart_dvd z n,ht ▸ smoothPart_dvd z (n+1)⟩
    have hm : n % q = r := Eq.trans hmod (Nat.mod_eq_of_lt hr)
    simpa only [hm] using (Nat.mod_add_div n q).symm
  apply Finset.card_nbij' (fun n : ℕ => ((n/q:ℕ):ℤ)) (fun k : ℤ => r+q*k.toNat)
  · intro n hn
    have hn' := hnEq n hn
    obtain ⟨hi,h0,h1⟩ := Finset.mem_filter.mp hn
    obtain ⟨hAn,hnB⟩ := Finset.mem_Ioc.mp hi
    have hk := (hint (n/q)).mp (hn' ▸ And.intro hAn hnB)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨Int.ofNat_lt.mpr hk.1,Int.ofNat_le.mpr hk.2⟩,?_⟩
    exact (pair_on_class hd he hsd hse hh (n/q) (hn' ▸ (Nat.zero_le A).trans_lt hAn)).mp
      ⟨hn' ▸ h0,hn' ▸ h1⟩
  · intro k hk
    obtain ⟨hi,hres⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hi
    have hk0 : (0:ℤ) ≤ k := (Int.natCast_nonneg ((A-r)/q)).trans hlo.le
    have heqi := Int.toNat_of_nonneg hk0
    have hk' : (A-r)/q < k.toNat ∧ k.toNat ≤ (B-r)/q :=
      ⟨Int.ofNat_lt.mp (heqi ▸ hlo),Int.ofNat_le.mp (heqi ▸ hhi)⟩
    have hnb := (hint k.toNat).mpr hk'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr hnb,?_⟩
    apply (pair_on_class hd he hsd hse hh k.toNat ((Nat.zero_le A).trans_lt hnb.1)).mpr
    simpa only [heqi] using hres
  · intro n hn
    change r + q * (Int.ofNat (n/q)).toNat = n
    exact (hnEq n hn).symm
  · intro k hk
    obtain ⟨hi,_⟩ := Finset.mem_filter.mp hk
    have hlo := (Finset.mem_Ioc.mp hi).1
    have hk0 : (0:ℤ) ≤ k := (Int.natCast_nonneg ((A-r)/q)).trans hlo.le
    change (((r + q*k.toNat)/q:ℕ):ℤ) = k
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, Nat.zero_add, Int.toNat_of_nonneg hk0]

private theorem endpoint_discrepancy {A B r q : ℕ} (hq : 0 < q) (hA : r ≤ A) (hAB : A ≤ B) :
    |((((B-r)/q:ℕ):ℝ)-(((A-r)/q:ℕ):ℝ)) - ((B:ℝ)-A)/q| ≤ 1 := by
  have hB := hA.trans hAB
  have ha := Nat.div_add_mod (A-r) q
  have hb := Nat.div_add_mod (B-r) q
  have ha' : (q:ℝ)*((A-r)/q:ℕ)+((A-r)%q:ℕ) = (A:ℝ)-r := by
    rw [← Nat.cast_sub hA]; exact_mod_cast ha
  have hb' : (q:ℝ)*((B-r)/q:ℕ)+((B-r)%q:ℕ) = (B:ℝ)-r := by
    rw [← Nat.cast_sub hB]; exact_mod_cast hb
  have hma : (((A-r)%q:ℕ):ℝ) < q := by exact_mod_cast Nat.mod_lt (A-r) hq
  have hmb : (((B-r)%q:ℕ):ℝ) < q := by exact_mod_cast Nat.mod_lt (B-r) hq
  have hrq : (0:ℝ)<q := by exact_mod_cast hq
  rw [abs_le]
  constructor
  · rw [le_sub_comm,← sub_le_sub_iff_right (1:ℝ)] 
    field_simp
    linarith only [ha',hb',hmb,Nat.cast_nonneg (α:=ℝ) ((A-r)%q)]
  · rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hrq]
    linarith only [ha',hb',hma,Nat.cast_nonneg (α:=ℝ) ((B-r)%q)]

private theorem product_bounds {z d e : ℕ} : 0 ≤ smoothPairProduct z d e ∧ smoothPairProduct z d e ≤ 1 := by
  have bounds (p : ℕ) (hp : p ∈ Nat.primesLE z) :
      0 ≤ (if p ∣ d*e then 1 - 1/(p:ℝ) else 1 - 2/(p:ℝ)) ∧
      (if p ∣ d*e then 1 - 1/(p:ℝ) else 1 - 2/(p:ℝ)) ≤ 1 := by
    have hpr : 2 ≤ (p:ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hp0 : 0 < (p:ℝ) := by linarith
    split_ifs <;> constructor
    · rw [sub_nonneg, div_le_iff₀ hp0, one_mul]; linarith only [hpr]
    · exact sub_le_self _ (by positivity)
    · rw [sub_nonneg, div_le_iff₀ hp0, one_mul]; exact hpr
    · exact sub_le_self _ (by positivity)
  exact ⟨Finset.prod_nonneg (fun p hp => (bounds p hp).1),
    Finset.prod_le_one₀ (fun p hp => (bounds p hp).1) (fun p hp => (bounds p hp).2)⟩

/-- At the prime 2 two forbidden classes exhaust the residue ring. -/
theorem smoothPair_parity_zero {A B z d e : ℕ} (hz : 2 ≤ z) (hd : d ≠ 0) (he : e ≠ 0)
    (hsd : ∀ p ∈ d.primeFactors, p ≤ z) (hse : ∀ p ∈ e.primeFactors, p ≤ z)
    (h2 : ¬2 ∣ d*e) : smoothPairStarts A B z d e = ∅ ∧ smoothPairProduct z d e = 0 := by
  have odd_quot {x a : ℕ} (hx : x ≠ 0) (ha : a ≠ 0) (hs : ∀ p ∈ a.primeFactors, p ≤ z)
      (hev : smoothPart z x = a) (hoa : ¬2 ∣ a) : ¬2 ∣ x := by
    obtain ⟨k,rfl⟩ := (hev ▸ smoothPart_dvd z x : a ∣ x)
    have hk : k ≠ 0 := by rintro rfl; simp at hx
    exact fun h => ((Nat.prime_two.dvd_mul.mp h).elim hoa
      ((smoothPart_mul_eq_iff ha hk hs).mp hev 2 Nat.prime_two hz))
  constructor
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hi,h0,h1⟩ := Finset.mem_filter.mp hn
    have hn0 := ((Nat.zero_le A).trans_lt (Finset.mem_Ioc.mp hi).1).ne'
    have ll := odd_quot hn0 hd hsd h0 (fun h => h2 (dvd_mul_of_dvd_left h _))
    have lr := odd_quot (Nat.succ_ne_zero n) he hse h1 (fun h => h2 (dvd_mul_of_dvd_right h _))
    omega
  · apply Finset.prod_eq_zero (Nat.mem_primesLE.mpr ⟨hz,Nat.prime_two⟩)
    norm_num [h2]

/-- Count an actual prescribed pair of smooth parts on (A,B], including the zero-density parity
case. The remainder 1 is the explicit endpoint correction for the CRT parameter interval. -/
theorem smoothPairSieve_count (input : FundamentalSieveLemmaInput) :
    ∃ c > (0:ℝ), ∀ {d e z : ℕ}, d ≠ 0 → e ≠ 0 → d.Coprime e →
      (∀ p ∈ d.primeFactors, p ≤ z) → (∀ p ∈ e.primeFactors, p ≤ z) → 2 ≤ z →
      ∀ {D : ℝ}, (z:ℝ) < D → ∀ {A B : ℕ}, d*e ≤ A → A + d*e ≤ B →
      let Y := ((B:ℝ)-A)/((d:ℝ)*e)
      let V := smoothPairProduct z d e
      |((smoothPairStarts A B z d e).card:ℝ) - Y*V| ≤
        c*((Y+1)*V*Real.exp (-(Real.log D / Real.log z)) + D*Real.log D) + 1 := by
  obtain ⟨c,hc,hpar⟩ := smoothPairSieve_parameter input
  refine ⟨c,hc,?_⟩
  intro d e z hd he hde hsd hse hz D hD A B hA hAB
  dsimp only
  have hq : 0 < d*e := Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he)
  have hR : A ≤ B := (Nat.le_add_right A _).trans hAB
  by_cases h2 : 2 ∣ d*e
  · obtain ⟨r,hr,hcrt⟩ := smoothPart_crt_residue hde hd he
    obtain ⟨hdR,heR⟩ := (hcrt r).mpr Nat.ModEq.rfl
    obtain ⟨u,rfl⟩ := hdR
    obtain ⟨v,hv⟩ := heR
    let a := (A-d*u)/(d*e)
    let b := (B-d*u)/(d*e)
    have ha : d*u ≤ A := hr.le.trans hA
    have hab : a < b := by
      have hle : (A-d*u)+(d*e) ≤ B-d*u := by omega
      have hdiv := Nat.div_le_div_right (c:=d*e) hle
      exact Nat.lt_of_succ_le (by simpa only [Nat.add_div_right _ hq] using hdiv)
    have H := hpar hv h2 hz hD (a:=(a:ℤ)) (b:=(b:ℤ)) (by exact_mod_cast hab)
    dsimp only at H
    rw [← pair_parameter_card hd he hsd hse hv hr ha hR hcrt] at H
    simp only [Int.cast_natCast] at H
    let y := ((B:ℝ)-A)/((d:ℝ)*e)
    let x := (b:ℝ)-a
    let V := smoothPairProduct z d e
    let E := Real.exp (-(Real.log D/Real.log z))
    have hend : |x-y| ≤ 1 := by
      simpa only [Nat.cast_mul] using endpoint_discrepancy hq ha hR
    have hV := product_bounds (d:=d) (e:=e) (z:=z)
    have hdiff : |x*V-y*V| ≤ 1 := by
      rw [← sub_mul,abs_mul,abs_of_nonneg hV.1]
      exact (mul_le_mul hend hV.2 hV.1 zero_le_one).trans_eq (one_mul 1)
    have hxy : x ≤ y+1 := by linarith only [(abs_le.mp hend).2]
    have hmono : x*V*E ≤ (y+1)*V*E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hV.1) (Real.exp_pos _).le
    change |((smoothPairStarts A B z d e).card:ℝ)-y*V| ≤ c*((y+1)*V*E+D*Real.log D)+1
    change |((smoothPairStarts A B z d e).card:ℝ)-x*V| ≤ c*(x*V*E+D*Real.log D) at H
    refine (abs_sub_le _ (x*V) _).trans (add_le_add (H.trans ?_) hdiff)
    exact mul_le_mul_of_nonneg_left (add_le_add_left hmono _) hc.le
  · obtain ⟨hstart,hV⟩ := smoothPair_parity_zero (A:=A) (B:=B) hz hd he hsd hse h2
    rw [hstart,hV]
    simp only [Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero,zero_mul,zero_add]
    have hz' : 2 ≤ (z:ℝ) := by exact_mod_cast hz
    have hD1 : 1 ≤ D := by linarith only [hz',hD]
    positivity [Real.log_nonneg hD1]

end
end AllScalesEPSElliott
