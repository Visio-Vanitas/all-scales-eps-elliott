import AllScalesEPSElliott.LowFrequency.SmoothPairSieveCRT
import AllScalesEPSElliott.LowFrequency.ExactSmoothCRT
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset

noncomputable section

private def roots {F : Type*} [Field F] [DecidableEq F] (u e : F) : Finset F :=
  if e = 0 then ∅ else {-u/e}

private theorem mem_roots {F : Type*} [Field F] [DecidableEq F] {u e k : F}
    (hn : e = 0 → u ≠ 0) : k ∈ roots u e ↔ u + e*k = 0 := by
  by_cases he : e = 0
  · simp [roots,he,hn he]
  · rw [roots, ite_eq_right he, Finset.mem_singleton, eq_div_iff he]
    constructor <;> intro h <;> linear_combination h

private def pairRoots {p : ℕ} [Fact p.Prime] (d e u v : ℕ) : Finset (ZMod p) :=
  roots (u:ZMod p) (e:ZMod p) ∪ roots (v:ZMod p) (d:ZMod p)

private theorem roots_properties {p : ℕ} [Fact p.Prime] {d e u v : ℕ}
    (h : d*u+1 = e*v) :
    (pairRoots (p:=p) d e u v).card = (if p ∣ d*e then 1 else 2) ∧
    ∀ k : ZMod p, k ∈ pairRoots d e u v ↔
      (u:ZMod p)+e*k = 0 ∨ (v:ZMod p)+d*k = 0 := by
  have hdet : (d:ZMod p)*u + 1 = e*v := by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) h
  have hp : p.Prime := Fact.out
  have hne (he : (e:ZMod p) = 0) : (u:ZMod p) ≠ 0 := by
    intro hu
    simp [he,hu] at hdet
  have hnv (hd : (d:ZMod p) = 0) : (v:ZMod p) ≠ 0 := by
    intro hv
    simp [hd,hv] at hdet
  refine ⟨?_, fun k => by simp only [pairRoots,Finset.mem_union,mem_roots hne,mem_roots hnv]⟩
  simp only [hp.dvd_mul, ← ZMod.natCast_eq_zero_iff]
  by_cases he : (e:ZMod p) = 0
  · have hd : (d:ZMod p) ≠ 0 := by intro hd; simp [he,hd] at hdet
    simp [pairRoots, roots, he, hd]
  by_cases hd : (d:ZMod p) = 0
  · simp [pairRoots, roots, he, hd]
  have hne' : -(u:ZMod p)/(e:ZMod p) ≠ -(v:ZMod p)/(d:ZMod p) := by
    intro heq
    have ht := (div_eq_div_iff he hd).mp heq
    have : (1:ZMod p) = 0 := by linear_combination hdet + ht
    exact one_ne_zero this
  simp [pairRoots, roots, he, hd, hne']

/-- The forbidden classes after writing the two quotients as u+ek and v+dk. -/
def smoothPairBad (d e u v p : ℕ) : Finset ℕ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    (pairRoots (p:=p) d e u v).image ZMod.val
  else ∅

theorem smoothPairBad_card {d e u v p : ℕ} (h : d*u+1 = e*v) (hp : p.Prime) :
    (smoothPairBad d e u v p).card = (if p ∣ d*e then 1 else 2) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [smoothPairBad, dite_eq_left hp, Finset.card_image_of_injective _ (ZMod.val_injective p)]
  exact (roots_properties (p:=p) h).1

private theorem bad_lt (d e u v : ℕ) {p a : ℕ} (hp : p.Prime) (ha : a ∈ smoothPairBad d e u v p) :
    a < p := by
  let _ : Fact p.Prime := ⟨hp⟩
  simp only [smoothPairBad, hp, ↓reduceDIte, Finset.mem_image] at ha
  obtain ⟨k,_,rfl⟩ := ha
  exact k.val_lt

theorem smoothPairBad_mem {d e u v p : ℕ} (h : d*u+1 = e*v) (hp : p.Prime) (k : ℤ) :
    (k % (p:ℤ)).toNat ∈ smoothPairBad d e u v p ↔
      (p:ℤ) ∣ u + (e:ℤ)*k ∨ (p:ℤ) ∣ v + (d:ℤ)*k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hval : (k % (p:ℤ)).toNat = (k:ZMod p).val :=
    congrArg Int.toNat (ZMod.val_intCast (n:=p) k).symm
  rw [smoothPairBad, dite_eq_left hp, hval]
  have hm : (k:ZMod p).val ∈ (pairRoots (p:=p) d e u v).image ZMod.val ↔
      (k:ZMod p) ∈ pairRoots d e u v := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨i,hi,he⟩ => (ZMod.val_injective p he) ▸ hi, fun hi => ⟨_,hi,rfl⟩⟩
  rw [hm,(roots_properties h).2]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_natCast, Int.cast_mul]

/-- Local density for exact smooth-part exponents, after the CRT factor 1/(de). -/
def smoothPairProduct (z d e : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE z, if p ∣ d*e then 1 - 1/(p:ℝ) else 1 - 2/(p:ℝ)

private theorem bad_admissible {d e u v p : ℕ} (h : d*u+1 = e*v)
    (h2 : 2 ∣ d*e) (hp : p.Prime) :
    (smoothPairBad d e u v p).card ≤ min 2 (p-1) ∧ ∀ a ∈ smoothPairBad d e u v p, a < p := by
  refine ⟨?_,fun _ => bad_lt d e u v hp⟩
  rw [smoothPairBad_card h hp]
  split
  · have := hp.two_le; omega
  · rename_i hn
    have : p ≠ 2 := by rintro rfl; contradiction
    have := hp.two_le
    omega

/-- The sieve on an integer parameter interval that represents two consecutive values.
The main factor is exactly the product of the two one-site or two-site local densities. -/
theorem smoothPairSieve_parameter (input : FundamentalSieveLemmaInput) :
    ∃ c > (0:ℝ), ∀ {d e u v z : ℕ}, d*u+1 = e*v → 2 ∣ d*e → 2 ≤ z →
      ∀ {D : ℝ}, (z:ℝ) < D → ∀ {a b : ℤ}, a < b →
      let K := (Ioc a b).filter (fun k => ∀ p ∈ Nat.primesLE z,
        ¬(p:ℤ) ∣ u + (e:ℤ)*k ∧ ¬(p:ℤ) ∣ v + (d:ℤ)*k)
      let V := smoothPairProduct z d e
      |(K.card:ℝ) - ((b:ℝ)-a)*V| ≤
        c * (((b:ℝ)-a)*V*Real.exp (-(Real.log D / Real.log z)) + D*Real.log D) := by
  obtain ⟨c,hc,he⟩ := smoothSieve_interval_bound input
  refine ⟨c,hc,?_⟩
  intro d e u v z h h2 hz D hD a b hab
  have hpr : primesTo (z:ℝ) = Nat.primesLE z := by simp [primesTo]
  have hbound := he z D a b (by exact_mod_cast hz) hD hab (smoothPairBad d e u v)
    (fun p hp => bad_admissible h h2 (Nat.prime_of_mem_primesLE (hpr ▸ hp)))
  dsimp only at hbound ⊢
  rw [hpr] at hbound
  have hV : ∏ p ∈ Nat.primesLE z, (1 - (smoothPairBad d e u v p).card/(p:ℝ)) =
      smoothPairProduct z d e := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [smoothPairBad_card h (Nat.prime_of_mem_primesLE hp)]
    split <;> norm_num
  rw [hV] at hbound
  convert hbound using 1
  congr 3
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro k _
  exact forall_congr' (fun p => forall_congr' (fun hp => by
    rw [smoothPairBad_mem h (Nat.prime_of_mem_primesLE hp), not_or]))

end
end AllScalesEPSElliott
