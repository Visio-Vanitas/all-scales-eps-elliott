import AllScalesEPSElliott.LiteratureInputs
import AllScalesEPSElliott.Community.GoldbachProofs.KcOmegaFundamentalSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Unconditional discharge of `FundamentalSieveLemmaInput` directly from the vendored
`KcOmegaFundamentalSieve` module of `CGandGameEngineLearner/goldbach-proofs`
(Apache-2.0, commit `b8f12b89085a8e17`).
-/

namespace AllScalesEPSElliott

open Finset Real

noncomputable section

/-- Unconditional discharge of `FundamentalSieveLemmaInput`. -/
theorem proved_fundamental_sieve_input : FundamentalSieveLemmaInput := by
  obtain ⟨C, hC, hS⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  refine ⟨C, hC, ?_⟩
  intro z D X K bad hz hzD hX hbad hrem
  let ρ : ℕ → ℕ := fun p => (bad p).card
  have hCls : ∀ l : ℕ, Nat.Prime l → (l : ℝ) ≤ z →
      (bad l).card = ρ l ∧ ρ l ≤ min 2 (l - 1) ∧ ∀ c ∈ bad l, c < l := by
    intro l hl hlz
    have hmem : l ∈ primesTo z := Nat.mem_primesLE.mpr ⟨Nat.le_floor hlz, hl⟩
    exact ⟨rfl, (hbad l hmem).1, (hbad l hmem).2⟩
  have hPeq : ∀ (inst : DecidablePred Nat.Prime),
      @Finset.filter ℕ Nat.Prime inst (Finset.range (Nat.floor z + 1)) = primesTo z := by
    intro inst
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, primesTo, Nat.mem_primesLE]
  have hres := hS z D ρ bad K X hz hzD hX hCls (fun d hd hdp hdD => by
    have hfeq : ∀ (inst : DecidablePred _),
        @Finset.filter ℤ
          (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ bad p) inst K =
        K.filter (fun n => ∀ p ∈ d.primeFactors, (n % (p : ℤ)).toNat ∈ bad p) := by
      intro inst; ext m; simp only [Finset.mem_filter]
    refine ⟨((K.filter (fun n => ∀ p ∈ d.primeFactors, (n % (p : ℤ)).toNat ∈ bad p)).card : ℝ) -
      X * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ), hrem d hd hdp hdD, ?_⟩
    rw [hfeq]; ring)
  dsimp only at hres
  have hKeq : ∀ (inst1 : DecidablePred Nat.Prime) (inst2 : DecidablePred _),
      @Finset.filter ℤ
        (fun m => ∀ l ∈ @Finset.filter ℕ Nat.Prime inst1 (Finset.range (Nat.floor z + 1)),
          Int.toNat (m % (l : ℤ)) ∉ bad l) inst2 K =
      K.filter (fun n => ∀ p ∈ primesTo z, (n % (p : ℤ)).toNat ∉ bad p) := by
    intro inst1 inst2
    ext m
    simp only [Finset.mem_filter, hPeq inst1]
  rw [hKeq, hPeq] at hres
  exact hres

end
end AllScalesEPSElliott
