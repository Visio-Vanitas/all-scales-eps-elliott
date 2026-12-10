import AllScalesEPSElliott.LiteratureInputs
import AllScalesEPSElliott.Stage2Elliott.ArithmeticGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Exact pure-Mathlib statements matching the 6 community tasks published on
`https://www.goldbach.tech/problems/erdos/`:
1. `L-erdos-eps-mod-five-theta`               (`CommunityModFiveThetaStmt`)
2. `L-erdos-eps-mrt-short-exponential`        (`CommunityMRTShortExpStmt`)
3. `L-erdos-eps-coleman-vk-prime-sum`         (`CommunityColemanVKStmt`)
4. `L-erdos-eps-oai007-wordwise-trace`        (`CommunityOAI007WordwiseTraceStmt`)
5. `L-erdos-eps-oai007-deleted-envelope`      (`CommunityOAI007DeletedEnvelopeStmt`)
6. `L-erdos-eps-oai007-truncated-site-weight` (`CommunityOAI007TruncatedSiteWeightStmt`)

Each `def` body below uses only pure `Mathlib` identifiers and contains no `open` keyword,
matching the published task statements character-for-character so harvested community proofs
plug directly into `Community/HarvestGlue.lean` and `Community/HarvestAssembly.lean`.
-/

namespace AllScalesEPSElliott.Community

noncomputable section

/-- Exact statement of `L-erdos-eps-mod-five-theta`. -/
def CommunityModFiveThetaStmt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 0 < B ∧
    Filter.Eventually (fun x : ℝ => ∀ ones : Bool,
      |(Finset.sum ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => decide (p % 5 = 1) = ones))
          (fun p : ℕ => Real.log (p : ℝ))) -
        (if ones then (1 : ℝ) / 4 else (3 : ℝ) / 4) * x| ≤
        B * x * Real.exp (-c * Real.sqrt (Real.log x))) Filter.atTop

/-- Exact statement of `L-erdos-eps-mrt-short-exponential`. -/
def CommunityMRTShortExpStmt : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
    f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
    ∀ α : ℝ,
      let Q : ℝ := min ((Real.log X) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5)
      let M : ℝ := sInf {v : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧
        ∃ χ : DirichletCharacter ℂ q, ∃ t : ℝ, |t| ≤ X ∧
          v = Finset.sum (Nat.primesLE ⌊X⌋₊) (fun p : ℕ =>
            (1 - (f p * star (χ (p : ZMod q) *
              Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ))}
      (intervalIntegral (fun x : ℝ => ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
          (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖)
        (0 : ℝ) X MeasureTheory.volume) ≤
        B * H * X * (Real.exp (-M / 20) + Real.log (Real.log H) / Real.log H +
          1 / (Real.log X) ^ (1 / 700 : ℝ))

/-- Exact statement of `L-erdos-eps-coleman-vk-prime-sum`. -/
def CommunityColemanVKStmt : Prop :=
  letI := Classical.propDecidable;
  ∃ B : ℝ, 0 < B ∧ Filter.Eventually (fun X : ℝ =>
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log (2 * X ^ 2)) ^ (1 / 125 : ℝ) →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
    χ ≠ 1 ∨ 2 * Real.log (Real.log X) ≤ |t| →
    ‖Finset.sum ((Nat.primesLE ⌊X / 2⌋₊).filter
        (fun p : ℕ => Real.exp ((Real.log X) ^ (3 / 4 : ℝ)) ≤ (p : ℝ)))
      (fun p : ℕ => (χ (p : ZMod q) *
        Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) / (p : ℂ))‖ ≤ B)
    Filter.atTop

/-- Exact statement of `L-erdos-eps-oai007-wordwise-trace`. -/
def CommunityOAI007WordwiseTraceStmt : Prop :=
  letI := Classical.propDecidable;
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A → ∀ W : ℝ, 10 ≤ W →
    Filter.Eventually (fun L : ℝ =>
      ∀ (X : ℝ) (J : ℕ) (bands : Fin J → Finset ℕ) (Q : Finset ℕ) (h l : ℕ) (b : ℤ),
      let P : Finset ℕ := Finset.univ.biUnion bands
      let D : Finset ℕ := (Finset.univ : Finset ((i : Fin J) → bands i)).image
        (fun t => Finset.prod Finset.univ (fun i => (t i : ℕ)))
      let η : ℝ := Real.exp (-(J : ℝ))
      let K : ℝ := Real.exp (4 * (J : ℝ))
      let bins : Finset ℕ := Finset.Icc 0 ⌊100 * L / η⌋₊
      let T : ℕ → ℝ := fun j => X * Real.exp ((j : ℝ) * η)
      let M : ℕ := ⌈Real.exp (103 * L)⌉₊
      let padProd : Finset ℕ → ℕ := fun q => Finset.prod q (fun p => p)
      let binPairs : ℕ → Finset (ℕ × ℕ) := fun j =>
        (D ×ˢ (Q.powerset.image padProd)).filter (fun x =>
          let y := Real.log ((x.1 * x.2 : ℕ) : ℝ)
          (x.2.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
            (j : ℝ) * η ≤ y ∧ y < ((j + 1 : ℕ) : ℝ) * η)
      let deg : Finset ℕ → ℤ → ℕ := fun R n => (R.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
      let siteW : ℤ → ℝ := fun n => (5 : ℝ) ^ deg Q n
      let uW : ℕ → ℝ := fun q => (4 : ℝ) ^ q.primeFactors.card
      let cent : ℕ → ℤ → ℝ := fun d n =>
        Finset.prod d.primeFactors (fun p => (if (p : ℤ) ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹)
      let disp : Bool × (ℕ × ℕ) → ℤ := fun s =>
        (if s.1 then 1 else -1) * (h : ℤ) * (s.2.2 : ℤ) * (s.2.1 : ℤ)
      let revWalk : List (Bool × (ℕ × ℕ)) → List (Bool × (ℕ × ℕ)) := fun w =>
        w.reverse.map (fun s => (!s.1, s.2))
      let fwdProhib : List (Bool × (ℕ × ℕ)) → Prop := fun w =>
        3 ≤ w.length ∧ w.length ≤ ⌊L ^ (1 / 10 : ℝ)⌋₊ ∧
        (∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(Nat.lt_of_succ_lt hi)).2.1 ≠ (w[i + 1]'hi).2.1) ∧
        (∀ p ∈ P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
          p ∣ w[i].2.1 → p ∣ w[k].2.1 → p ∣ w[j].2.1) ∧
        ∃ (first last : Bool × (ℕ × ℕ)), w.head? = some first ∧ w.getLast? = some last ∧
          ∃ p ∈ first.2.1.primeFactors, ¬p ∣ last.2.1 ∧
            ∃ a : ℕ, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ ((w.drop a).map disp).sum
      let rare : ℕ → ℤ → Prop := fun j n =>
        ∃ w : List (Bool × (ℕ × ℕ)), fwdProhib w ∧
          (∀ v : List (Bool × (ℕ × ℕ)), List.IsInfix v w → v.length < w.length →
            ¬fwdProhib v ∧ ¬fwdProhib (revWalk v)) ∧
          ∀ i : Fin w.length, w[i].2 ∈ binPairs j ∧
            ((w[i].2.1 * w[i].2.2 : ℕ) : ℤ) ∣ n + ((w.take i.val).map disp).sum
      let dens : ℕ → ℕ → ℤ → ℝ := fun j d n =>
        Finset.sum (Finset.univ : Finset ↥Q.powerset) (fun q =>
          let x := Real.log ((padProd q.val * d : ℕ) : ℝ)
          if (∀ p ∈ q.val, (p : ℤ) ∣ n) ∧ (j : ℝ) * η ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) * η
          then (4 : ℝ) ^ q.val.card / (5 : ℝ) ^ deg Q n else 0)
      let tKeep : ℕ → ℕ → ℤ → Prop := fun j d n =>
        (deg Q n : ℝ) ≤ 400 * Real.log L ∧ dens j d n ≤ K / L ∧ ¬rare j n
      (1 ≤ L ∧ Real.exp (L ^ A) ≤ X ∧ 1 ≤ h ∧ (h : ℝ) ≤ L ^ (1 / 100 : ℝ) ∧
        1 ≤ l ∧ (l : ℝ) ≤ Real.exp L ∧
        Q = (Nat.primesLE ⌊Real.exp L⌋₊).filter (fun p : ℕ => L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1) ∧
        (∀ p ∈ Q ∪ P, Nat.Coprime p (l * h)) ∧
        (∀ i i' : Fin J, i ≠ i' → Disjoint (bands i) (bands i')) ∧
        1 ≤ J ∧ (J : ℝ) ≤ Real.log L / (1200 * W) ∧
        (∀ i : Fin J, let mass := Finset.sum (bands i) (fun p => (p : ℝ)⁻¹); W ≤ mass ∧ mass ≤ 2 * W) ∧
        ∃ Y : Fin J → ℝ, (Finset.sum Finset.univ Y) < 2 * L ∧ ∀ i : Fin J, ∀ p ∈ bands i,
          Nat.Prime p ∧ p % 5 = 1 ∧ L ^ (199 / 200 : ℝ) ≤ Real.log (p : ℝ) ∧
          Real.log (p : ℝ) ≤ Y i ∧ Real.log (p : ℝ) ≤ L) →
      ∀ j ∈ bins,
        let k : ℕ := ⌊L⌋₊
        let N : ℕ := ⌊T j⌋₊
        let fwdEdge : ℕ → ↥(binPairs j) → Matrix (Fin M) (Fin M) ℂ := fun t e i i' =>
          let n : ℕ := t + i.val + 1
          let n' : ℕ := t + i'.val + 1
          let d : ℕ := e.val.1
          let q : ℕ := e.val.2
          if n' = n + h * q * d ∧ q ∣ n ∧ Int.ModEq (l : ℤ) (n : ℤ) (b * (q : ℤ) * (d : ℤ)) ∧
              tKeep j d (n : ℤ) ∧ tKeep j d (n' : ℤ) then
            ((L * uW q * cent d (n : ℤ) / Real.sqrt (siteW (n : ℤ) * siteW (n' : ℤ)) : ℝ) : ℂ)
          else 0
        let lbl : ↥(binPairs j) → ↥D := fun e =>
          ⟨e.val.1, (Finset.mem_product.mp (Finset.mem_filter.mp e.property).1).1⟩
        let nbStep : ↥D → Matrix (Fin M) (Fin M) ℂ → Matrix (↥D × Fin M) (↥D × Fin M) ℂ :=
          fun la edge a c => if a.1 ≠ c.1 ∧ c.1 = la then edge a.2 c.2 else 0
        let B : ℕ → ↥(binPairs j) ⊕ ↥(binPairs j) → Matrix (↥D × Fin M) (↥D × Fin M) ℂ := fun t =>
          Sum.elim (fun e => nbStep (lbl e) (fwdEdge t e))
            (fun e => nbStep (lbl e) (fwdEdge t e).conjTranspose)
        let wordOp : ℕ → (Fin k → ↥(binPairs j) ⊕ ↥(binPairs j)) →
            Matrix (↥D × Fin M) (↥D × Fin M) ℂ := fun t w =>
          (List.ofFn (fun r : Fin k => B t (w r))).prod
        Finset.sum (Finset.univ : Finset (↥D × Fin M)) (fun i =>
          Finset.sum (Finset.univ : Finset (↥D × Fin M)) (fun i' =>
            Finset.sum (Finset.univ : Finset (Fin k → ↥(binPairs j) ⊕ ↥(binPairs j))) (fun w =>
              Finset.sum (Finset.univ : Finset (Fin k → ↥(binPairs j) ⊕ ↥(binPairs j))) (fun v =>
                ‖Finset.sum (Finset.range N) (fun t =>
                  (((N : ℝ)⁻¹ : ℝ) : ℂ) * (wordOp t w i i' * star (wordOp t v i i')))‖)))) ≤
          (K * (C₂ * Real.sqrt W) ^ J) ^ (2 * k))
      Filter.atTop

/-- Exact statement of `L-erdos-eps-oai007-deleted-envelope`. -/
def CommunityOAI007DeletedEnvelopeStmt : Prop :=
  letI := Classical.propDecidable;
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ Ccut : ℝ, 0 < Ccut ∧
    ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A → ∀ W : ℝ, 10 ≤ W →
    Filter.Eventually (fun L : ℝ =>
      ∀ (X : ℝ) (J : ℕ) (bands : Fin J → Finset ℕ) (Q : Finset ℕ) (h l : ℕ) (b : ℤ),
      let P : Finset ℕ := Finset.univ.biUnion bands
      let D : Finset ℕ := (Finset.univ : Finset ((i : Fin J) → bands i)).image
        (fun t => Finset.prod Finset.univ (fun i => (t i : ℕ)))
      let η : ℝ := Real.exp (-(J : ℝ))
      let K : ℝ := Real.exp (4 * (J : ℝ))
      let V : ℝ := Finset.prod Finset.univ (fun i : Fin J => Finset.sum (bands i) (fun p => (p : ℝ)⁻¹))
      let S : ℝ := Finset.prod Q (fun p => 1 + 4 / (p : ℝ))
      let bins : Finset ℕ := Finset.Icc 0 ⌊100 * L / η⌋₊
      let T : ℕ → ℝ := fun j => X * Real.exp ((j : ℝ) * η)
      let padProd : Finset ℕ → ℕ := fun q => Finset.prod q (fun p => p)
      let binPairs : ℕ → Finset (ℕ × ℕ) := fun j =>
        (D ×ˢ (Q.powerset.image padProd)).filter (fun x =>
          let y := Real.log ((x.1 * x.2 : ℕ) : ℝ)
          (x.2.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
            (j : ℝ) * η ≤ y ∧ y < ((j + 1 : ℕ) : ℝ) * η)
      let deg : Finset ℕ → ℤ → ℕ := fun R n => (R.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
      let uW : ℕ → ℝ := fun q => (4 : ℝ) ^ q.primeFactors.card
      let env : ℕ → ℤ → ℝ := fun d n =>
        Finset.prod d.primeFactors (fun p => (if (p : ℤ) ∣ n then (1 : ℝ) else 0) + (p : ℝ)⁻¹)
      let disp : Bool × (ℕ × ℕ) → ℤ := fun s =>
        (if s.1 then 1 else -1) * (h : ℤ) * (s.2.2 : ℤ) * (s.2.1 : ℤ)
      let revWalk : List (Bool × (ℕ × ℕ)) → List (Bool × (ℕ × ℕ)) := fun w =>
        w.reverse.map (fun s => (!s.1, s.2))
      let fwdProhib : List (Bool × (ℕ × ℕ)) → Prop := fun w =>
        3 ≤ w.length ∧ w.length ≤ ⌊L ^ (1 / 10 : ℝ)⌋₊ ∧
        (∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(Nat.lt_of_succ_lt hi)).2.1 ≠ (w[i + 1]'hi).2.1) ∧
        (∀ p ∈ P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
          p ∣ w[i].2.1 → p ∣ w[k].2.1 → p ∣ w[j].2.1) ∧
        ∃ (first last : Bool × (ℕ × ℕ)), w.head? = some first ∧ w.getLast? = some last ∧
          ∃ p ∈ first.2.1.primeFactors, ¬p ∣ last.2.1 ∧
            ∃ a : ℕ, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ ((w.drop a).map disp).sum
      let rare : ℕ → ℤ → Prop := fun j n =>
        ∃ w : List (Bool × (ℕ × ℕ)), fwdProhib w ∧
          (∀ v : List (Bool × (ℕ × ℕ)), List.IsInfix v w → v.length < w.length →
            ¬fwdProhib v ∧ ¬fwdProhib (revWalk v)) ∧
          ∀ i : Fin w.length, w[i].2 ∈ binPairs j ∧
            ((w[i].2.1 * w[i].2.2 : ℕ) : ℤ) ∣ n + ((w.take i.val).map disp).sum
      let dens : ℕ → ℕ → ℤ → ℝ := fun j d n =>
        Finset.sum (Finset.univ : Finset ↥Q.powerset) (fun q =>
          let x := Real.log ((padProd q.val * d : ℕ) : ℝ)
          if (∀ p ∈ q.val, (p : ℤ) ∣ n) ∧ (j : ℝ) * η ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) * η
          then (4 : ℝ) ^ q.val.card / (5 : ℝ) ^ deg Q n else 0)
      let keep : ℕ → ℕ → ℤ → Prop := fun j d n =>
        ((deg Q n : ℝ) ≤ 400 * Real.log L ∧ dens j d n ≤ K / L ∧ ¬rare j n) ∧
          (deg P n : ℝ) ≤ 6 * W * (J : ℝ)
      (1 ≤ L ∧ Real.exp (L ^ A) ≤ X ∧ 1 ≤ h ∧ (h : ℝ) ≤ L ^ (1 / 100 : ℝ) ∧
        1 ≤ l ∧ (l : ℝ) ≤ Real.exp L ∧
        Q = (Nat.primesLE ⌊Real.exp L⌋₊).filter (fun p : ℕ => L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1) ∧
        (∀ p ∈ Q ∪ P, Nat.Coprime p (l * h)) ∧
        (∀ i i' : Fin J, i ≠ i' → Disjoint (bands i) (bands i')) ∧
        1 ≤ J ∧ (J : ℝ) ≤ Real.log L / (1200 * W) ∧
        (∀ i : Fin J, let mass := Finset.sum (bands i) (fun p => (p : ℝ)⁻¹); W ≤ mass ∧ mass ≤ 2 * W) ∧
        ∃ Y : Fin J → ℝ, (Finset.sum Finset.univ Y) < 2 * L ∧ ∀ i : Fin J, ∀ p ∈ bands i,
          Nat.Prime p ∧ p % 5 = 1 ∧ L ^ (199 / 200 : ℝ) ≤ Real.log (p : ℝ) ∧
          Real.log (p : ℝ) ≤ Y i ∧ Real.log (p : ℝ) ≤ L) →
      (Finset.sum bins (fun j =>
        (T j)⁻¹ * Finset.sum (Finset.Icc 1 ⌊T j⌋₊) (fun n =>
          Finset.sum (binPairs j) (fun e =>
            if e.2 ∣ n ∧ ¬(keep j e.1 (n : ℤ) ∧ keep j e.1 ((n + h * e.2 * e.1 : ℕ) : ℤ))
            then uW e.2 * env e.1 (n : ℤ) else 0)))) ≤
        Ccut * S * V * (2 ^ J * (K⁻¹ + L ^ (-100 : ℝ) + Real.exp (-2 * W * (J : ℝ))) +
          Real.exp (-(L ^ (9 / 10 : ℝ)))))
      Filter.atTop

/-- Exact statement of `L-erdos-eps-oai007-truncated-site-weight`. -/
def CommunityOAI007TruncatedSiteWeightStmt : Prop :=
  letI := Classical.propDecidable;
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A →
    Filter.Eventually (fun L : ℝ =>
      let Q : Finset ℕ := (Nat.primesLE ⌊Real.exp L⌋₊).filter
        (fun p : ℕ => L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1)
      let S : ℝ := Finset.prod Q (fun p : ℕ => 1 + 4 / (p : ℝ))
      ∀ (N a : ℕ), Real.exp (L ^ A) - 1 ≤ (N : ℝ) →
        (Finset.sum (Finset.range N) (fun t : ℕ =>
          let deg : ℕ := (Q.filter (fun p : ℕ => (p : ℤ) ∣ ((t + a + 1 : ℕ) : ℤ))).card
          if (deg : ℝ) ≤ 400 * Real.log L then (5 : ℝ) ^ deg else 0)) ≤ 2 * (N : ℝ) * S)
      Filter.atTop

end
end AllScalesEPSElliott.Community
