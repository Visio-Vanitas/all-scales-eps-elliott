import Conjectures.Erdos.EpsOai007WordwiseTrace.TraceBound

section

open Finset
open scoped Classical

private theorem equalConditional {α : Type*} {p q : Prop} {ip : Decidable p} {iq : Decidable q}
    {a b c d : α} (h : p ↔ q) (hp : p → a = c) (hn : ¬p → b = d) :
    @ite α p ip a b = @ite α q iq c d := by
  by_cases h₁ : p
  · simp only [ite_eq_left h₁, ite_eq_left (h.mp h₁), hp h₁]
  · simp only [ite_eq_right h₁, ite_eq_right (mt h.mpr h₁), hn h₁]

private def finsetEquiv {α : Type*} {s t : Finset α} (h : s = t) : ↥s ≃ ↥t :=
  Equiv.subtypeEquivRight (fun x => by rw [h])

private theorem reindexWordProduct {V V' : Type*}
    {fV : Fintype V} {fV' : Fintype V'}
    {mV : Mul (Matrix V V ℂ)} {oV : One (Matrix V V ℂ)}
    {mV' : Mul (Matrix V' V' ℂ)} {oV' : One (Matrix V' V' ℂ)}
    (e : V ≃ V')
    (hm : ∀ A B i j, (@Mul.mul _ mV A B) i j = ∑ x ∈ @Finset.univ V fV, A i x * B x j)
    (hm' : ∀ A B i j, (@Mul.mul _ mV' A B) i j = ∑ x ∈ @Finset.univ V' fV', A i x * B x j)
    (ho : ∀ i j, (i = j → (@One.one _ oV) i j = 1) ∧ (i ≠ j → (@One.one _ oV) i j = 0))
    (ho' : ∀ i j, (i = j → (@One.one _ oV') i j = 1) ∧ (i ≠ j → (@One.one _ oV') i j = 0))
    {k : ℕ} (f : Fin k → Matrix V V ℂ) (g : Fin k → Matrix V' V' ℂ)
    (h : ∀ r i j, f r i j = g r (e i) (e j)) (i j : V) :
    (@List.prod _ mV oV (List.ofFn f)) i j = (@List.prod _ mV' oV' (List.ofFn g)) (e i) (e j) := by
  induction k generalizing i j with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    by_cases a : i = j
    · exact ((ho i j).1 a).trans ((ho' (e i) (e j)).1 (congrArg e a)).symm
    · exact ((ho i j).2 a).trans ((ho' (e i) (e j)).2 (fun h => a (e.injective h))).symm
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    refine Eq.trans (hm _ _ i j) (Eq.trans ?_ (hm' _ _ (e i) (e j)).symm)
    refine Finset.sum_equiv e (fun _ => by simp) fun a _ => ?_
    rw [h 0 i a, ih (fun r => f r.succ) (fun r => g r.succ) (fun r => h r.succ) a j]

local instance {α : Type*} {n : ℕ} : GetElem (List α) (Fin n) α (fun w _ => n = w.length) where
  getElem w i h := w[i.val]'(h ▸ i.isLt)

open EpsOai007Trace in
set_option maxHeartbeats 1500000 in
theorem Conjectures.Erdos.EpsOai007WordwiseTrace : (letI := Classical.propDecidable;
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
    Filter.atTop) := by
  obtain ⟨C, hC, hbound⟩ := Graph.eventually_bound
  refine ⟨(C : ℝ), by exact_mod_cast (show 0 < C by omega),
    4 * Real.exp 150, by positivity, ?_⟩
  intro A _ hA W hW
  filter_upwards [hbound A W (by linarith) hW] with L hL
  intro X J bands Q h l b P D η K bins T M padProd' binPairs deg siteW uW cent disp revWalk
    fwdProhib rare dens tKeep hData j hj k N fwdEdge lbl nbStep B wordOp
  rcases hData with ⟨hL1, hX, hh1, hhU, hl1, hlU, hQ, hcop, hDisj, hJ1, hJU, hMass, hBand⟩
  let G : EpsOai007Trace.Graph := ⟨L, X, J, bands, Q, h, l, b⟩
  have hP : P = G.P := by
    ext p
    simp only [P, Graph.P, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rfl
  have hG : G.Admissible A W := by
    refine ⟨hL1, hX, hh1, hhU, hl1, hlU, ?_, ?_, hDisj, hJ1, hJU, hMass, hBand⟩
    · change Q = _
      ext p
      calc
        p ∈ Q ↔ _ := by rw [hQ]
        _ ↔ _ := by simp only [Finset.mem_filter]; rfl
    · intro p hp
      apply hcop p
      simpa only [hP, Finset.mem_union] using hp
  have hD : D = G.D := by
    ext d
    simp only [D, Graph.D, Graph.tupleProd, Finset.mem_image, Finset.mem_univ, true_and]
    rfl
  have hPads : @Finset.image (Finset ℕ) ℕ (fun a b => Classical.propDecidable (a = b))
      padProd' Q.powerset = G.paddings := by
    ext q
    simp only [Graph.paddings, padProd', EpsOai007Trace.padProd, Finset.mem_image]
    rfl
  have hPairs (j' : ℕ) : binPairs j' = G.binPairs j' := by
    ext x
    have hm : x ∈ G.binPairs j' ↔ x ∈ G.D ×ˢ G.paddings ∧
        (x.2.primeFactors.card : ℝ) ≤ 100 * Real.log G.L ∧ G.eligible j' x.1 x.2 := by
      unfold Graph.binPairs
      exact Finset.mem_filter
    constructor <;> intro hx
    · obtain ⟨hm₀, hp⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hx
      obtain ⟨hd, hq⟩ := Finset.mem_product.mp hm₀
      exact hm.mpr ⟨Finset.mem_product.mpr ⟨hD ▸ hd, hPads ▸ hq⟩, hp⟩
    · obtain ⟨hm₀, hp⟩ := hm.mp hx
      obtain ⟨hd, hq⟩ := Finset.mem_product.mp hm₀
      exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
        ⟨Finset.mem_product.mpr ⟨hD.symm ▸ hd, hPads.symm ▸ hq⟩, hp⟩
  have hDeg (R : Finset ℕ) (n : ℤ) : deg R n = EpsOai007Trace.degree R n := by
    dsimp only [deg, EpsOai007Trace.degree]
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter]
  have hCent (d : ℕ) (n : ℤ) : cent d n = EpsOai007Trace.centered d n := by
    dsimp only [cent, EpsOai007Trace.centered]
    apply Finset.prod_congr rfl
    intro p _
    congr 1
    exact equalConditional Iff.rfl (fun _ => rfl) (fun _ => rfl)
  have hDisp : disp = G.displacement := by
    funext s
    dsimp only [disp, Graph.displacement, G]
    congr 3
    exact equalConditional Iff.rfl (fun _ => rfl) (fun _ => rfl)
  have hProhib (w : List EpsOai007Trace.Step) : fwdProhib w ↔ G.forwardProhibited w := by
    dsimp only [fwdProhib, Graph.forwardProhibited, G]
    simp only [hP, hDisp]
    rfl
  have hRare (j' : ℕ) (n : ℤ) : rare j' n ↔ G.rare j' n := by
    dsimp only [rare, Graph.rare, revWalk, Graph.reverseWalk]
    simp only [hProhib, hPairs, hDisp]
    rfl
  have hDens (j' d : ℕ) (n : ℤ) : dens j' d n = G.density j' d n := by
    dsimp only [dens, Graph.density, Graph.η, η, padProd', EpsOai007Trace.padProd, G]
    refine Finset.sum_congr (by ext q; simp only [Finset.mem_univ]) fun q _ => ?_
    rw [hDeg]
    exact equalConditional Iff.rfl (fun _ => rfl) (fun _ => rfl)
  have hKeep (j' d : ℕ) (n : ℤ) : tKeep j' d n ↔ G.keep j' d n := by
    dsimp only [tKeep, Graph.keep]
    simp only [hDeg, hDens, hRare]
    rfl
  let ep := finsetEquiv (hPairs j)
  let es : (↥D × Fin M) ≃ G.State := Equiv.prodCongr (finsetEquiv hD) (Equiv.refl _)
  let el := Equiv.sumCongr ep ep
  have hEdge (t : ℕ) (a : ↥(binPairs j)) (i i' : Fin M) :
      fwdEdge t a i i' = G.forwardEdge j t (ep a) i i' := by
    dsimp only [fwdEdge, Graph.forwardEdge, ep, finsetEquiv, Equiv.subtypeEquivRight_apply]
    refine equalConditional ?_ (fun _ => ?_) (fun _ => rfl)
    · simp only [hKeep]; rfl
    · simp only [hCent, Graph.siteWeight, siteW, hDeg]; rfl
  have hGate (a : ↥(binPairs j)) (x y : ↥D × Fin M) :
      (x.1 ≠ y.1 ∧ y.1 = lbl a) ↔ ((es x).1 ≠ (es y).1 ∧ (es y).1 = G.label (ep a)) := by
    simp only [es, Subtype.ext_iff, ne_eq,
      ep, finsetEquiv, Equiv.subtypeEquivRight_apply, Graph.label, lbl]
    rfl
  have hB (t : ℕ) (a : ↥(binPairs j) ⊕ ↥(binPairs j)) (x y : ↥D × Fin M) :
      B t a x y = G.letterMatrix j t (el a) (es x) (es y) := by
    cases a with
    | inl a =>
      dsimp only [B, nbStep, Graph.letterMatrix, Graph.nonbacktrackingStep, el,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
      exact equalConditional (hGate a x y) (fun _ => hEdge t a x.2 y.2) (fun _ => rfl)
    | inr a =>
      dsimp only [B, nbStep, Graph.letterMatrix, Graph.nonbacktrackingStep, el,
        Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, Matrix.conjTranspose_apply]
      exact equalConditional (hGate a x y) (fun _ => congrArg star (hEdge t a y.2 x.2)) (fun _ => rfl)
  let ew := Equiv.arrowCongr (Equiv.refl (Fin k)) el
  have hw (t : ℕ) (w : Fin k → ↥(binPairs j) ⊕ ↥(binPairs j)) (i i' : ↥D × Fin M) :
      wordOp t w i i' = G.wordOperator j t (ew w) (es i) (es i') := by
    dsimp only [wordOp, Graph.wordOperator]
    refine reindexWordProduct es (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ?_ ?_ _ _ (fun r x y => hB t (w r) x y) i i'
    · intro a c
      exact ⟨fun h => by subst h; exact ite_eq_left rfl, fun h => ite_eq_right h⟩
    · intro a c
      exact ⟨fun h => by subst h; exact ite_eq_left rfl, fun h => ite_eq_right h⟩
  refine le_trans (le_of_eq ?_) (hL G rfl hG j hj)
  unfold Graph.moment
  dsimp only
  refine Finset.sum_equiv es (fun _ => by simp) fun i _ => ?_
  refine Finset.sum_equiv es (fun _ => by simp) fun i' _ => ?_
  refine Finset.sum_equiv ew (fun _ => by simp) fun w _ => ?_
  refine Finset.sum_equiv ew (fun _ => by simp) fun v _ => ?_
  apply congrArg (fun z : ℂ => ‖z‖)
  apply Finset.sum_congr rfl
  intro t _
  rw [hw t w i i', hw t v i i']
  have hN : N = ⌊G.T j⌋₊ := rfl
  simp only [Complex.ofReal_inv, hN]

end
