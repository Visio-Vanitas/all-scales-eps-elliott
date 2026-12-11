import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic
import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P002

section U6_0
namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337

instance goldbachSieveRootFintype (u d : ℕ) [NeZero d] :
    Fintype (GoldbachSieveRoot u d) :=
  inferInstanceAs (Fintype {x : ZMod d // x * ((u : ZMod d) - x) = 0})

instance goldbachSieveRootNonempty (u d : ℕ) : Nonempty (GoldbachSieveRoot u d) :=
  ⟨⟨0, by simp⟩⟩

def goldbachSieveRootLCMEmbedding (u a b : ℕ) :
    GoldbachSieveRoot u (a.lcm b) ↪
      GoldbachSieveRoot u a × GoldbachSieveRoot u b := by
  let e : ZMod (a.lcm b) →+* ZMod a × ZMod b :=
    ZMod.castHom (dvd_refl (a.lcm b)) _
  have einj : Function.Injective e := ZMod.castHom_injective _
  have he (x : GoldbachSieveRoot u (a.lcm b)) :
      (e x.val).1 * ((u : ZMod a) - (e x.val).1) = 0 ∧
        (e x.val).2 * ((u : ZMod b) - (e x.val).2) = 0 := by
    have h := congrArg e x.property
    simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.mul_def,
      Prod.sub_def, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast,
      Prod.fst_zero, Prod.snd_zero] using h
  refine ⟨fun x => (⟨(e x.val).1, (he x).1⟩, ⟨(e x.val).2, (he x).2⟩), ?_⟩
  intro x y hxy
  apply Subtype.ext
  apply einj
  apply Prod.ext
  · exact congrArg (fun z : GoldbachSieveRoot u a × GoldbachSieveRoot u b => z.1.val) hxy
  · exact congrArg (fun z : GoldbachSieveRoot u a × GoldbachSieveRoot u b => z.2.val) hxy

theorem goldbachSieveRootCount_lcm_le (u a b : ℕ) [NeZero a] [NeZero b] :
    goldbachSieveRootCount u (a.lcm b) ≤
      goldbachSieveRootCount u a * goldbachSieveRootCount u b := by
  unfold goldbachSieveRootCount
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective (goldbachSieveRootLCMEmbedding u a b)
    (goldbachSieveRootLCMEmbedding u a b).injective

theorem goldbachSieveRootCount_pos (u d : ℕ) [NeZero d] :
    0 < goldbachSieveRootCount u d := by
  exact Nat.card_pos

theorem goldbachSieveRootCount_le (u d : ℕ) [NeZero d] :
    goldbachSieveRootCount u d ≤ d := by
  calc
    goldbachSieveRootCount u d ≤ Nat.card (ZMod d) :=
      Nat.card_le_card_of_injective (fun x : GoldbachSieveRoot u d => x.val)
        Subtype.val_injective
    _ = d := Nat.card_zmod d

theorem goldbachSieveRootCount_eq_two_pow (u d : ℕ) (hd : Squarefree d) :
    goldbachSieveRootCount u d =
      2 ^ (d.primeFactors.filter (fun p => ¬p ∣ u)).card := by
  rw [goldbachSieveRootCount_squarefree u d hd]
  have hf : (∏ p ∈ d.primeFactors, if p ∣ u then 1 else 2) =
      ∏ p ∈ d.primeFactors.filter (fun p => ¬p ∣ u), (2 : ℕ) := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    split_ifs <;> simp_all
  rw [hf, Finset.prod_const]

theorem goldbachSieveRootCount_le_two_pow (u d : ℕ) (hd : Squarefree d) :
    goldbachSieveRootCount u d ≤ 2 ^ d.primeFactors.card := by
  rw [goldbachSieveRootCount_eq_two_pow u d hd]
  exact Nat.pow_le_pow_right (by omega) (Finset.card_filter_le _ _)

end Problem337

end

end OAI
end U6_0

section U6_1
namespace OAI
noncomputable section

namespace Problem337

theorem periodic_count_mul {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (q : ℕ) :
    Nat.count p (q * d) = q * Nat.count p d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.count_add']
    have hshift : (fun k => p (k + d)) = p := by
      funext k
      exact hp k
    simp only [hshift, ih]
    ring

theorem periodic_count_div_mod {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (N : ℕ) :
    Nat.count p N = (N / d) * Nat.count p d + Nat.count p (N % d) := by
  conv_lhs => rw [← Nat.mod_add_div N d]
  rw [Nat.count_add']
  have hshift : (fun k => p (k + d * (N / d))) = p := by
    funext k
    simpa [Nat.mul_comm] using hp.nsmul (N / d) k
  simp only [hshift]
  rw [Nat.mul_comm d, periodic_count_mul hp]
  omega

theorem periodic_count_discrepancy {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) (N : ℕ) :
    |(Nat.count p N : ℝ) - (N : ℝ) * Nat.count p d / d| ≤ Nat.count p d := by
  have hcount := periodic_count_div_mod hp N
  have hrem := Nat.count_monotone p (Nat.mod_lt N hd).le
  have hdiv := Nat.mod_add_div N d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hremR : (Nat.count p (N % d) : ℝ) ≤ Nat.count p d := by exact_mod_cast hrem
  have hmodR : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have hdivR : ((N % d : ℕ) : ℝ) + (d : ℝ) * (N / d : ℕ) = N := by exact_mod_cast hdiv
  have hcountR : (Nat.count p N : ℝ) =
      (N / d : ℕ) * (Nat.count p d : ℝ) + Nat.count p (N % d) := by exact_mod_cast hcount
  have hnonneg : (0 : ℝ) ≤ Nat.count p d := by positivity
  have hterm0 : 0 ≤ ((N % d : ℕ) : ℝ) * Nat.count p d / d := by positivity
  have hterm : ((N % d : ℕ) : ℝ) * Nat.count p d / d ≤ Nat.count p d := by
    apply (div_le_iff₀ hdR).2
    nlinarith [mul_le_mul_of_nonneg_right hmodR hnonneg]
  have heq : (Nat.count p N : ℝ) - (N : ℝ) * Nat.count p d / d =
      Nat.count p (N % d) - ((N % d : ℕ) : ℝ) * Nat.count p d / d := by
    rw [hcountR, ← hdivR]
    field_simp
    ring
  rw [heq, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ Nat.count p (N % d) by positivity]

theorem periodic_count_shift_period {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (a : ℕ) :
    Nat.count (fun n => p (a + n)) d = Nat.count p d := by
  have h₁ := Nat.count_add p a d
  have h₂ := Nat.count_add' p a d
  have hshift : (fun n => p (n + d)) = p := funext hp
  simp only [hshift] at h₂
  omega

theorem filter_Ico_card_eq_count_shift (p : ℕ → Prop) [DecidablePred p]
    (a N : ℕ) :
    ((Finset.Ico a (a + N)).filter p).card =
      Nat.count (fun n => p (a + n)) N := by
  rw [Nat.count_eq_card_filter_range, ← Nat.Ico_zero_eq_range]
  have hmap := Finset.map_add_left_Ico 0 N a
  rw [Nat.add_zero] at hmap
  rw [← hmap, Finset.filter_map, Finset.card_map]
  rfl

theorem periodic_Ico_count_discrepancy {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) (a N : ℕ) :
    |(((Finset.Ico a (a + N)).filter p).card : ℝ) -
      (N : ℝ) * Nat.count p d / d| ≤ Nat.count p d := by
  have hshift : Function.Periodic (fun n => p (a + n)) d := by
    intro n
    simpa only [Nat.add_assoc] using hp (a + n)
  have h := periodic_count_discrepancy hd hshift N
  rw [periodic_count_shift_period hp a] at h
  simpa only [filter_Ico_card_eq_count_shift] using h

theorem zmod_predicate_period_count (d : ℕ) [NeZero d]
    (P : ZMod d → Prop) [DecidablePred P] :
    Nat.count (fun n : ℕ => P (n : ZMod d)) d =
      (Finset.univ.filter P).card := by
  classical
  simpa [Nat.count_eq_card_filter_range, Nat.div_self (NeZero.pos d)] using
    (card_range_zmod_mem d (Finset.univ.filter P))

theorem zmod_predicate_Ico_discrepancy (d : ℕ) [NeZero d]
    (P : ZMod d → Prop) [DecidablePred P] (a N : ℕ) :
    |(((Finset.Ico a (a + N)).filter (fun n : ℕ => P (n : ZMod d))).card : ℝ) -
      (N : ℝ) * (Finset.univ.filter P).card / d| ≤ (Finset.univ.filter P).card := by
  have hp : Function.Periodic (fun n : ℕ => P (n : ZMod d)) d := by
    intro n
    simp
  have h := periodic_Ico_count_discrepancy (NeZero.pos d) hp a N
  simpa only [zmod_predicate_period_count d P] using h

end Problem337

end

end OAI
end U6_1

section U6_2
namespace OAI
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset

namespace Problem337.SelbergOptimal

theorem sum_coprime_divisors {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t) := by
  rw [hab.divisors_mul]
  simp only [sum_map]
  exact (sum_attach (a.divisors ×ˢ b.divisors)
    (fun p : ℕ × ℕ => f (p.1 * p.2))).trans (sum_product _ _ _)

theorem coprime_complement (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    d.Coprime (s.prodPrimes / d) := by
  apply Nat.coprime_of_squarefree_mul
  simpa only [Nat.mul_div_cancel' hd] using s.prodPrimes_squarefree

theorem normalizer_decompose (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    normalizer s z =
      ∑ e ∈ d.divisors, ∑ t ∈ (s.prodPrimes / d).divisors,
        if e * t ≤ z then s.selbergTerms e * s.selbergTerms t else 0 := by
  have hcop := coprime_complement s hd
  unfold normalizer
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  rw [sum_coprime_divisors hcop]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro t ht
  rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he) |>.coprime_dvd_right
      (Nat.dvd_of_mem_divisors ht))]

theorem sum_selbergTerms_divisors (s : BoundingSieve) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ e ∈ d.divisors, s.selbergTerms e) = s.selbergTerms d / s.nu d := by
  have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
  rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd] at h
  simpa only [div_eq_mul_inv] using h

theorem truncated_complement_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if d * t ≤ z then s.selbergTerms t else 0) ≤ normalizer s z := by
  rw [← sum_selbergTerms_divisors s hd, sum_mul,
    normalizer_decompose s z hd]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have heP := (Nat.dvd_of_mem_divisors he).trans hd
  have htP := (Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd hd)
  have he0 := (s.selbergTerms_pos heP).le
  have ht0 := (s.selbergTerms_pos htP).le
  by_cases hdt : d * t ≤ z
  · have het : e * t ≤ z :=
      (Nat.mul_le_mul_right t (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd))
        (Nat.dvd_of_mem_divisors he))).trans hdt
    simp only [ite_eq_left hdt, ite_eq_left het, le_refl]
  · simp only [ite_eq_right hdt, mul_zero]
    split_ifs <;> positivity

theorem truncated_div_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0) ≤ normalizer s z := by
  have hd0 : 0 < d :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  simpa only [Nat.le_div_iff_mul_le hd0, Nat.mul_comm] using
    truncated_complement_sum_le_normalizer s z hd

theorem abs_normalized_complement_le_one (s : BoundingSieve) {z : ℕ}
    (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    |(μ d : ℝ) * (s.selbergTerms d / s.nu d) /
        normalizer s z *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0)| ≤ 1 := by
  have hG := normalizer_pos s hz
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  have hg := s.selbergTerms_pos hd
  have hsum : 0 ≤ ∑ t ∈ (s.prodPrimes / d).divisors,
      if t ≤ z / d then s.selbergTerms t else 0 := by
    apply sum_nonneg
    intro t ht
    split_ifs
    · exact (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors ht).trans
        (Nat.div_dvd_of_dvd hd))).le
    · exact le_rfl
  have hmu : |(μ d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.squarefree_of_dvd_prodPrimes hd)
  rw [abs_mul, abs_div, abs_mul, hmu, one_mul,
    abs_of_pos (div_pos hg hnu), abs_of_pos hG, abs_of_nonneg hsum]
  rw [div_mul_eq_mul_div, div_le_one hG]
  exact truncated_div_sum_le_normalizer s z hd

end Problem337.SelbergOptimal

end

end OAI
end U6_2

section U6_3
namespace OAI

namespace J970

section

open Filter
open scoped Topology
namespace ErdosImplicitCurvature

theorem graph_zero_near (Q : Bivariate) (f : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hcurve : ∀ t ∈ I, peval Q t (f t) = 0) {x : ℝ} (hx : x ∈ I) :
    (fun t => peval Q t (f t)) =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [hI.mem_nhds hx] with t ht
  exact hcurve t ht

theorem implicit_first_equation (Q : Bivariate) (f : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hf : DifferentiableOn ℝ f I)
    (hcurve : ∀ t ∈ I, peval Q t (f t) = 0) {x : ℝ} (hx : x ∈ I) :
    peval (partialX Q) x (f x)+peval (partialY Q) x (f x)*deriv f x = 0 := by
  have hd := hasDerivAt_peval_graph Q f (deriv f x) x
    (hf.differentiableAt (hI.mem_nhds hx)).hasDerivAt
  have hz := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (graph_zero_near Q f hI hcurve hx)
  exact hd.unique hz

theorem implicit_first_derivative (Q : Bivariate) (f : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hf : DifferentiableOn ℝ f I)
    (hcurve : ∀ t ∈ I, peval Q t (f t) = 0) {x : ℝ} (hx : x ∈ I)
    (hQy : peval (partialY Q) x (f x) ≠ 0) :
    deriv f x = -peval (partialX Q) x (f x)/peval (partialY Q) x (f x) := by
  apply (eq_div_iff hQy).mpr
  have h := implicit_first_equation Q f hI hf hcurve hx
  nlinarith only [h]

theorem implicit_second_equation (Q : Bivariate) (f : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I)
    (hcurve : ∀ t ∈ I, peval Q t (f t) = 0) {x : ℝ} (hx : x ∈ I) :
    peval (partialX (partialX Q)) x (f x) +
      2*peval (partialX (partialY Q)) x (f x)*deriv f x +
      peval (partialY (partialY Q)) x (f x)*(deriv f x)^2 +
      peval (partialY Q) x (f x)*deriv (deriv f) x = 0 := by
  have hf1 : DifferentiableOn ℝ f I := hf.differentiableOn (by norm_num)
  have hdf : ContDiffOn ℝ 1 (deriv f) I := hf.deriv_of_isOpen hI (by norm_num)
  have hd1 := (hf1.differentiableAt (hI.mem_nhds hx)).hasDerivAt
  have hd2 := ((hdf.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hx)).hasDerivAt
  have hPx := hasDerivAt_peval_graph (partialX Q) f (deriv f x) x hd1
  have hPy := hasDerivAt_peval_graph (partialY Q) f (deriv f x) x hd1
  have hactual := hPx.add (hPy.mul hd2)
  have he : (fun t => peval (partialX Q) t (f t)+peval (partialY Q) t (f t)*deriv f t)
      =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hI.mem_nhds hx] with t ht
    exact implicit_first_equation Q f hI hf1 hcurve ht
  have hz := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
  have h := hactual.unique hz
  rw [mixed_partials Q] at h
  linear_combination h

end ErdosImplicitCurvature

end

end J970

end OAI
end U6_3

section U6_4
namespace OAI

namespace J970

section

namespace ErdosInverseHits

theorem modEq_prime_product_iff (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (n b : ℕ) :
    Nat.ModEq (∏ p ∈ P,p) n b ↔ ∀ p ∈ P,Nat.ModEq p n b := by
  classical
  revert hP
  induction P using Finset.induction_on with
  | empty => intro _;simp [Nat.modEq_one]
  | @insert p P hp ih =>
    intro hP
    have hprime := hP p (Finset.mem_insert_self _ _)
    have hrest : ∀ q ∈ P,q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hco : p.Coprime (∏ q ∈ P,q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hprime (hrest q hq)).mpr (by intro heq;exact hp (heq ▸ hq))
    rw [Finset.prod_insert hp,← Nat.modEq_and_modEq_iff_modEq_mul hco,ih hrest]
    simp only [Finset.forall_mem_insert]

theorem exists_prime_hit_representative (q : ℕ) (hq : Squarefree q) (a : ℕ → ℕ) :
    ∃ b : ℕ,1 ≤ b ∧ b ≤ q ∧ ∀ n : ℕ,
      (∀ p ∈ q.primeFactors,n % p = a p % p) ↔ Nat.ModEq q n b := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have hnz : ∀ p ∈ q.primeFactors,(id p : ℕ) ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpair : Set.Pairwise (q.primeFactors : Set ℕ) (fun p r => Nat.Coprime (id p) (id r)) := by
    intro p hp r hr hpr
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hr)).mpr hpr
  let c := Nat.chineseRemainderOfFinset a id q.primeFactors hnz hpair
  have hcq : c.val < q := by
    have hh := Nat.chineseRemainderOfFinset_lt_prod a id hnz hpair
    simpa only [id_eq,Nat.prod_primeFactors_of_squarefree hq] using hh
  have hbp : ∃ b : ℕ,1 ≤ b ∧ b ≤ q ∧ ∀ p ∈ q.primeFactors,Nat.ModEq p b (a p) := by
    by_cases hc : c.val = 0
    · refine ⟨q,hq0,le_rfl,?_⟩
      intro p hp
      have hd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
      have ht := c.property p hp
      change Nat.ModEq p c.val (a p) at ht
      rw [hc] at ht
      exact hd.modEq_zero_nat.trans ht
    · exact ⟨c.val,by omega,hcq.le,c.property⟩
  obtain ⟨b,hb1,hbq,hbp⟩ := hbp
  refine ⟨b,hb1,hbq,?_⟩
  intro n
  have hprod := modEq_prime_product_iff q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) n b
  rw [Nat.prod_primeFactors_of_squarefree hq] at hprod
  rw [hprod]
  constructor
  · intro hn p hp
    exact (show Nat.ModEq p n (a p) from hn p hp).trans (hbp p hp).symm
  · intro hn p hp
    exact (hn p hp).trans (hbp p hp)

noncomputable def primeHitRepresentative (q : ℕ) (hq : Squarefree q) (a : ℕ → ℕ) : ℕ :=
  (exists_prime_hit_representative q hq a).choose

theorem primeHitRepresentative_spec (q : ℕ) (hq : Squarefree q) (a : ℕ → ℕ) :
    1 ≤ primeHitRepresentative q hq a ∧ primeHitRepresentative q hq a ≤ q ∧
      ∀ n : ℕ,(∀ p ∈ q.primeFactors,n % p = a p % p) ↔ Nat.ModEq q n (primeHitRepresentative q hq a) :=
  (exists_prime_hit_representative q hq a).choose_spec

end ErdosInverseHits

end

end J970

end OAI
end U6_4

section U6_5
namespace OAI

namespace J970

section

namespace NumberTheoryLean.Targets

open Filter
open scoped Topology

noncomputable def representationCount (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card

noncomputable def orderedRepresentations (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
    fun r => r.1 ∈ A ∧ r.2 ∈ A ∧ r.1 + r.2 = n

theorem representationCount_eq_card_orderedRepresentations (A : Set ℕ) (n : ℕ) :
    representationCount A n = (orderedRepresentations A n).card := by
  classical
  unfold representationCount orderedRepresentations
  apply Finset.card_bij (fun a _ => (a, n - a))
  · intro a ha
    obtain ⟨harange, haA, hbA⟩ := Finset.mem_filter.mp ha
    have han := Finset.mem_range.mp harange
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨harange, Finset.mem_range.mpr (by omega)⟩,
      haA, hbA, ?_⟩
    omega
  · intro a₁ _ a₂ _ heq
    exact congrArg Prod.fst heq
  · intro r hr
    obtain ⟨hrange, hxA, hyA, hsum⟩ := Finset.mem_filter.mp hr
    have hxrange := (Finset.mem_product.mp hrange).1
    have hdiff : n - r.1 = r.2 := by omega
    refine ⟨r.1, Finset.mem_filter.mpr ⟨hxrange, hxA, ?_⟩, ?_⟩
    · simpa only [hdiff] using hyA
    · exact Prod.ext rfl hdiff

def LogarithmicRepresentationLimit : Prop :=
  ∃ A : Set ℕ, ∃ c : ℝ, c ≠ 0 ∧
    Tendsto (fun n : ℕ => (representationCount A n : ℝ) / Real.log n)
      atTop (𝓝 c)

def AdditiveBasisPiLimit : Prop :=
  ∃ A : Set ℕ,
    Tendsto (fun n : ℕ => (representationCount A n : ℝ) / Real.log n)
      atTop (𝓝 Real.pi)

theorem public_limit_of_pi_limit (h : AdditiveBasisPiLimit) :
    LogarithmicRepresentationLimit := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, Real.pi, ne_of_gt Real.pi_pos, hA⟩

end NumberTheoryLean.Targets

end

end J970

end OAI
end U6_5

section U6_6
namespace OAI

namespace J970

section

namespace ErdosCriticalGeometry

variable (R : Type*) [CommSemiring R]

theorem unique_degree_le_totalDegree (P : MvPolynomial (Fin 1) R) :
    (MvPolynomial.uniqueAlgEquiv R (Fin 1) P).natDegree ≤ P.totalDegree := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra hc
  have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  simp only [Finsupp.sum_single_index] at h
  exact (not_le_of_gt hk) h

theorem nestedX_degree_le (Q : MV R) : (nestedX R Q).natDegree ≤ Q.totalDegree := by
  change (Polynomial.map (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv R 1 Q)).natDegree ≤ _
  exact Polynomial.natDegree_map_le.trans
    ((MvPolynomial.natDegree_finSuccEquiv Q).le.trans (MvPolynomial.degreeOf_le_totalDegree Q 0))

theorem nestedX_coefficient_degree_le (Q : MV R) (k : ℕ) :
    ((nestedX R Q).coeff k).natDegree ≤ Q.totalDegree := by
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv R 1 Q)).coeff k).natDegree ≤ _
  rw [Polynomial.coeff_map]
  apply (unique_degree_le_totalDegree R _).trans
  by_cases h : (MvPolynomial.finSuccEquiv R 1 Q).coeff k = 0
  · simp [h]
  · have hb := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le Q k h
    omega

theorem nestedY_degree_le (Q : MV R) : (nestedY R Q).natDegree ≤ Q.totalDegree := by
  have h := nestedX_degree_le R (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1) Q)
  simpa only [MvPolynomial.totalDegree_renameEquiv, nestedY, AlgEquiv.trans_apply] using h

theorem nestedY_coefficient_degree_le (Q : MV R) (k : ℕ) :
    ((nestedY R Q).coeff k).natDegree ≤ Q.totalDegree := by
  have h := nestedX_coefficient_degree_le R (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1) Q) k
  simpa only [MvPolynomial.totalDegree_renameEquiv, nestedY, AlgEquiv.trans_apply] using h

theorem partial_totalDegree_le (Q : MV R) (i : Fin 2) :
    (MvPolynomial.pderiv i Q).totalDegree ≤ Q.totalDegree-1 := by
  classical
  apply Finset.sup_le
  intro m hm
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have hQ := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hd := MvPolynomial.le_totalDegree hQ
  rw [Finsupp.sum_add_index] at hd
  · simp only [Finsupp.sum_single_index] at hd
    omega
  · simp
  · intros
    rfl

end ErdosCriticalGeometry

end

end J970

end OAI
end U6_6

section U6_7
namespace OAI

namespace J970

section

namespace ErdosCriticalGeometry

variable (R : Type*) [CommSemiring R]

theorem nestedX_partial_zero (Q : MV R) :
    nestedX R (MvPolynomial.pderiv 0 Q) = (nestedX R Q).derivative := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP =>
      fin_cases i
      · simp [hP, Polynomial.derivative_mul]
        ring
      · simp [hP, Polynomial.derivative_mul]
        ring

theorem nestedY_partial_one (Q : MV R) :
    nestedY R (MvPolynomial.pderiv 1 Q) = (nestedY R Q).derivative := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP =>
      fin_cases i
      · simp [hP, Polynomial.derivative_mul]
        ring
      · simp [hP, Polynomial.derivative_mul]
        ring

end ErdosCriticalGeometry

end

end J970

end OAI
end U6_7

section U6_8
namespace OAI

namespace J970

section

namespace ErdosBivariateResultant

abbrev Bivariate := Polynomial (Polynomial ℂ)

noncomputable def specialize (P : Bivariate) (x : ℂ) : Polynomial ℂ :=
  P.map (Polynomial.evalRingHom x)

noncomputable def pointEvalHom (x y : ℂ) : Bivariate →+* ℂ :=
  (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))

noncomputable def beval (P : Bivariate) (x y : ℂ) : ℂ := pointEvalHom x y P

noncomputable def xResultant (P Q : Bivariate) : Polynomial ℂ := P.resultant Q

theorem beval_eq_specialize (P : Bivariate) (x y : ℂ) :
    beval P x y = (specialize P x).eval y := rfl

@[simp] theorem beval_add (P Q : Bivariate) (x y : ℂ) :
    beval (P+Q) x y = beval P x y+beval Q x y := (pointEvalHom x y).map_add P Q
@[simp] theorem beval_mul (P Q : Bivariate) (x y : ℂ) :
    beval (P*Q) x y = beval P x y*beval Q x y := (pointEvalHom x y).map_mul P Q
@[simp] theorem beval_C (p : Polynomial ℂ) (x y : ℂ) :
    beval (Polynomial.C p) x y = p.eval x := by
  simp [beval, pointEvalHom]

theorem resultant_bezout (P Q : Bivariate) (hdeg : P.natDegree ≠ 0 ∨ Q.natDegree ≠ 0) :
    ∃ U V : Bivariate, P*U+Q*V = Polynomial.C (xResultant P Q) := by
  obtain ⟨U,V,_,_,h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl hdeg
  exact ⟨U,V,h⟩

theorem common_zero_resultant_zero (P Q : Bivariate)
    (hdeg : P.natDegree ≠ 0 ∨ Q.natDegree ≠ 0) (x y : ℂ)
    (hP : beval P x y = 0) (hQ : beval Q x y = 0) :
    (xResultant P Q).eval x = 0 := by
  obtain ⟨U,V,h⟩ := resultant_bezout P Q hdeg
  have he := congrArg (fun R : Bivariate => beval R x y) h
  simpa only [beval_add, beval_mul, beval_C, hP, hQ, zero_mul, zero_add] using he.symm

theorem specialize_degree_le (P : Bivariate) (x : ℂ) :
    (specialize P x).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le

theorem common_zero_resultant_zero_of_fiber (P Q : Bivariate) (x y : ℂ)
    (hPx : specialize P x ≠ 0) (hP : beval P x y = 0) (hQ : beval Q x y = 0) :
    (xResultant P Q).eval x = 0 := by
  have hd : 0 < (specialize P x).natDegree :=
    Polynomial.natDegree_pos_of_eval₂_root hPx (RingHom.id ℂ) hP (fun z hz => hz)
  have hdeg : 0 < P.natDegree := hd.trans_le (specialize_degree_le P x)
  exact common_zero_resultant_zero P Q (Or.inl hdeg.ne') x y hP hQ

end ErdosBivariateResultant

end

section

open scoped BigOperators
namespace ErdosBivariateResultant

theorem determinant_degree_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (Polynomial ℂ)) (D : n → ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ D j) : M.det.natDegree ≤ ∑ j, D j := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro sigma _
  apply (Polynomial.natDegree_smul_le (Equiv.Perm.sign sigma) _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  exact Finset.sum_le_sum fun j _ => hM (sigma j) j

theorem resultant_degree_from_coefficients (P Q : Bivariate) (m n A B : ℕ)
    (hP : ∀ k, (P.coeff k).natDegree ≤ A) (hQ : ∀ k, (Q.coeff k).natDegree ≤ B) :
    (P.resultant Q m n).natDegree ≤ m*B+n*A := by
  let D : Fin (m+n) → ℕ := Fin.addCases (fun _ : Fin m => B) (fun _ : Fin n => A)
  have hcol (i j : Fin (m+n)) : (P.sylvester Q m n i j).natDegree ≤ D j := by
    induction j using Fin.addCases with
    | left j =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, D]
        split_ifs
        · exact hQ _
        · simp
    | right j =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, D]
        split_ifs
        · exact hP _
        · simp
  have h := determinant_degree_le (P.sylvester Q m n) D hcol
  change (P.resultant Q m n).natDegree ≤ _ at h
  have hsum : (∑ j, D j) = m*B+n*A := by
    rw [Fin.sum_univ_add]
    simp [D]
  rwa [hsum] at h

noncomputable def coefficientDegree (P : Bivariate) : ℕ :=
  P.support.sup fun k => (P.coeff k).natDegree

theorem coeff_degree_le (P : Bivariate) (k : ℕ) : (P.coeff k).natDegree ≤ coefficientDegree P := by
  classical
  by_cases hk : k ∈ P.support
  · exact Finset.le_sup (f := fun k => (P.coeff k).natDegree) hk
  · rw [Polynomial.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem xResultant_degree_le (P Q : Bivariate) :
    (xResultant P Q).natDegree ≤
      P.natDegree*coefficientDegree Q+Q.natDegree*coefficientDegree P :=
  resultant_degree_from_coefficients P Q _ _ _ _ (coeff_degree_le P) (coeff_degree_le Q)

theorem xResultant_degree_uniform (P Q : Bivariate) (d : ℕ)
    (hPy : P.natDegree ≤ d) (hQy : Q.natDegree ≤ d)
    (hPx : ∀ k, (P.coeff k).natDegree ≤ d) (hQx : ∀ k, (Q.coeff k).natDegree ≤ d) :
    (xResultant P Q).natDegree ≤ 2*d^2 := by
  have h := resultant_degree_from_coefficients P Q P.natDegree Q.natDegree d d hPx hQx
  change (xResultant P Q).natDegree ≤ _ at h
  nlinarith

end ErdosBivariateResultant

end

section

open scoped BigOperators
namespace ErdosBivariateResultant

open scoped Classical

noncomputable def resultantRoots (P Q : Bivariate) : Finset ℂ := (xResultant P Q).roots.toFinset
noncomputable def verticalRoots (P : Bivariate) (x : ℂ) : Finset ℂ := (specialize P x).roots.toFinset

noncomputable def rootPairs (P Q : Bivariate) : Finset (ℂ × ℂ) :=
  (resultantRoots P Q).biUnion fun x => (verticalRoots P x).image fun y => (x,y)

noncomputable def commonZeroFinset (P Q : Bivariate) : Finset (ℂ × ℂ) :=
  (rootPairs P Q).filter fun p => beval Q p.1 p.2 = 0

def commonZeroSet (P Q : Bivariate) : Set (ℂ × ℂ) :=
  {p | beval P p.1 p.2 = 0 ∧ beval Q p.1 p.2 = 0}

theorem mem_resultantRoots (P Q : Bivariate) (hR : xResultant P Q ≠ 0) (x : ℂ) :
    x ∈ resultantRoots P Q ↔ (xResultant P Q).eval x = 0 := by
  simp only [resultantRoots, Multiset.mem_toFinset, Polynomial.mem_roots hR, Polynomial.IsRoot.def]

theorem mem_verticalRoots (P : Bivariate) (x y : ℂ) (hPx : specialize P x ≠ 0) :
    y ∈ verticalRoots P x ↔ beval P x y = 0 := by
  simp only [verticalRoots, Multiset.mem_toFinset, Polynomial.mem_roots hPx,
    Polynomial.IsRoot.def, beval_eq_specialize]

theorem mem_rootPairs (P Q : Bivariate) (p : ℂ × ℂ) :
    p ∈ rootPairs P Q ↔ p.1 ∈ resultantRoots P Q ∧ p.2 ∈ verticalRoots P p.1 := by
  rcases p with ⟨a,b⟩
  simp only [rootPairs, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,hp⟩
    cases hp
    exact ⟨hx,hy⟩
  · intro h
    exact ⟨a,h.1,b,h.2,rfl⟩

theorem mem_commonZeroFinset (P Q : Bivariate) (hR : xResultant P Q ≠ 0)
    (hP : ∀ x : ℂ, specialize P x ≠ 0) (p : ℂ × ℂ) :
    p ∈ commonZeroFinset P Q ↔ p ∈ commonZeroSet P Q := by
  simp only [commonZeroFinset, Finset.mem_filter, mem_rootPairs, commonZeroSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_,hy⟩,hQ⟩
    exact ⟨(mem_verticalRoots P p.1 p.2 (hP p.1)).mp hy,hQ⟩
  · rintro ⟨hp,hq⟩
    refine ⟨⟨(mem_resultantRoots P Q hR p.1).mpr ?_,
      (mem_verticalRoots P p.1 p.2 (hP p.1)).mpr hp⟩,hq⟩
    exact common_zero_resultant_zero_of_fiber P Q p.1 p.2 (hP p.1) hp hq

theorem coe_commonZeroFinset (P Q : Bivariate) (hR : xResultant P Q ≠ 0)
    (hP : ∀ x : ℂ, specialize P x ≠ 0) :
    (commonZeroFinset P Q : Set (ℂ × ℂ)) = commonZeroSet P Q := by
  ext p
  exact mem_commonZeroFinset P Q hR hP p

theorem commonZeroSet_finite (P Q : Bivariate) (hR : xResultant P Q ≠ 0)
    (hP : ∀ x : ℂ, specialize P x ≠ 0) : (commonZeroSet P Q).Finite := by
  rw [← coe_commonZeroFinset P Q hR hP]
  exact Finset.finite_toSet _

theorem resultantRoots_card_le (P Q : Bivariate) :
    (resultantRoots P Q).card ≤ (xResultant P Q).natDegree :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

theorem verticalRoots_card_le (P : Bivariate) (x : ℂ) : (verticalRoots P x).card ≤ P.natDegree :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (specialize_degree_le P x))

theorem commonZeroFinset_card_le (P Q : Bivariate) :
    (commonZeroFinset P Q).card ≤ (xResultant P Q).natDegree*P.natDegree := by
  calc
    _ ≤ (rootPairs P Q).card := Finset.card_filter_le _ _
    _ ≤ ∑ x ∈ resultantRoots P Q, ((verticalRoots P x).image fun y => (x,y)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ resultantRoots P Q, P.natDegree := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.card_image_le.trans (verticalRoots_card_le P x)
    _ = (resultantRoots P Q).card*P.natDegree := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (resultantRoots_card_le P Q)

theorem common_zero_finite_count (P Q : Bivariate) (hR : xResultant P Q ≠ 0)
    (hP : ∀ x : ℂ, specialize P x ≠ 0) :
    (commonZeroSet P Q).Finite ∧
      (commonZeroSet P Q).ncard ≤ (xResultant P Q).natDegree*P.natDegree := by
  refine ⟨commonZeroSet_finite P Q hR hP, ?_⟩
  rw [← coe_commonZeroFinset P Q hR hP, Set.ncard_coe_finset]
  exact commonZeroFinset_card_le P Q

theorem common_zero_count_coefficient_bound (P Q : Bivariate) (hR : xResultant P Q ≠ 0)
    (hP : ∀ x : ℂ, specialize P x ≠ 0) :
    (commonZeroSet P Q).ncard ≤
      (P.natDegree*coefficientDegree Q+Q.natDegree*coefficientDegree P)*P.natDegree :=
  (common_zero_finite_count P Q hR hP).2.trans (Nat.mul_le_mul_right _ (xResultant_degree_le P Q))

theorem common_zero_count_uniform (P Q : Bivariate) (hR : xResultant P Q ≠ 0)
    (hP : ∀ x : ℂ, specialize P x ≠ 0) (d : ℕ)
    (hPy : P.natDegree ≤ d) (hQy : Q.natDegree ≤ d)
    (hPx : ∀ k, (P.coeff k).natDegree ≤ d) (hQx : ∀ k, (Q.coeff k).natDegree ≤ d) :
    (commonZeroSet P Q).ncard ≤ 2*d^3 := by
  calc
    _ ≤ (xResultant P Q).natDegree*P.natDegree := (common_zero_finite_count P Q hR hP).2
    _ ≤ (2*d^2)*d := Nat.mul_le_mul (xResultant_degree_uniform P Q d hPy hQy hPx hQx) hPy
    _ = _ := by ring

end ErdosBivariateResultant

end

section

namespace ErdosBivariateResultant

open scoped Classical

noncomputable def commonAbscissae (P Q : Bivariate) : Finset ℂ :=
  (commonZeroFinset P Q).image Prod.fst

noncomputable def commonVerticalRoots (P Q : Bivariate) (x : ℂ) : Finset ℂ :=
  (verticalRoots P x).filter fun y => beval Q x y = 0

theorem mem_commonAbscissae (P Q : Bivariate) (hR : xResultant P Q ≠ 0)
    (hP : ∀ x : ℂ, specialize P x ≠ 0) (x : ℂ) :
    x ∈ commonAbscissae P Q ↔ ∃ y : ℂ, beval P x y = 0 ∧ beval Q x y = 0 := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,hp,he⟩ := Finset.mem_image.mp hx
    change a = x at he
    subst a
    exact ⟨b,(mem_commonZeroFinset P Q hR hP (x,b)).mp hp⟩
  · rintro ⟨y,hp,hq⟩
    exact Finset.mem_image.mpr ⟨(x,y),(mem_commonZeroFinset P Q hR hP (x,y)).mpr ⟨hp,hq⟩,rfl⟩

theorem commonAbscissae_card_le (P Q : Bivariate) :
    (commonAbscissae P Q).card ≤ (xResultant P Q).natDegree := by
  apply (Finset.card_le_card (show commonAbscissae P Q ⊆ resultantRoots P Q from ?_)).trans
    (resultantRoots_card_le P Q)
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  exact ((mem_rootPairs P Q p).mp (Finset.mem_filter.mp hp).1).1

theorem mem_commonVerticalRoots (P Q : Bivariate) (x y : ℂ) (hPx : specialize P x ≠ 0) :
    y ∈ commonVerticalRoots P Q x ↔ beval P x y = 0 ∧ beval Q x y = 0 := by
  simp only [commonVerticalRoots, Finset.mem_filter, mem_verticalRoots P x y hPx]

theorem commonVerticalRoots_card_le (P Q : Bivariate) (x : ℂ) :
    (commonVerticalRoots P Q x).card ≤ P.natDegree :=
  (Finset.card_filter_le _ _).trans (verticalRoots_card_le P x)

theorem coe_commonZeroFinset_on_resultant (P Q : Bivariate)
    (hdeg : P.natDegree ≠ 0 ∨ Q.natDegree ≠ 0) (hR : xResultant P Q ≠ 0)
    (hP : ∀ x : ℂ, (xResultant P Q).eval x = 0 → specialize P x ≠ 0) :
    (commonZeroFinset P Q : Set (ℂ × ℂ)) = commonZeroSet P Q := by
  ext p
  simp only [commonZeroFinset, Finset.mem_coe, Finset.mem_filter, mem_rootPairs,
    commonZeroSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx,hy⟩,hq⟩
    have hr := (mem_resultantRoots P Q hR p.1).mp hx
    exact ⟨(mem_verticalRoots P p.1 p.2 (hP p.1 hr)).mp hy,hq⟩
  · rintro ⟨hp,hq⟩
    have hr := common_zero_resultant_zero P Q hdeg p.1 p.2 hp hq
    exact ⟨⟨(mem_resultantRoots P Q hR p.1).mpr hr,
      (mem_verticalRoots P p.1 p.2 (hP p.1 hr)).mpr hp⟩,hq⟩

theorem common_zero_finite_count_on_resultant (P Q : Bivariate)
    (hdeg : P.natDegree ≠ 0 ∨ Q.natDegree ≠ 0) (hR : xResultant P Q ≠ 0)
    (hP : ∀ x : ℂ, (xResultant P Q).eval x = 0 → specialize P x ≠ 0) :
    (commonZeroSet P Q).Finite ∧
      (commonZeroSet P Q).ncard ≤ (xResultant P Q).natDegree*P.natDegree := by
  rw [← coe_commonZeroFinset_on_resultant P Q hdeg hR hP]
  exact ⟨Finset.finite_toSet _, by simpa using commonZeroFinset_card_le P Q⟩

end ErdosBivariateResultant

end

section

namespace ErdosCriticalGeometry

open ErdosBivariateResultant

theorem primitive_specialize_ne_zero (P : Nested ℂ) (hP : P.IsPrimitive) (x : ℂ) :
    specialize P x ≠ 0 := by
  intro hz
  have hcoeff (k : ℕ) : (P.coeff k).eval x = 0 := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff k) hz
    change (Polynomial.evalRingHom x) (P.coeff k) = 0
    simpa only [specialize, Polynomial.coeff_map, Polynomial.coeff_zero] using h
  have hdiv : Polynomial.C (Polynomial.X-Polynomial.C x) ∣ P := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro k
    exact Polynomial.dvd_iff_isRoot.mpr (hcoeff k)
  exact Polynomial.not_isUnit_X_sub_C x
    ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP) _ hdiv)

theorem irreducible_resultant_ne_zero (P G : Nested ℂ) (hP : Irreducible P)
    (hdeg : P.natDegree ≠ 0) (hnd : ¬P ∣ G) : xResultant P G ≠ 0 := by
  classical
  let K := FractionRing (Polynomial ℂ)
  let : IsPrincipalIdealRing (Polynomial K) := by
    let := Polynomial.instEuclideanDomain (R := K)
    exact EuclideanDomain.instIsPrincipalIdealRing
  let phi : Polynomial ℂ →+* K := algebraMap (Polynomial ℂ) K
  have hphi : Function.Injective phi := IsFractionRing.injective (Polynomial ℂ) K
  have hprim := hP.isPrimitive hdeg
  have hirr : Irreducible (P.map phi) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hP
  have hnd' : ¬P.map phi ∣ G.map phi := by
    intro h
    exact hnd (hprim.dvd_of_fraction_map_dvd_fraction_map (K := K) h)
  have hcop : IsCoprime (P.map phi) (G.map phi) :=
    hirr.coprime_iff_not_dvd.mpr hnd'
  have hres := Polynomial.resultant_ne_zero (P.map phi) (G.map phi) hcop
  intro hz
  apply hres
  rw [Polynomial.natDegree_map_eq_of_injective hphi, Polynomial.natDegree_map_eq_of_injective hphi,
    Polynomial.resultant_map_map]
  simpa only [xResultant, map_zero] using congrArg phi hz

end ErdosCriticalGeometry

end

end J970

end OAI
end U6_8

section U6_9
namespace OAI

namespace J970

section

namespace ErdosHyperbola

theorem harmonicWeight_eq (N : ℕ) : harmonicWeight N = (harmonic N : ℝ) := by
  simp only [harmonicWeight,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,
    Rat.cast_natCast,one_div]

noncomputable def harmonicConstant : ℝ := 1 + 1/Real.log 2

theorem harmonicConstant_pos : 0 < harmonicConstant := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold harmonicConstant
  positivity

theorem harmonicWeight_log_le (N : ℕ) (hN : 0 < N) :
    harmonicWeight N ≤ harmonicConstant * Real.log (2*(N : ℝ)) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log 2 ≤ Real.log (2*(N : ℝ)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have h1 : (1 : ℝ) ≤ Real.log (2*(N : ℝ))/Real.log 2 :=
    (le_div_iff₀ htwo).mpr (by simpa using h2)
  have hlog : Real.log (N : ℝ) ≤ Real.log (2*(N : ℝ)) :=
    Real.log_le_log hp (by linarith)
  calc
    _ ≤ 1+Real.log (N : ℝ) := by rw [harmonicWeight_eq]; exact harmonic_le_one_add_log N
    _ ≤ Real.log (2*(N : ℝ))/Real.log 2+Real.log (2*(N : ℝ)) := add_le_add h1 hlog
    _ = _ := by unfold harmonicConstant; ring

theorem gcd_harmonic_log_le (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd n N)/(n : ℝ)) ≤
      (N.divisors.card : ℝ)*harmonicConstant*Real.log (2*(N : ℝ)) := by
  calc
    _ ≤ (N.divisors.card : ℝ)*harmonicWeight N := gcd_harmonic_sum_le N hN
    _ ≤ (N.divisors.card : ℝ)*(harmonicConstant*Real.log (2*(N : ℝ))) :=
      mul_le_mul_of_nonneg_left (harmonicWeight_log_le N hN) (Nat.cast_nonneg _)
    _ = _ := by ring

end ErdosHyperbola

end

section

open scoped BigOperators

namespace ErdosHyperbola

open ErdosHyperbolaFourier

open scoped Classical

theorem cyclic_weight_sum_le (N : ℕ) [NeZero N] (w : ZMod N → ℝ)
    (hw : ∀ r, 0 ≤ w r) (heven : ∀ r, w (-r) = w r) :
    (∑ r : ZMod N, w r/(cyclicDistance N r : ℝ)) ≤
      2 * ∑ r : ZMod N, w r/(r.val : ℝ) := by
  have hp (r : ZMod N) :
      w r/(cyclicDistance N r : ℝ) ≤ w r/(r.val : ℝ) + w (-r)/((-r).val : ℝ) := by
    by_cases hr : r = 0
    · simp [hr,cyclicDistance]
    have hneg : (-r).val = N-r.val := by rw [ZMod.neg_val,ite_eq_right hr]
    have hdist : (cyclicDistance N r : ℝ) = min (r.val : ℝ) ((-r).val : ℝ) := by
      simp only [cyclicDistance,Nat.cast_min,hneg]
    rw [hdist,heven r]
    rcases le_total (r.val : ℝ) ((-r).val : ℝ) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (div_nonneg (hw _) (Nat.cast_nonneg _))
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (div_nonneg (hw _) (Nat.cast_nonneg _))
  have hsym : (∑ r : ZMod N,w (-r)/((-r).val : ℝ)) =
      ∑ r : ZMod N,w r/(r.val : ℝ) := by
    have h := Equiv.sum_comp (Equiv.neg (ZMod N)) (fun r => w r/(r.val : ℝ))
    simpa only [Equiv.neg_apply] using h
  calc
    _ ≤ ∑ r : ZMod N,(w r/(r.val : ℝ) + w (-r)/((-r).val : ℝ)) :=
      Finset.sum_le_sum (fun r _ => hp r)
    _ = _ := by rw [Finset.sum_add_distrib,hsym]; ring

theorem sum_representatives_le (N : ℕ) [NeZero N] (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hf0 : f 0 = 0) :
    (∑ r : ZMod N, f r.val) ≤ ∑ n ∈ Finset.Icc 1 N, f n := by
  let S := (Finset.univ : Finset (ZMod N)).filter (· ≠ 0)
  have hzero : (∑ r ∈ S,f r.val) = ∑ r : ZMod N,f r.val := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = 0 <;> simp [hr,hf0]
  have hi : Set.InjOn (ZMod.val : ZMod N → ℕ) (S : Set (ZMod N)) :=
    (ZMod.val_injective N).injOn
  have hsub : S.image ZMod.val ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hn
    have hr0 := (Finset.mem_filter.mp hr).2
    have hval : 0 < r.val := Nat.pos_of_ne_zero (fun hz => hr0 ((ZMod.val_eq_zero r).mp hz))
    exact Finset.mem_Icc.mpr ⟨hval,r.val_lt.le⟩
  rw [← hzero]
  calc
    _ = ∑ n ∈ S.image ZMod.val,f n := by
      rw [Finset.sum_image]
      exact fun a ha b hb h => hi ha hb h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)

end ErdosHyperbola

end

section

namespace ErdosHyperbolaWeighted

theorem log_two_mul_le_power {eps x : ℝ} (heps : 0 < eps) (hx : 0 < x) :
    Real.log (2*x) ≤ ((2 : ℝ)^eps/eps)*x^eps := by
  have h := Real.add_one_le_exp (eps*Real.log (2*x))
  have he : Real.exp (eps*Real.log (2*x)) = (2*x)^eps := by
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  rw [he, Real.mul_rpow (by norm_num) hx.le] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ heps).mpr
  nlinarith

end ErdosHyperbolaWeighted

end

section

open scoped BigOperators

namespace ErdosHyperbola

open ErdosHyperbolaFourier

theorem gcd_val_neg (N : ℕ) [NeZero N] (r : ZMod N) :
    Nat.gcd (-r).val N = Nat.gcd r.val N := by
  by_cases hr : r = 0
  · simp [hr]
  rw [ZMod.neg_val,ite_eq_right hr]
  exact Nat.gcd_self_sub_left r.val_lt.le

theorem cyclic_inverse_sum_le (N : ℕ) [NeZero N] :
    (∑ r : ZMod N, 1/(cyclicDistance N r : ℝ)) ≤
      (2*harmonicConstant)*Real.log (2*(N : ℝ)) := by
  have h := cyclic_weight_sum_le N (fun _ => 1) (fun _ => zero_le_one) (fun _ => rfl)
  have hr : (∑ r : ZMod N,1/(r.val : ℝ)) ≤ harmonicWeight N :=
    sum_representatives_le N (fun n => 1/(n : ℝ)) (fun _ => by positivity) (by simp)
  calc
    _ ≤ 2*harmonicWeight N := h.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
    _ ≤ 2*(harmonicConstant*Real.log (2*(N : ℝ))) :=
      mul_le_mul_of_nonneg_left (harmonicWeight_log_le N (NeZero.pos N)) (by norm_num)
    _ = _ := by ring

theorem sqrt_gcd_cyclic_sum_le (N : ℕ) [NeZero N] :
    (∑ r : ZMod N, Real.sqrt (Nat.gcd r.val N)/(cyclicDistance N r : ℝ)) ≤
      (2*harmonicConstant)*(N.divisors.card : ℝ)*Real.log (2*(N : ℝ)) := by
  have heven (r : ZMod N) : Real.sqrt (Nat.gcd (-r).val N) = Real.sqrt (Nat.gcd r.val N) := by
    rw [gcd_val_neg]
  have h := cyclic_weight_sum_le N (fun r => Real.sqrt (Nat.gcd r.val N))
    (fun _ => Real.sqrt_nonneg _) heven
  have hr : (∑ r : ZMod N, Real.sqrt (Nat.gcd r.val N)/(r.val : ℝ)) ≤
      (N.divisors.card : ℝ)*harmonicWeight N :=
    (sum_representatives_le N (fun n => Real.sqrt (Nat.gcd n N)/(n : ℝ))
      (fun _ => by positivity) (by simp)).trans (gcd_harmonic_sum_le N (NeZero.pos N))
  calc
    _ ≤ 2*((N.divisors.card : ℝ)*harmonicWeight N) :=
      h.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
    _ ≤ 2*((N.divisors.card : ℝ)*(harmonicConstant*Real.log (2*(N : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (harmonicWeight_log_le N (NeZero.pos N)) (Nat.cast_nonneg _))
        (by norm_num)
    _ = _ := by ring

end ErdosHyperbola

end

section

open scoped BigOperators

namespace ErdosHyperbola

open ErdosHyperbolaFourier

def mulUnitEquiv (N : ℕ) (u : (ZMod N)ˣ) : ZMod N ≃ ZMod N where
  toFun r := r*(u : ZMod N)
  invFun r := r*(↑u⁻¹ : ZMod N)
  left_inv r := by simp [mul_assoc]
  right_inv r := by simp [mul_assoc]

@[simp] theorem mulUnitEquiv_apply (N : ℕ) (u : (ZMod N)ˣ) (r : ZMod N) :
    mulUnitEquiv N u r = r*(u : ZMod N) := rfl

theorem gcd_mul_unit (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) (r : ZMod N) :
    Nat.gcd (r*(u : ZMod N)).val N = Nat.gcd r.val N := by
  have hu : u.val.val.Coprime N := (ZMod.isUnit_iff_coprime u.val.val N).mp
    (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
  have he : r*(u : ZMod N) = ((r.val*u.val.val : ℕ) : ZMod N) := by simp
  rw [he,ZMod.val_natCast,← Nat.gcd_rec,Nat.gcd_comm N,hu.gcd_mul_right_cancel]

theorem unit_cyclic_inverse_sum_le (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    (∑ r : ZMod N,1/(cyclicDistance N (r*(u : ZMod N)) : ℝ)) ≤
      (2*harmonicConstant)*Real.log (2*(N : ℝ)) := by
  have he := Equiv.sum_comp (mulUnitEquiv N u)
    (fun r => 1/(cyclicDistance N r : ℝ))
  simp only [mulUnitEquiv_apply] at he
  rw [he]
  exact cyclic_inverse_sum_le N

theorem unit_sqrt_gcd_cyclic_sum_le (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    (∑ r : ZMod N,Real.sqrt (Nat.gcd r.val N)/
      (cyclicDistance N (r*(u : ZMod N)) : ℝ)) ≤
      (2*harmonicConstant)*(N.divisors.card : ℝ)*Real.log (2*(N : ℝ)) := by
  have he := Equiv.sum_comp (mulUnitEquiv N u)
    (fun r => Real.sqrt (Nat.gcd r.val N)/(cyclicDistance N r : ℝ))
  simp only [mulUnitEquiv_apply,gcd_mul_unit] at he
  rw [he]
  exact sqrt_gcd_cyclic_sum_le N

end ErdosHyperbola

end

end J970

end OAI
end U6_9

section U6_10
namespace OAI

namespace TwoPointCorrelations

noncomputable def fromPrimePowers (F : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  n.factorization.prod F

@[simp] theorem fromPrimePowers_one (F : ℕ → ℕ → ℂ) : fromPrimePowers F 1 = 1 := by
  simp [fromPrimePowers]

theorem fromPrimePowers_multiplicative (F : ℕ → ℕ → ℂ) :
    Multiplicative (fromPrimePowers F) := by
  intro m n hm hn hcop
  unfold fromPrimePowers
  rw [Nat.factorization_mul hm.ne' hn.ne']
  apply Finsupp.prod_add_index_of_disjoint
  simpa only [Nat.support_factorization] using hcop.disjoint_primeFactors

theorem fromPrimePowers_oneBounded (F : ℕ → ℕ → ℂ)
    (hF : ∀ p k, Nat.Prime p → 0 < k → ‖F p k‖ ≤ 1) :
    OneBounded (fromPrimePowers F) := by
  intro n hn
  unfold fromPrimePowers Finsupp.prod
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro p hp
    exact norm_nonneg _
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    have hk : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    exact hF p _ hprime hk

@[simp] theorem fromPrimePowers_prime (F : ℕ → ℕ → ℂ) {p : ℕ} (hp : Nat.Prime p) :
    fromPrimePowers F p = F p 1 := by
  simp [fromPrimePowers, hp.factorization, Finsupp.prod]

theorem fromPrimePowers_eq_at_prime (F G : ℕ → ℕ → ℂ) (P : Finset ℕ)
    (hFG : ∀ p, p ∉ P → F p 1 = G p 1) {p : ℕ} (hp : Nat.Prime p) (hpP : p ∉ P) :
    fromPrimePowers F p = fromPrimePowers G p := by
  simp only [fromPrimePowers_prime F hp, fromPrimePowers_prime G hp]
  exact hFG p hpP

theorem fromPrimePowers_reconstruct (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) {n : ℕ} (hn : 0 < n) :
    fromPrimePowers (fun p k => f (p ^ k)) n = f n := by
  symm
  apply Nat.multiplicative_factorization f _ h1 hn.ne'
  intro a b hab
  by_cases ha : a = 0
  · subst a
    have hb : b = 1 := by simpa using hab
    subst b
    simp [h1]
  by_cases hb : b = 0
  · subst b
    have ha : a = 1 := by simpa using hab
    subst a
    simp [h1]
  exact hf a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab

end TwoPointCorrelations

end OAI
end U6_10

section U6_11
namespace OAI

namespace TwoPointCorrelations

open scoped BigOperators

def positivePrefix (u : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ v ∈ Finset.range Y, u (v + 1)

noncomputable def translatedPrefixAverage (u : ℕ → ℂ) (Y D : ℕ) : ℂ :=
  (D : ℂ)⁻¹ * ∑ m ∈ Finset.range D, positivePrefix (fun n => u (n + (m + 1))) Y

theorem positivePrefix_translate_identity (u : ℕ → ℂ) (Y m : ℕ) :
    positivePrefix (fun n => u (n + m)) Y - positivePrefix u Y =
      positivePrefix (fun n => u (n + Y)) m - positivePrefix u m := by
  have hsplit : positivePrefix u Y + positivePrefix (fun n => u (n + Y)) m =
      positivePrefix u m + positivePrefix (fun n => u (n + m)) Y := by
    have h₁ : positivePrefix u (Y + m) =
        positivePrefix u Y + positivePrefix (fun n => u (n + Y)) m := by
      simpa only [positivePrefix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Finset.sum_range_add (fun n => u (n + 1)) Y m
    have h₂ : positivePrefix u (m + Y) =
        positivePrefix u m + positivePrefix (fun n => u (n + m)) Y := by
      simpa only [positivePrefix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Finset.sum_range_add (fun n => u (n + 1)) m Y
    exact h₁.symm.trans ((congrArg (positivePrefix u) (Nat.add_comm Y m)).trans h₂)
  linear_combination -hsplit

theorem norm_positivePrefix_le (u : ℕ → ℂ) (Y : ℕ) (B : ℝ)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) : ‖positivePrefix u Y‖ ≤ Y * B := by
  calc
    _ ≤ ∑ v ∈ Finset.range Y, ‖u (v + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ Finset.range Y, B :=
      Finset.sum_le_sum (fun v _ => hu (v + 1) (by omega))
    _ = _ := by simp

theorem norm_positivePrefix_translate_sub_le (u : ℕ → ℂ) (Y m : ℕ) (B : ℝ)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖positivePrefix (fun n => u (n + m)) Y - positivePrefix u Y‖ ≤ 2 * m * B := by
  rw [positivePrefix_translate_identity]
  calc
    _ ≤ ‖positivePrefix (fun n => u (n + Y)) m‖ + ‖positivePrefix u m‖ :=
      norm_sub_le _ _
    _ ≤ (m : ℝ) * B + m * B := add_le_add
      (norm_positivePrefix_le _ _ _ (fun n hn => hu _ (by omega)))
      (norm_positivePrefix_le _ _ _ hu)
    _ = _ := by ring

theorem norm_translatedPrefixAverage_sub_le (u : ℕ → ℂ) (Y D : ℕ)
    (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖translatedPrefixAverage u Y D - positivePrefix u Y‖ ≤ 2 * D * B := by
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have heq : translatedPrefixAverage u Y D - positivePrefix u Y =
      (D : ℂ)⁻¹ * ∑ m ∈ Finset.range D,
        (positivePrefix (fun n => u (n + (m + 1))) Y - positivePrefix u Y) := by
    simp only [translatedPrefixAverage, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_sub]
    field_simp
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (D : ℝ)⁻¹ * ∑ m ∈ Finset.range D,
        ‖positivePrefix (fun n => u (n + (m + 1))) Y - positivePrefix u Y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hDr.le)
    _ ≤ (D : ℝ)⁻¹ * ∑ _m ∈ Finset.range D, (2 * D * B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hDr.le)
      apply Finset.sum_le_sum
      intro m hm
      apply (norm_positivePrefix_translate_sub_le u Y (m + 1) B hu).trans
      have hmD : ((m + 1 : ℕ) : ℝ) ≤ D := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmD (by norm_num : (0 : ℝ) ≤ 2)) hB
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

theorem norm_normalized_translation_error (u : ℕ → ℂ) (Y D : ℕ)
    (hY : 0 < Y) (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖(translatedPrefixAverage u Y D - positivePrefix u Y) / (Y : ℂ)‖ ≤
      2 * (D : ℝ) / Y * B := by
  rw [norm_div, Complex.norm_natCast]
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  apply (div_le_div_of_nonneg_right
    (norm_translatedPrefixAverage_sub_le u Y D hD B hB hu) hYr.le).trans
  exact le_of_eq (by ring)

def weightedShiftProfile {ι : Type*} (Z : Finset ι) (w : ι → ℂ) (shift : ι → ℕ)
    (f g : ℕ → ℂ) (l b n : ℕ) : ℂ :=
  ∑ z ∈ Z, w z * (if n % l = b % l then f n * g (n + shift z) else 0)

theorem norm_weightedShiftProfile_le {ι : Type*} (Z : Finset ι) (w : ι → ℂ)
    (shift : ι → ℕ) (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (l b n : ℕ) (hn : 0 < n) :
    ‖weightedShiftProfile Z w shift f g l b n‖ ≤ ∑ z ∈ Z, ‖w z‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  by_cases hmod : n % l = b % l
  · simp only [hmod, ite_true, norm_mul]
    have hprod := mul_le_mul (hf n hn) (hg _ (by omega))
      (norm_nonneg (g (n + shift z))) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg (w z))
  · simp only [hmod, ite_false, mul_zero, norm_zero]
    exact norm_nonneg _

theorem weighted_rough_shift_boundary {ι : Type*} (Z : Finset ι) (w : ι → ℂ)
    (shift : ι → ℕ) (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (l b Y D : ℕ) (hY : 0 < Y) (hD : 0 < D) :
    ‖(translatedPrefixAverage (weightedShiftProfile Z w shift f g l b) Y D -
        positivePrefix (weightedShiftProfile Z w shift f g l b) Y) / (Y : ℂ)‖ ≤
      2 * (D : ℝ) / Y * ∑ z ∈ Z, ‖w z‖ := by
  exact norm_normalized_translation_error _ Y D hY hD _
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (fun n hn => norm_weightedShiftProfile_le Z w shift f g hf hg l b n hn)

end TwoPointCorrelations

end OAI
end U6_11

section U6_12
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem halasz_logarithmic_convolution (f : ℕ → ℂ)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (n : ℕ) :
    f n * (Real.log (n : ℝ) : ℂ) =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.vonMangoldt d : ℂ) * f d * f (n / d) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hterm (d : ℕ) (hd : d ∈ n.divisors) :
      (ArithmeticFunction.vonMangoldt d : ℂ) * f d * f (n / d) =
        (ArithmeticFunction.vonMangoldt d : ℂ) * f n := by
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
    have hquot : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hdpos
    rw [mul_assoc, ← hf d (n / d) hdpos hquot, Nat.mul_div_cancel' hdn]
  calc
    _ = (∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℂ)) * f n := by
      rw [← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum]
      ring
    _ = _ := by rw [sum_mul]; exact sum_congr rfl hterm |>.symm

noncomputable def halaszDirichletPolynomial (f : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 N, LSeries.term f s n

theorem halaszDirichletPolynomial_hasDerivAt (f : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    HasDerivAt (halaszDirichletPolynomial f N)
      (-∑ n ∈ Icc 1 N, (Real.log (n : ℝ) : ℂ) * LSeries.term f s n) s := by
  change HasDerivAt (fun z => ∑ n ∈ Icc 1 N, LSeries.term f z n) _ s
  have h := HasDerivAt.fun_sum (fun n (_ : n ∈ Icc 1 N) => LSeries.hasDerivAt_term f n s)
  convert h using 1
  rw [sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  simp [hn0, mul_div_assoc]

end TwoPointCorrelations

end OAI
end U6_12

section U6_13
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

def avoidsEvents {ι α : Type*} (P : Finset ι) (E : ι → α → Prop) (x : α) : Prop :=
  ∀ i ∈ P, ¬E i x

def eventIntersection {ι α : Type*} (E : ι → α → Prop) (S : Finset ι) (x : α) : Prop :=
  ∀ i ∈ S, E i x

noncomputable def eventIntersectionCount {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) : ℝ :=
  ∑ S ∈ P.powersetCard j, if eventIntersection E S x then 1 else 0

noncomputable def truncatedEventCount {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * eventIntersectionCount P E j x

lemma eventIntersectionCount_eq_choose {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) :
    eventIntersectionCount P E j x = ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  have hfilter : (P.powersetCard j).filter (fun S => eventIntersection E S x) =
      (P.filter (fun i => E i x)).powersetCard j := by
    apply Finset.ext
    intro S
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
    simp only [eventIntersection]
    constructor
    · rintro ⟨⟨hS, hcard⟩, hE⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨hS hi, hE i hi⟩, hcard⟩
    · rintro ⟨hS, hcard⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (hS hi)).1, hcard⟩,
        fun i hi => (mem_filter.mp (hS hi)).2⟩
  unfold eventIntersectionCount
  rw [← sum_filter, hfilter]
  simp

lemma truncatedEventCount_eq_choose {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E r x =
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j *
        ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  simp only [truncatedEventCount, eventIntersectionCount_eq_choose]

lemma avoidsEvents_iff_card_zero {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (x : α) :
    avoidsEvents P E x ↔ (P.filter (fun i => E i x)).card = 0 := by
  simp only [avoidsEvents, card_eq_zero, filter_eq_empty_iff]

lemma real_alternating_choose (n r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) =
      (-1 : ℝ) ^ r * (n.choose r : ℝ) := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := r))

lemma alternating_choose_zero (r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ)) = 1 := by
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.zero_lt_succ r)))

lemma even_binomial_lower (k r : ℕ) :
    (if k = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ range (2 * r + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) := by
  cases k with
  | zero => simp only [ite_true]; rw [alternating_choose_zero]
  | succ k =>
      rw [real_alternating_choose k (2 * r)]
      have he : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, one_mul]
      positivity

lemma odd_binomial_upper (k r : ℕ) :
    (∑ j ∈ range ((2 * r + 1) + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ)) ≤
      if k = 0 then (1 : ℝ) else 0 := by
  cases k with
  | zero => simp only [ite_true]; rw [alternating_choose_zero]
  | succ k =>
      rw [real_alternating_choose k (2 * r + 1)]
      have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)

theorem bonferroni_even_pointwise {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    (if avoidsEvents P E x then (1 : ℝ) else 0) ≤ truncatedEventCount P E (2 * r) x := by
  rw [truncatedEventCount_eq_choose, avoidsEvents_iff_card_zero]
  simpa using even_binomial_lower (P.filter (fun i => E i x)).card r

theorem bonferroni_odd_pointwise {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E (2 * r + 1) x ≤
      if avoidsEvents P E x then (1 : ℝ) else 0 := by
  rw [truncatedEventCount_eq_choose, avoidsEvents_iff_card_zero]
  simpa using odd_binomial_upper (P.filter (fun i => E i x)).card r

lemma truncatedEventCount_odd {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E (2 * r + 1) x =
      truncatedEventCount P E (2 * r) x - eventIntersectionCount P E (2 * r + 1) x := by
  unfold truncatedEventCount
  rw [sum_range_succ]
  have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [he]
  ring

theorem bonferroni_remainder_pointwise {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E (2 * r) x ≤
      (if avoidsEvents P E x then (1 : ℝ) else 0) +
        eventIntersectionCount P E (2 * r + 1) x := by
  have hh := bonferroni_odd_pointwise P E r x
  rw [truncatedEventCount_odd] at hh
  linarith

noncomputable def eventIntersectionMass {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, μ.probability (eventIntersection E S)

noncomputable def truncatedEventMass {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * eventIntersectionMass μ P E j

lemma average_eventIntersectionCount {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) :
    μ.average (eventIntersectionCount P E j) = eventIntersectionMass μ P E j := by
  unfold eventIntersectionCount eventIntersectionMass FiniteLaw.probability FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]

lemma average_truncatedEventCount {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.average (truncatedEventCount P E r) = truncatedEventMass μ P E r := by
  unfold truncatedEventCount truncatedEventMass FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (-1 : ℝ) ^ j * μ.average (eventIntersectionCount P E j) := by
      unfold FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [average_eventIntersectionCount]

theorem bonferroni_even {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.probability (avoidsEvents P E) ≤ truncatedEventMass μ P E (2 * r) := by
  rw [← average_truncatedEventCount]
  exact μ.average_mono (bonferroni_even_pointwise P E r)

theorem bonferroni_remainder {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    truncatedEventMass μ P E (2 * r) ≤ μ.probability (avoidsEvents P E) +
      eventIntersectionMass μ P E (2 * r + 1) := by
  rw [← average_truncatedEventCount, ← average_eventIntersectionCount]
  have hh := μ.average_mono (bonferroni_remainder_pointwise P E r)
  simpa only [FiniteLaw.probability, FiniteLaw.average, mul_add, sum_add_distrib] using hh

noncomputable def sieveIntersectionError {ι : Type*}
    (P : Finset ι) (err : Finset ι → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j, err S

lemma truncatedEventMass_comparison {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ r →
      |μ.probability (eventIntersection E S) -
        ν.probability (eventIntersection F S)| ≤ err S) :
    truncatedEventMass μ P E r ≤ truncatedEventMass ν P F r +
      sieveIntersectionError P err r := by
  have heq : truncatedEventMass μ P E r - truncatedEventMass ν P F r =
      ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j,
        (-1 : ℝ) ^ j * (μ.probability (eventIntersection E S) -
          ν.probability (eventIntersection F S)) := by
    simp only [truncatedEventMass, eventIntersectionMass, mul_sum,
      mul_sub, sum_sub_distrib]
  have hb : truncatedEventMass μ P E r - truncatedEventMass ν P F r ≤
      sieveIntersectionError P err r := by
    rw [heq]
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro S hS
    obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
    calc
      _ ≤ |(-1 : ℝ) ^ j * (μ.probability (eventIntersection E S) -
          ν.probability (eventIntersection F S))| := le_abs_self _
      _ = |μ.probability (eventIntersection E S) -
          ν.probability (eventIntersection F S)| := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ err S := herr S (mem_powerset.mpr hSP)
        (by rw [hcard]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  linarith

theorem bonferroni_transfer {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ 2 * r →
      |μ.probability (eventIntersection E S) -
        ν.probability (eventIntersection F S)| ≤ err S) :
    μ.probability (avoidsEvents P E) ≤ ν.probability (avoidsEvents P F) +
      eventIntersectionMass ν P F (2 * r + 1) + sieveIntersectionError P err (2 * r) := by
  have h₁ := bonferroni_even μ P E r
  have h₂ := truncatedEventMass_comparison μ ν P E F (2 * r) err herr
  have h₃ := bonferroni_remainder ν P F r
  linarith

end TwoPointCorrelations

end OAI
end U6_13

section U6_14
namespace OAI

open Finset

namespace TwoPointCorrelations

noncomputable def finiteTotalVariation {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  (∑ x, |f x - g x|) / 2

noncomputable def kernelTransport {α β : Type*} [Fintype α]
    (K : α → β → ℝ) (f : α → ℝ) (y : β) : ℝ :=
  ∑ x, f x * K x y

lemma kernelTransport_nonneg {α β : Type*} [Fintype α]
    (K : α → β → ℝ) (f : α → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hf : ∀ x, 0 ≤ f x) (y : β) : 0 ≤ kernelTransport K f y :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hf x) (hK x y))

lemma kernelTransport_sum {α β : Type*} [Fintype α] [Fintype β]
    (K : α → β → ℝ) (f : α → ℝ) (hK : ∀ x, ∑ y, K x y = 1) :
    ∑ y, kernelTransport K f y = ∑ x, f x := by
  unfold kernelTransport
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hK, mul_one]

theorem finiteTotalVariation_kernel {α β : Type*} [Fintype α] [Fintype β]
    (K : α → β → ℝ) (f g : α → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hKsum : ∀ x, ∑ y, K x y = 1) :
    finiteTotalVariation (kernelTransport K f) (kernelTransport K g) ≤
      finiteTotalVariation f g := by
  have hpoint (y : β) : |kernelTransport K f y - kernelTransport K g y| ≤
      ∑ x, |f x - g x| * K x y := by
    unfold kernelTransport
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ x, (f x * K x y - g x * K x y)| = |∑ x, (f x - g x) * K x y| := by
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ ∑ x, |(f x - g x) * K x y| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp_rw [abs_mul, abs_of_nonneg (hK _ _)]
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset β)) => hpoint y)
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.mul_sum, hKsum, mul_one] at hsum
  exact div_le_div_of_nonneg_right hsum (by norm_num)

lemma finite_observable_difference {α : Type*} [Fintype α]
    (f g u : α → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    |(∑ x, f x * u x) - ∑ x, g x * u x| ≤ 2 * finiteTotalVariation f g := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x, (f x * u x - g x * u x)| = |∑ x, (f x - g x) * u x| := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ x, |(f x - g x) * u x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |f x - g x| := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu x)
    _ = 2 * finiteTotalVariation f g := by unfold finiteTotalVariation; ring

noncomputable def finiteRandomKernel {α β J : Type*} [DecidableEq β] [Fintype J]
    (F : α → J → β) (x : α) (y : β) : ℝ :=
  (∑ j, if F x j = y then (1 : ℝ) else 0) / Fintype.card J

lemma finiteRandomKernel_nonneg {α β J : Type*} [DecidableEq β] [Fintype J]
    (F : α → J → β) (x : α) (y : β) : 0 ≤ finiteRandomKernel F x y := by
  unfold finiteRandomKernel
  positivity

lemma finiteRandomKernel_sum {α β J : Type*} [Fintype β] [DecidableEq β]
    [Fintype J] [Nonempty J] (F : α → J → β) (x : α) :
    ∑ y, finiteRandomKernel F x y = 1 := by
  unfold finiteRandomKernel
  rw [← Finset.sum_div, Finset.sum_comm]
  simp

instance modulusProduct_neZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩

noncomputable def crtJointProbability {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) : ℝ :=
  residueProbability A N ((ZMod.prodEquivPi s hcop).symm r)

noncomputable def crtUniform {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    (_r : ∀ i, ZMod (s i)) : ℝ := 1 / (∏ i, s i : ℕ)

lemma crtUniform_product {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    (r : ∀ i, ZMod (s i)) : crtUniform s r = ∏ i, (1 / (s i : ℝ)) := by
  simp [crtUniform, one_div, Nat.cast_prod, Finset.prod_inv_distrib]

lemma crtJointProbability_eq_count {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) :
    crtJointProbability s hcop A N r =
      (∑ j ∈ Finset.range N,
        if ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r
          then (1 : ℝ) else 0) / N := by
  unfold crtJointProbability residueProbability residueCount
  rw [Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have heq : A + (j : ZMod (∏ i, s i)) = (ZMod.prodEquivPi s hcop).symm r ↔
      ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r :=
    (ZMod.prodEquivPi s hcop).toEquiv.eq_symm_apply
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, heq]

lemma crt_coordinates_add_nat {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (j : ℕ) (i : ι) :
    ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) i =
      ZMod.castHom (Finset.dvd_prod_of_mem s (Finset.mem_univ i)) (ZMod (s i)) A +
        (j : ZMod (s i)) := by
  simp only [ZMod.prodEquivPi_apply, map_add, map_natCast]

lemma crtJointProbability_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) :
    0 ≤ crtJointProbability s hcop A N r := by
  unfold crtJointProbability residueProbability
  positivity

lemma crtJointProbability_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N) :
    ∑ r, crtJointProbability s hcop A N r = 1 := by
  unfold crtJointProbability
  calc
    _ = ∑ z : ZMod (∏ i, s i), residueProbability A N z :=
      (ZMod.prodEquivPi s hcop).symm.toEquiv.sum_comp (residueProbability A N)
    _ = 1 := residueProbability_sum A N hN

lemma crtJointProbability_totalVariation {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) :
    finiteTotalVariation (crtJointProbability s hcop A N) (crtUniform s) =
      residueTotalVariation A N := by
  unfold finiteTotalVariation crtJointProbability crtUniform residueTotalVariation
  congr 1
  exact (ZMod.prodEquivPi s hcop).symm.toEquiv.sum_comp
    (fun z => |residueProbability A N z - 1 / (∏ i, s i : ℕ)|)

theorem crt_kernel_totalVariation {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N)
    (K : (∀ i, ZMod (s i)) → β → ℝ)
    (hK : ∀ r y, 0 ≤ K r y) (hKsum : ∀ r, ∑ y, K r y = 1) :
    finiteTotalVariation (kernelTransport K (crtJointProbability s hcop A N))
      (kernelTransport K (crtUniform s)) ≤ (∏ i, s i : ℕ) / (2 * (N : ℝ)) := by
  apply (finiteTotalVariation_kernel K _ _ hK hKsum).trans
  rw [crtJointProbability_totalVariation]
  exact residueTotalVariation_le A N hN

theorem crt_random_projection_totalVariation {ι β J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] [Fintype J] [Nonempty J]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N)
    (F : (∀ i, ZMod (s i)) → J → β) :
    finiteTotalVariation
      (kernelTransport (finiteRandomKernel F) (crtJointProbability s hcop A N))
      (kernelTransport (finiteRandomKernel F) (crtUniform s)) ≤
        (∏ i, s i : ℕ) / (2 * (N : ℝ)) :=
  crt_kernel_totalVariation s hcop A N hN _ (finiteRandomKernel_nonneg F)
    (finiteRandomKernel_sum F)

end TwoPointCorrelations

end OAI
end U6_14

section U6_15
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

def shiftedDivisorCount (p a Y : ℕ) : ℕ :=
  ∑ v ∈ range Y, if p ∣ a + v then 1 else 0

lemma shiftedDivisorCount_eq_residueCount (p a Y : ℕ) [NeZero p] :
    shiftedDivisorCount p a Y = residueCount (a : ZMod p) Y 0 := by
  unfold shiftedDivisorCount residueCount
  simp only [← Nat.cast_add, ZMod.natCast_eq_zero_iff]

lemma shiftedDivisorCount_le (p a Y : ℕ) (hp : 0 < p) :
    (shiftedDivisorCount p a Y : ℝ) ≤ (Y : ℝ) / p + 1 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [shiftedDivisorCount_eq_residueCount]
  have hb := (abs_le.mp (residueCount_discrepancy (a : ZMod p) 0 Y)).2
  linarith

def coprimeExceptionCount (u d Y : ℕ) : ℕ :=
  ∑ v ∈ range Y, if ¬u.Coprime ((v + 1) * (v + 1 + d)) then 1 else 0

lemma coprimeExceptionCount_le_divisorCounts (u d Y : ℕ) (P : Finset ℕ)
    (hcover : ∀ p, Nat.Prime p → p ∣ u → p ∈ P) :
    coprimeExceptionCount u d Y ≤
      ∑ p ∈ P, (shiftedDivisorCount p 1 Y + shiftedDivisorCount p (1 + d) Y) := by
  unfold coprimeExceptionCount shiftedDivisorCount
  calc
    _ ≤ ∑ v ∈ range Y, ∑ p ∈ P,
        ((if p ∣ 1 + v then 1 else 0) + (if p ∣ 1 + d + v then 1 else 0)) := by
      apply sum_le_sum
      intro v _
      by_cases hv : u.Coprime ((v + 1) * (v + 1 + d))
      · calc
          _ = 0 := ite_eq_right (fun hnot => hnot hv)
          _ ≤ _ := Nat.zero_le _
      · simp only [hv, not_false_eq_true, ite_true]
        obtain ⟨p, hp, hpu, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hv
        have hpP := hcover p hp hpu
        have hsingle :
            ((if p ∣ 1 + v then 1 else 0) + (if p ∣ 1 + d + v then 1 else 0)) ≤
              ∑ p ∈ P, ((if p ∣ 1 + v then 1 else 0) +
                (if p ∣ 1 + d + v then 1 else 0)) :=
          single_le_sum (f := fun p : ℕ =>
            ((if p ∣ 1 + v then 1 else 0) + (if p ∣ 1 + d + v then 1 else 0) : ℕ))
            (fun _ _ => Nat.zero_le _) hpP
        apply le_trans _ hsingle
        rcases hp.dvd_mul.mp hpn with hpn | hpn
        · have ht : p ∣ 1 + v := by simpa only [Nat.add_comm] using hpn
          simp only [ht, ite_true]
          omega
        · have ht : p ∣ 1 + d + v := by
            convert hpn using 1
            omega
          simp only [ht, ite_true]
          omega
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      exact sum_add_distrib

theorem coprimeExceptionCount_bound (u d Y : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcover : ∀ p, Nat.Prime p → p ∣ u → p ∈ P) :
    (coprimeExceptionCount u d Y : ℝ) ≤
      2 * (Y : ℝ) * (∑ p ∈ P, 1 / (p : ℝ)) + 2 * P.card := by
  have hnat := coprimeExceptionCount_le_divisorCounts u d Y P hcover
  calc
    _ ≤ ∑ p ∈ P, ((shiftedDivisorCount p 1 Y : ℝ) +
        (shiftedDivisorCount p (1 + d) Y : ℝ)) := by exact_mod_cast hnat
    _ ≤ ∑ p ∈ P, (2 * (Y : ℝ) * (1 / (p : ℝ)) + 2) := by
      apply sum_le_sum
      intro p hp
      have h₁ := shiftedDivisorCount_le p 1 Y (hP p hp).pos
      have h₂ := shiftedDivisorCount_le p (1 + d) Y (hP p hp).pos
      calc
        _ ≤ ((Y : ℝ) / p + 1) + ((Y : ℝ) / p + 1) := add_le_add h₁ h₂
        _ = _ := by ring
    _ = _ := by rw [sum_add_distrib, mul_sum]; simp [mul_comm]

theorem coprimeExceptionDensity_bound (u d Y : ℕ) (hY : 0 < Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcover : ∀ p, Nat.Prime p → p ∣ u → p ∈ P) :
    (coprimeExceptionCount u d Y : ℝ) / Y ≤
      2 * (∑ p ∈ P, 1 / (p : ℝ)) + 2 * P.card / (Y : ℝ) := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  apply (div_le_iff₀ hY').mpr
  have hb := coprimeExceptionCount_bound u d Y P hP hcover
  convert hb using 1
  field_simp

end TwoPointCorrelations

end OAI
end U6_15

section U6_16
namespace OAI

namespace TwoPointCorrelations

open Finset Problem337
open scoped Classical

noncomputable def sieveGoldbachWeight (N p : ℕ) : ℝ :=
  goldbachSieveDensity N p / (1 - goldbachSieveDensity N p)

lemma sieve_goldbach_density_lt_one {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) :
    goldbachSieveDensity N p < 1 :=
  goldbachSieveDensity_prime_lt_one N p hp (fun _ => hN)

lemma sieve_goldbach_weight_pos {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) :
    0 < sieveGoldbachWeight N p :=
  div_pos (goldbachSieveDensity_prime_pos N p hp)
    (sub_pos.mpr (sieve_goldbach_density_lt_one hN hp))

lemma sieve_goldbach_one_add {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) :
    1 + sieveGoldbachWeight N p = (1 - goldbachSieveDensity N p)⁻¹ := by
  have h := ne_of_gt (sub_pos.mpr (sieve_goldbach_density_lt_one hN hp))
  unfold sieveGoldbachWeight
  field_simp
  ring

lemma sieve_goldbach_normalized {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) :
    sieveGoldbachWeight N p / (1 + sieveGoldbachWeight N p) =
      goldbachSieveDensity N p := by
  have h := ne_of_gt (sub_pos.mpr (sieve_goldbach_density_lt_one hN hp))
  rw [sieve_goldbach_one_add hN hp]
  unfold sieveGoldbachWeight
  field_simp

lemma sieve_goldbach_mean_le {N : ℕ} (hN : 2 ∣ N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, sieveGoldbachWeight N p / (1 + sieveGoldbachWeight N p) * Real.log p) ≤
      2 * (∑ p ∈ P, Real.log (p : ℝ) / p) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [sieve_goldbach_normalized hN (hP p hp), goldbachSieveDensity_prime N p (hP p hp)]
  have hpR : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)
  split_ifs <;> simp only [div_eq_mul_inv] <;>
    nlinarith [mul_nonneg (inv_nonneg.mpr hpR.le) hlog]

lemma sieve_goldbach_factor_ge {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) :
    (1 - 1 / (p : ℝ))⁻¹ ^ 2 * (if p ∣ N then 1 - 1 / (p : ℝ) else 1) ≤
      1 + sieveGoldbachWeight N p := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [sieve_goldbach_one_add hN hp, goldbachSieveDensity_prime N p hp]
  by_cases hdiv : p ∣ N
  · simp only [hdiv, ite_true]
    field_simp
    nlinarith
  · have hp2 : (2 : ℝ) < p := by
      have h : 2 < p := by
        have := hp.two_le
        by_contra hc
        have he : p = 2 := by omega
        exact hdiv (he ▸ hN)
      exact_mod_cast h
    have hp2ne : (p : ℝ) - 2 ≠ 0 := by linarith
    simp only [hdiv, ite_false, mul_one]
    have he : (1 - 1 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp
    have hd : (1 - 2 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 2) := by
      field_simp
    rw [he, hd, div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < p - 1))
      (by linarith : (0 : ℝ) < p - 2)).mpr
    nlinarith

end TwoPointCorrelations

end OAI
end U6_16

section U6_17
namespace OAI

namespace TwoPointCorrelations

lemma halasz_cubic_maximum {δ y L : ℝ} (hδ : 0≤δ) (hy : 0≤y) (hL : 0<L) :
    δ*y-y^3/((10^15:ℝ)*L^2)≤(10^9:ℝ)*δ^(3/2:ℝ)*L := by
  have hh := halasz_cubic_balance hδ hy (show 0<(10^6:ℝ)*L by positivity)
  have he : (1000:ℝ)*((10^6:ℝ)*L)^2=(10^15:ℝ)*L^2 := by ring
  rw [he] at hh
  have hn : 0≤y^3/(2000*((10^6:ℝ)*L)^2) := by positivity
  nlinarith

lemma halasz_log_cubic_identity {N L lam : ℝ} (hL : 0<L)
    (hy : 0<Real.log N) (hLlam : L=lam*Real.log N) :
    (-1/((10^15:ℝ)*lam^2))*Real.log N =
      -(Real.log N)^3/((10^15:ℝ)*L^2) := by
  have hlam : 0<lam := by nlinarith
  rw [hLlam]
  field_simp

end TwoPointCorrelations

end OAI
end U6_17

section U6_18
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_vinogradov_tail_fiber {k r N : ℕ}
    (x : Fin (k+r) → Fin N) (z : Fin r → Fin N) :
    ((halaszVinogradovFiber x k).filter
      (fun y => (fun i : Fin r => y (i.natAdd k)) = z)).card ≤ k.factorial := by
  classical
  let A := halaszVinogradovFiber x k
  let pre : (Fin (k+r) → Fin N) → (Fin k → Fin N) :=
    fun y i => y (i.castAdd r)
  let tail : (Fin (k+r) → Fin N) → (Fin r → Fin N) :=
    fun y i => y (i.natAdd k)
  let B := A.filter (fun y => tail y=z)
  change B.card ≤ k.factorial
  by_cases hb : B.Nonempty
  · obtain ⟨w,hw⟩ := hb
    have hinj : Set.InjOn pre (B : Set (Fin (k+r) → Fin N)) := by
      intro y hy v hv he
      have ht : tail y=tail v := (mem_filter.mp hy).2.trans (mem_filter.mp hv).2.symm
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact congrFun he j
      · exact congrFun ht j
    have hsub : B.image pre ⊆ halaszVinogradovFiber (pre w) k := by
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      apply mem_halaszVinogradovFiber.mpr
      intro j hj
      have hyA := (mem_filter.mp hy).1
      have hwA := (mem_filter.mp hw).1
      have ht : tail w=tail y := (mem_filter.mp hw).2.trans (mem_filter.mp hy).2.symm
      have hp := ((mem_halaszVinogradovFiber.mp hwA) j hj).symm.trans
        ((mem_halaszVinogradovFiber.mp hyA) j hj)
      rw [Fin.sum_univ_add,Fin.sum_univ_add] at hp
      have htail : (∑ i : Fin r, ((w (i.natAdd k)).val+1)^j) =
          ∑ i : Fin r, ((y (i.natAdd k)).val+1)^j := by
        apply sum_congr rfl
        intro i _
        rw [show w (i.natAdd k)=y (i.natAdd k) from congrFun ht i]
      rw [htail] at hp
      exact Nat.add_right_cancel hp
    calc
      B.card = (B.image pre).card := (card_image_of_injOn hinj).symm
      _ ≤ (halaszVinogradovFiber (pre w) k).card := card_le_card hsub
      _ ≤ k.factorial := halasz_vinogradov_fiber_card le_rfl _
  · simp only [not_nonempty_iff_eq_empty.mp hb,card_empty]
    exact Nat.zero_le _

theorem halasz_vinogradov_general_fiber {k r N : ℕ} (x : Fin (k+r) → Fin N) :
    (halaszVinogradovFiber x k).card ≤ N^r*k.factorial := by
  classical
  calc
    _ = ∑ z : Fin r → Fin N, ((halaszVinogradovFiber x k).filter
        (fun y => (fun i : Fin r => y (i.natAdd k)) = z)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _z : Fin r → Fin N, k.factorial :=
      sum_le_sum (fun z _ => halasz_vinogradov_tail_fiber x z)
    _ = _ := by simp

theorem halasz_vinogradov_initial_bound (k r N : ℕ) :
    halaszVinogradovCount (k+r) k N ≤ N^(k+2*r)*k.factorial := by
  classical
  unfold halaszVinogradovCount
  calc
    _ ≤ ∑ _x : Fin (k+r) → Fin N, N^r*k.factorial :=
      sum_le_sum (fun x _ => halasz_vinogradov_general_fiber x)
    _ = _ := by simp [← mul_assoc,← pow_add,show k+r+r=k+2*r by omega]

end TwoPointCorrelations

end OAI
end U6_18

section U6_19
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped ComplexConjugate

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

noncomputable def halaszVinogradovHaar (k : ℕ) : Measure (Fin k → AddCircle (1:ℝ)) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)

instance (k : ℕ) : IsProbabilityMeasure (halaszVinogradovHaar k) := by
  unfold halaszVinogradovHaar
  infer_instance

noncomputable def halaszVinogradovCharacter {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∏ j, fourier (m j) (α j)

lemma halasz_vinogradov_fourier_integral (n : ℤ) :
    (∫ x : AddCircle (1:ℝ), fourier n x ∂AddCircle.haarAddCircle) =
      if n=0 then (1:ℂ) else 0 := by
  by_cases hn : n=0
  · subst n
    simp
  · simp only [hn,ite_false]
    exact integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index hn (by norm_num))

theorem halasz_vinogradov_character_integral {k : ℕ} (m : Fin k → ℤ) :
    (∫ α, halaszVinogradovCharacter m α ∂halaszVinogradovHaar k) =
      if m=0 then (1:ℂ) else 0 := by
  unfold halaszVinogradovCharacter halaszVinogradovHaar
  rw [integral_fintype_prod_eq_prod]
  simp_rw [halasz_vinogradov_fourier_integral]
  by_cases hm : m=0
  · subst m
    simp
  · simp only [hm,ite_false]
    obtain ⟨j,hj⟩ : ∃ j, m j≠0 := by
      by_contra hn
      push Not at hn
      apply hm
      funext j
      exact hn j
    apply prod_eq_zero (mem_univ j)
    simp [hj]

lemma halasz_vinogradov_character_add {k : ℕ} (m n : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovCharacter (m+n) α =
      halaszVinogradovCharacter m α*halaszVinogradovCharacter n α := by
  simp only [halaszVinogradovCharacter,Pi.add_apply,fourier_add,prod_mul_distrib]

lemma halasz_vinogradov_character_neg {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovCharacter (-m) α = conj (halaszVinogradovCharacter m α) := by
  simp only [halaszVinogradovCharacter,Pi.neg_apply,fourier_neg,map_prod]

lemma halasz_vinogradov_character_continuous {k : ℕ} (m : Fin k → ℤ) :
    Continuous (halaszVinogradovCharacter m) := by
  unfold halaszVinogradovCharacter
  fun_prop

lemma halasz_vinogradov_character_integrable {k : ℕ} (m : Fin k → ℤ) :
    Integrable (halaszVinogradovCharacter m) (halaszVinogradovHaar k) := by
  exact (halasz_vinogradov_character_continuous m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma halasz_vinogradov_character_inner {k : ℕ} (m n : Fin k → ℤ) :
    (∫ α, halaszVinogradovCharacter m α*conj (halaszVinogradovCharacter n α)
      ∂halaszVinogradovHaar k) = if m=n then (1:ℂ) else 0 := by
  simp_rw [← halasz_vinogradov_character_neg,← halasz_vinogradov_character_add]
  rw [halasz_vinogradov_character_integral]
  simp only [← sub_eq_add_neg,sub_eq_zero]

end TwoPointCorrelations

end OAI
end U6_19

section U6_20
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem halasz_vinogradov_translate {s k : ℕ} (x y : Fin s → ℚ)
    (hpower : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∑ i, x i^j = ∑ i, y i^j)
    (c : ℚ) : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ∑ i, (x i+c)^j = ∑ i, (y i+c)^j := by
  intro j _hj hjk
  have hbinom (z : Fin s → ℚ) :
      (∑ i, (z i+c)^j) = ∑ m ∈ range (j+1),
        (∑ i, z i^m)*c^(j-m)*(Nat.choose j m:ℚ) := by
    simp only [add_pow]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    rw [← sum_mul,← sum_mul]
  rw [hbinom,hbinom]
  apply sum_congr rfl
  intro m hm
  have hmj : m ≤ j := by have := mem_range.mp hm; omega
  have he : (∑ i, x i^m) = ∑ i, y i^m := by
    by_cases hz : m=0
    · simp [hz]
    · exact hpower m (by omega) (hmj.trans hjk)
  rw [he]

theorem halasz_vinogradov_dilate {s k : ℕ} (x y : Fin s → ℚ)
    (hpower : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∑ i, x i^j = ∑ i, y i^j)
    (a : ℚ) : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ∑ i, (a*x i)^j = ∑ i, (a*y i)^j := by
  intro j hj hjk
  simp only [mul_pow,← mul_sum]
  rw [hpower j hj hjk]

theorem halasz_vinogradov_affine {s k : ℕ} (x y : Fin s → ℚ)
    (hpower : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∑ i, x i^j = ∑ i, y i^j)
    (a c : ℚ) : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ∑ i, (a*x i+c)^j = ∑ i, (a*y i+c)^j :=
  halasz_vinogradov_translate _ _ (halasz_vinogradov_dilate x y hpower a) c

end TwoPointCorrelations

end OAI
end U6_20

section U6_21
namespace OAI

namespace TwoPointCorrelations

open Finset

noncomputable def halaszPrimePowerReduction (p r : ℕ) :
    ZMod (p^(r+1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : r+1≠0)) (ZMod p)

lemma halasz_prime_power_unit_iff {p r : ℕ} [Fact p.Prime] (z : ZMod (p^(r+1))) :
    IsUnit z ↔ halaszPrimePowerReduction p r z≠0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p^(r+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hz : (z.val : ZMod (p^(r+1))) = z := ZMod.natCast_zmod_val z
  calc
    IsUnit z ↔ IsUnit (z.val : ZMod (p^(r+1))) := by rw [hz]
    _ ↔ ¬p∣z.val := ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)
    _ ↔ halaszPrimePowerReduction p r z≠0 := by
      have he : halaszPrimePowerReduction p r z = (z.val:ZMod p) := by
        calc
          _ = halaszPrimePowerReduction p r (z.val:ZMod (p^(r+1))) := congrArg _ hz.symm
          _ = _ := map_natCast _ _
      rw [he]
      exact (ZMod.natCast_eq_zero_iff _ _).not.symm

theorem halasz_prime_power_split_roots {p r k : ℕ} [Fact p.Prime]
    (x : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => halaszPrimePowerReduction p r (x i)))
    (z : ZMod (p^(r+1))) (hz : ∏ i, (z-x i)=0) : ∃ i, z=x i := by
  classical
  let φ := halaszPrimePowerReduction p r
  have hred : ∏ i, (φ z-φ (x i))=0 := by
    simpa only [map_prod,map_sub,map_zero] using congrArg φ hz
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hred
  have hi' : φ z=φ (x i) := sub_eq_zero.mp hi
  have hu : IsUnit (∏ j ∈ (univ:Finset (Fin k)).erase i, (z-x j)) := by
    apply IsUnit.prod_iff.mpr
    intro j hj
    apply (halasz_prime_power_unit_iff _).mpr
    change φ (z-x j)≠0
    rw [map_sub,hi',sub_ne_zero]
    intro he
    exact (mem_erase.mp hj).1 (hx he).symm
  have hfactor : (z-x i)*(∏ j ∈ (univ:Finset (Fin k)).erase i, (z-x j))=0 := by
    rw [mul_prod_erase univ (fun j => z-x j) (mem_univ i)]
    exact hz
  exact ⟨i,sub_eq_zero.mp (hu.mul_left_eq_zero.mp hfactor)⟩

end TwoPointCorrelations

end OAI
end U6_21

section U6_22
namespace OAI

namespace TwoPointCorrelations

open scoped ComplexConjugate
open Filter

noncomputable def productCharacters {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q * r) :=
  χ.changeLevel (Nat.dvd_mul_right q r) * ψ.changeLevel (Nat.dvd_mul_left r q)

def conjugateCharacter {q : ℕ} (χ : DirichletCharacter ℂ q) : DirichletCharacter ℂ q :=
  χ.ringHomComp (starRingEnd ℂ)

@[simp] lemma conjugateCharacter_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    conjugateCharacter χ n = conj (χ n) := rfl

lemma productCharacters_apply_nat {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    productCharacters χ ψ (n : ZMod (q * r)) = χ (n : ZMod q) * ψ (n : ZMod r) := by
  unfold productCharacters
  simp only [MulChar.coeToFun_mul, Pi.mul_apply]
  by_cases hcop : n.Coprime (q * r)
  · have hχ := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ
      (Nat.dvd_mul_right q r) hcop.isCoprime
    have hψ := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ
      (Nat.dvd_mul_left r q) hcop.isCoprime
    simpa only [Int.cast_natCast] using congrArg₂ (· * ·) hχ hψ
  · have hunit : ¬IsUnit (n : ZMod (q * r)) := by
      simpa only [ZMod.isUnit_iff_coprime] using hcop
    rw [MulChar.map_nonunit _ hunit, zero_mul]
    by_cases hnq : n.Coprime q
    · have hnr : ¬n.Coprime r := by
        intro hnr
        exact hcop (hnq.mul_right hnr)
      have hunitr : ¬IsUnit (n : ZMod r) := by
        simpa only [ZMod.isUnit_iff_coprime] using hnr
      rw [MulChar.map_nonunit ψ hunitr, mul_zero]
    · have hunitq : ¬IsUnit (n : ZMod q) := by
        simpa only [ZMod.isUnit_iff_coprime] using hnq
      rw [MulChar.map_nonunit χ hunitq, zero_mul]

noncomputable def twistByCharacter {q : ℕ} (f : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := f n * χ (n : ZMod q)

lemma characterTwist_productCharacters {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) (t : ℝ) (n : ℕ) :
    characterTwist (productCharacters χ ψ) t n =
      characterTwist χ t n * ψ (n : ZMod r) := by
  unfold characterTwist
  rw [productCharacters_apply_nat]
  ring

lemma squaredDistance_twistByCharacter {q r : ℕ} (f : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ r) (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) :
    squaredDistance (TwoPointCorrelations.twistByCharacter f ψ) (characterTwist χ t) N =
      squaredDistance f (characterTwist (productCharacters χ (conjugateCharacter ψ)) t) N := by
  unfold squaredDistance
  apply Finset.sum_congr rfl
  intro p hp
  rw [characterTwist_productCharacters]
  simp only [TwoPointCorrelations.twistByCharacter, map_mul, conjugateCharacter_apply, Complex.conj_conj]
  congr 2
  congr 1
  ring

lemma UniformlyNonpretentious.twistByCharacter {r : ℕ} {f : ℕ → ℂ}
    (hf : UniformlyNonpretentious f) (ψ : DirichletCharacter ℂ r) (hr : 0 < r) :
    UniformlyNonpretentious (TwoPointCorrelations.twistByCharacter f ψ) := by
  intro q hq χ K
  filter_upwards [hf (q * r) (Nat.mul_pos hq hr)
    (productCharacters χ (conjugateCharacter ψ)) K] with N hN
  intro t ht
  rw [squaredDistance_twistByCharacter]
  exact hN t ht

lemma OneBounded.twistByCharacter {q : ℕ} {f : ℕ → ℂ}
    (hf : OneBounded f) (χ : DirichletCharacter ℂ q) : OneBounded (TwoPointCorrelations.twistByCharacter f χ) := by
  intro n hn
  unfold TwoPointCorrelations.twistByCharacter
  rw [norm_mul]
  exact (mul_le_mul (hf n hn) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq
    (by norm_num)

lemma Multiplicative.twistByCharacter {q : ℕ} {f : ℕ → ℂ}
    (hf : Multiplicative f) (χ : DirichletCharacter ℂ q) :
    Multiplicative (TwoPointCorrelations.twistByCharacter f χ) := by
  intro m n hm hn hcop
  simp only [TwoPointCorrelations.twistByCharacter, hf m n hm hn hcop, Nat.cast_mul, map_mul]
  ring

end TwoPointCorrelations

end OAI
end U6_22

section U6_23
namespace OAI

namespace TwoPointCorrelations

open scoped BigOperators
open MeasureTheory

noncomputable def additiveCharacter (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def shortExponentialSum (b : ℕ → ℂ) (H : ℕ) (α y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.floor y + 1) (Nat.floor (y + (H : ℝ))),
    b n * additiveCharacter α n

noncomputable def shortExponentialIntegral (b : ℕ → ℂ) (X H : ℕ) (α : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(X : ℝ), ‖shortExponentialSum b H α y‖

noncomputable def mrtModulusCutoff (X H : ℕ) : ℝ :=
  min ((Real.log (X : ℝ)) ^ (1 / (125 : ℝ))) ((Real.log (H : ℝ)) ^ (5 : ℕ))

noncomputable def mrtShortError (X H : ℕ) : ℝ :=
  Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) +
    (Real.log (X : ℝ)) ^ (-1 / (700 : ℝ))

def MRTDistanceLowerBound (b : ℕ → ℂ) (X H : ℕ) (M : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ mrtModulusCutoff X H →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
      M ≤ squaredDistance b (characterTwist χ t) X

def MRTShortExponentialInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X →
    ∀ (b : ℕ → ℂ), Multiplicative b → OneBounded b →
      ∀ M : ℝ, MRTDistanceLowerBound b X H M → ∀ α : ℝ,
        shortExponentialIntegral b X H α ≤
          C * (H : ℝ) * (X : ℝ) * (Real.exp (-M / 20) + mrtShortError X H)

def MRTLiouvilleShortInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X → ∀ α : ℝ,
    shortExponentialIntegral liouville X H α ≤
      C * (H : ℝ) * (X : ℝ) * mrtShortError X H

theorem UniformlyNonpretentious.bounded_moduli {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (P : Finset ℕ) (Q : ℕ) (K : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ q : ℕ, 0 < q → q ≤ Q →
      ∀ (χ : DirichletCharacter ℂ q) (b : ℕ → ℂ), OneBounded b →
        (∀ p, Nat.Prime p → p ∉ P → b p = f p) →
        ∀ t : ℝ, |t| ≤ (N : ℝ) → K ≤ squaredDistance b (characterTwist χ t) N := by
  classical
  let ι := (Σ q : Fin Q, DirichletCharacter ℂ (q.val + 1))
  have hfamily := hfnp.finite_family (ι := ι) hf P
    (fun i => i.1.val + 1) (fun _ => Nat.succ_pos _) (fun i => i.2) K
  filter_upwards [hfamily] with N hN
  intro q hq hqQ χ b hb heq t ht
  cases q with
  | zero => omega
  | succ q =>
      exact hN ⟨⟨q, Nat.lt_of_succ_le hqQ⟩, χ⟩ b hb heq t ht

theorem UniformlyNonpretentious.eventually_mrt_lower_bound {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (P : Finset ℕ) (H : ℕ) (M : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ b : ℕ → ℂ, OneBounded b →
      (∀ p, Nat.Prime p → p ∉ P → b p = f p) → MRTDistanceLowerBound b N H M := by
  have hfinite := hfnp.bounded_moduli hf P (Nat.ceil ((Real.log (H : ℝ)) ^ (5 : ℕ))) M
  filter_upwards [hfinite] with N hN
  intro b hb heq q hq hqCutoff χ t ht
  have hqQ : q ≤ Nat.ceil ((Real.log (H : ℝ)) ^ (5 : ℕ)) := by
    exact_mod_cast hqCutoff.trans ((min_le_right _ _).trans (Nat.le_ceil _))
  exact hN q hq hqQ χ b hb heq t ht

theorem MRTShortExponentialInput.normalized (hMRT : MRTShortExponentialInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X →
      ∀ (b : ℕ → ℂ), Multiplicative b → OneBounded b →
        ∀ M : ℝ, MRTDistanceLowerBound b X H M → ∀ α : ℝ,
          shortExponentialIntegral b X H α / ((H : ℝ) * (X : ℝ)) ≤
            C * (Real.exp (-M / 20) + mrtShortError X H) := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨C, hC, ?_⟩
  intro X H hH hX b hmult hbounded M hM α
  have hHp : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  apply (div_le_iff₀ (mul_pos hHp hXp)).mpr
  convert hbound X H hH hX b hmult hbounded M hM α using 1
  ring

theorem MRTShortExponentialInput.finite_prime_changes
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f) (P : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ), 10 ≤ H → ∀ M : ℝ,
      ∀ᶠ N : ℕ in Filter.atTop, ∀ b : ℕ → ℂ,
        Multiplicative b → OneBounded b →
        (∀ p, Nat.Prime p → p ∉ P → b p = f p) → ∀ α : ℝ,
          shortExponentialIntegral b N H α / ((H : ℝ) * (N : ℝ)) ≤
            C * (Real.exp (-M / 20) + mrtShortError N H) := by
  obtain ⟨C, hC, hbound⟩ := hMRT.normalized
  refine ⟨C, hC, ?_⟩
  intro H hH M
  filter_upwards [hfnp.eventually_mrt_lower_bound hf P H M,
    Filter.eventually_ge_atTop H] with N hN hHN
  intro b hmult hb heq α
  exact hbound N H hH hHN b hmult hb M (hN b hb heq) α

end TwoPointCorrelations

end OAI
end U6_23
