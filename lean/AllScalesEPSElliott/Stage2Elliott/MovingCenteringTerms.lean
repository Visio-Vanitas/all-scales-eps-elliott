import AllScalesEPSElliott.Stage2Elliott.MovingCenteringFibers
import AllScalesEPSElliott.TruncatedPadding.NonCoprimeError
import AllScalesEPSElliott.Stage2Elliott.CaseOneProgression
import AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

def signedPhase (f g : ℕ → ℂ) (z : ℕ) := (-1:ℂ)^z.primeFactors.card * extractionPhase f g z

def scalarPrefix (G : Stage2Graph.Data) (f g : ℕ → ℂ) (Y z : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 Y, if (v:ZMod G.l)=(G.b:ZMod G.l)*z then f v*g (v+G.h*z) else 0

def rawTerm (G : Stage2Graph.Data) (f g : ℕ → ℂ) (j q t z : ℕ) : ℂ :=
  (G.T j:ℂ)⁻¹ * (u q:ℂ) * (-1:ℂ)^z.primeFactors.card * (z:ℂ)⁻¹ *
    extractionPhase f g ((t*z)*q) * G.dilationSum f g ⌊G.T j⌋₊ (q*t) z

def mainTerm (G : Stage2Graph.Data) (f g : ℕ → ℂ) (j q t z : ℕ) : ℂ :=
  (G.T j:ℂ)⁻¹ * (u q:ℂ) * (‖f (q*t)*g (q*t)‖:ℂ) * (signedPhase f g z/z) *
    G.scalarPrefix f g (⌊G.T j⌋₊/(q*t)) z

def graphPhase (f g : ℕ → ℂ) (d q : ℕ) := extractionPhase f g (d*q)

theorem binCorrelation_raw_terms (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) (j : ℕ) :
    G.binCorrelation j (graphPhase f g) f g false =
      ∑ e ∈ G.binPairs j, ∑ t ∈ e.1.divisors, G.rawTerm f g j e.2 t (e.1/t) := by
  simp only [binCorrelation,Bool.false_eq_true,false_and,↓reduceIte]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  rintro ⟨d,q⟩ he
  rw [G.centered_term_expansion ha he]
  simp only [mul_sum]
  apply sum_congr rfl
  intro t ht
  have hdt := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ht)
  dsimp only [rawTerm,graphPhase]
  rw [hdt]
  ring

private def atPos (f : ℕ → ℂ) (n : ℕ) : ℂ := if n=0 then 0 else f n

private theorem atPos_mult (f : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) :
    (∀ n, ‖atPos f n‖ ≤ 1) ∧
    ∀ a b : ℕ, a.Coprime b → atPos f (a*b)=atPos f a*atPos f b := by
  constructor
  · intro n
    by_cases hn : n=0 <;> simp [atPos,hn,hf.2.1,Nat.pos_of_ne_zero]
  · intro a b h
    by_cases ha : a=0
    · simp [atPos,ha]
    by_cases hb : b=0
    · simp [atPos,hb]
    simp [atPos,ha,hb,hf.2.2 _ _ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) h]

private theorem gated_defect (G : Stage2Graph.Data) (f g : ℕ → ℂ)
    (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g) (N r z : ℕ)
    (hr : 0 < r) (hY : 0 < N/r) {U : ℝ} (hU : 0 < U) (hYU : U ≤ (↑(N/r):ℝ))
    (hpU : ∀ p ∈ r.primeFactors, U ≤ p) :
    ‖G.dilationSum f g N r z - (f r*g r)*G.scalarPrefix f g (N/r) z‖ ≤
      (N/r:ℕ) * (8*r.primeFactors.card/U) := by
  let Y := N/r
  let w := G.h*z
  let defect (v : ℕ) := f (r*v)*g (r*(v+w)) - (f r*g r)*(f v*g (v+w))
  have he := nonCoprimeDefect_absolute (atPos f) (atPos g) w hr.ne' hY
    (atPos_mult f hf).1 (atPos_mult g hg).1 (atPos_mult f hf).2 (atPos_mult g hg).2
  have hz (i : ℕ) : i+1+w ≠ 0 := by omega
  simp only [atPos,hr.ne',Nat.add_one_ne_zero,mul_eq_zero,
    or_self,↓reduceIte,hz] at he
  change (∑ i ∈ range Y, ‖defect (i+1)‖)/(Y:ℝ) ≤ _ at he
  rw [div_le_iff₀ (by exact_mod_cast hY : 0 < (Y:ℝ))] at he
  have hsum : (∑ v ∈ Icc 1 Y, ‖defect v‖) = ∑ i ∈ range Y, ‖defect (i+1)‖ := by
    rw [← Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [add_comm]
  have hdiff : ‖G.dilationSum f g N r z - (f r*g r)*G.scalarPrefix f g Y z‖ ≤
      ∑ v ∈ Icc 1 Y, ‖defect v‖ := by
    rw [dilationSum,scalarPrefix,mul_sum,← sum_sub_distrib]
    refine (norm_sum_le ..).trans (sum_le_sum ?_)
    intro v _
    by_cases hv : (v:ZMod G.l) = (G.b:ZMod G.l)*z <;> simp [hv,defect,w]
  have hby : (∑ p ∈ r.primeFactors, (1/(p:ℝ)+1/(Y:ℝ))) ≤ r.primeFactors.card*(1/U+1/U) := by
    calc
      _ ≤ ∑ _p ∈ r.primeFactors, (1/U+1/U) := sum_le_sum fun p hp =>
        add_le_add (one_div_le_one_div_of_le hU (hpU p hp)) (one_div_le_one_div_of_le hU hYU)
      _ = _ := by simp [mul_add]
  rw [hsum] at hdiff
  apply (hdiff.trans he).trans
  calc
    _ ≤ (4*(r.primeFactors.card*(1/U+1/U)))*(Y:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hby (by norm_num)) (Nat.cast_nonneg _)
    _ = _ := by ring


theorem extraction_error_term (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q t z : ℕ} (he : (d,q) ∈ G.binPairs j) (htz : t*z=d)
    (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    {U E : ℝ} (hU : 0 < U) (hY : U ≤ (↑(⌊G.T j⌋₊/(q*t)):ℝ))
    (hp : ∀ p ∈ (q*t).primeFactors, U ≤ p) (hcard : 8*((q*t).primeFactors.card:ℝ)/U ≤ E) :
    ‖G.rawTerm f g j q t z - G.mainTerm f g j q t z‖ ≤ u q/((d*q:ℕ):ℝ)*E := by
  obtain ⟨hd,hq,hqd,_⟩ := G.binPair_factors ha he
  have ht : t ≠ 0 := fun h => hd.ne_zero (by simpa [h] using htz.symm)
  have hz : z ≠ 0 := fun h => hd.ne_zero (by simpa [h] using htz.symm)
  have hr : 0 < q*t := Nat.mul_pos hq (Nat.pos_of_ne_zero ht)
  have hc : (q*t).Coprime z := Nat.coprime_mul_iff_left.mpr
    ⟨hqd.of_dvd_right (htz ▸ dvd_mul_left ..), Nat.coprime_of_squarefree_mul (htz ▸ hd)⟩
  let Y := ⌊G.T j⌋₊/(q*t)
  have hy : 0 < Y := by exact_mod_cast hU.trans_le hY
  have hden : 0 < G.T j := mul_pos ((exp_pos _).trans_le ha.2.1) (exp_pos _)
  let c := (G.T j:ℂ)⁻¹*(u q:ℂ)*(-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹*
    extractionPhase f g ((q*t)*z)
  have hid : G.rawTerm f g j q t z - G.mainTerm f g j q t z =
      c*(G.dilationSum f g ⌊G.T j⌋₊ (q*t) z - (f (q*t)*g (q*t))*G.scalarPrefix f g Y z) := by
    unfold rawTerm mainTerm c signedPhase
    rw [show (t*z)*q=(q*t)*z by ring, mul_sub]
    congr 1
    rw [show _ * (_ * _) = (G.T j:ℂ)⁻¹*(u q:ℂ)*(-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹*
      (extractionPhase f g ((q*t)*z)*(f (q*t)*g (q*t)))*G.scalarPrefix f g Y z by ring,
      extractionPhase_split f g hf hg hr (Nat.pos_of_ne_zero hz) hc]
    ring
  have hu : 0 ≤ u q := by unfold u; positivity
  have hcn : ‖c‖ ≤ (G.T j)⁻¹*u q*(z:ℝ)⁻¹ := by
    simp only [c,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,norm_inv,
      Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hden,abs_of_nonneg hu]
    exact mul_le_of_le_one_right (by positivity) (by rw [extractionPhase,norm_star]; apply norm_sgn0_le_one)
  have hfloor : (Y:ℝ) ≤ G.T j / (q*t:ℕ) :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hden.le) (Nat.cast_nonneg _))
  have hE : 0 ≤ E := le_trans (by positivity) hcard
  rw [hid,norm_mul]
  calc
    _ ≤ ((G.T j)⁻¹*u q*(z:ℝ)⁻¹) * ((Y:ℝ)*E) :=
      mul_le_mul hcn ((gated_defect G f g hf hg _ _ _ hr hy hU hY hp).trans
        (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _))) (norm_nonneg _) (by positivity)
    _ ≤ ((G.T j)⁻¹*u q*(z:ℝ)⁻¹) * ((G.T j / (q*t:ℕ))*E) := by gcongr
    _ = _ := by rw [← htz]; push_cast; field_simp

end
end AllScalesEPSElliott.Stage2Graph.Data
