import AllScalesEPSElliott.Stage2Elliott.ArithmeticGraph
import AllScalesEPSElliott.TruncatedPadding.PrimeBands
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real Filter
noncomputable section

def spectralRowBound (G : Stage2Graph.Data) : ℝ :=
  (G.K/G.L) * (5:ℝ)^(400*log G.L) * (8*G.W)^G.J

def maxStep (G : Stage2Graph.Data) := ⌊exp (102*G.L)⌋₊

theorem spectral_supply_bounds (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 1 ≤ G.W) : 1 ≤ G.S ∧ G.W^G.J ≤ G.V ∧ 1 ≤ G.V ∧
      (G.J:ℝ) ≤ log G.L ∧ (G.bins.card:ℝ) ≤ 101*G.L/G.η := by
  have hS : 1 ≤ G.S := one_le_prod₀ (fun p _ => by
    change (1:ℝ) ≤ 1+4/p
    exact le_add_of_nonneg_right (by positivity))
  have hmass := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have hV : G.W^G.J ≤ G.V := by
    rw [← show (∏ _i : Fin G.J, G.W) = G.W^G.J by simp]
    exact prod_le_prod₀ (fun _ _ => zero_le_one.trans hW) (fun i _ => (hmass i).1)
  have hJ := (ha.2.2.2.2.2.2.2.2.2.2.1).trans (div_le_self (log_nonneg ha.1) (by linarith only [hW]))
  refine ⟨hS,hV,(one_le_pow₀ hW).trans hV,hJ,?_⟩
  have hη : 0 < G.η := exp_pos _
  have hη1 : G.η ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hL := ha.1
  have hm : 1 ≤ G.L/G.η := (one_le_div hη).mpr (hη1.trans hL)
  have h0 : 0 ≤ 100*G.L/G.η := div_nonneg (by linarith only [hL]) hη.le
  simp only [bins,Nat.card_Icc,Nat.sub_zero,Nat.cast_add_one]
  have hf := Nat.floor_le h0
  rw [mul_div_assoc] at hf ⊢
  rw [mul_div_assoc (101:ℝ)]
  linarith only [hf,hm]

private theorem row_bound_eventually {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.W = W → G.Admissible A →
      G.spectralRowBound ≤ exp (L/2) := by
  let c := 4+400*log 5+log (8*W)
  have hw : 1 ≤ 8*W := by linarith only [hW]
  have hc : 0 < c := by dsimp [c]; linarith only [log_nonneg hw,log_nonneg (by norm_num : (1:ℝ)≤5)]
  have ht := (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).bound
    (show 0 < 1/(2*c) by positivity)
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with L ht hL G A hGL hGW ha
  have hJ := (G.spectral_supply_bounds ha (by rw [hGW]; linarith only [hW])).2.2.2.1
  rw [hGL] at hJ
  simp only [rpow_one,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL),abs_of_nonneg (zero_le_one.trans hL)] at ht
  have ht' : c*log L ≤ L/2 := by
    rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)] at ht
    linarith only [ht]
  have hWpos : 0 < 8*W := zero_lt_one.trans_le hw
  have hh : (8*W)^G.J = exp (G.J*log (8*W)) := by rw [exp_nat_mul,exp_log hWpos]
  unfold spectralRowBound K
  rw [hGL,hGW,hh,rpow_def_of_pos (by norm_num : (0:ℝ)<5)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_self (exp_nonneg _) hL) (exp_nonneg _)) (exp_nonneg _)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  dsimp [c] at ht'
  linarith only [ht',hJ,mul_le_mul_of_nonneg_right hJ (log_nonneg hw)]

private theorem step_le (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j : ℕ} (hj : j ∈ G.bins) (e : ℕ × ℕ) (he : e ∈ G.binPairs j) :
    G.h * e.2 * e.1 ≤ G.maxStep := by
  have hL := ha.1
  have hη : 0 < G.η := exp_pos _
  have hη1 : G.η ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hjle : (j:ℝ)*G.η ≤ 100*G.L := (le_div_iff₀ hη).mp
    ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity)))
  have hq := (mem_filter.mp he).2.2.2
  have hpos : 0 < ((e.1*e.2:ℕ):ℝ) ∨ ((e.1*e.2:ℕ):ℝ) = 0 :=
    (Nat.cast_nonneg (α:=ℝ) (e.1*e.2)).lt_or_eq.imp_right Eq.symm
  rcases hpos with hp | hz
  · have hlog := (log_lt_iff_lt_exp hp).mp hq
    rw [Nat.cast_add_one,add_mul,one_mul] at hlog
    have hh : (G.h:ℝ) ≤ exp G.L := (ha.2.2.2.1).trans ((by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL (by norm_num : (1/100:ℝ)≤1) :
      G.L^(1/100:ℝ) ≤ G.L).trans (by linarith only [add_one_le_exp G.L]))
    apply Nat.le_floor
    push_cast
    calc
      _ = (G.h:ℝ) * ((e.1 * e.2 : ℕ):ℝ) := by push_cast; ring
      _ ≤ exp G.L * exp (j*G.η+G.η) := mul_le_mul hh hlog.le hp.le (exp_nonneg _)
      _ ≤ _ := by rw [←exp_add,exp_le_exp]; linarith only [hL,hjle,hη1]
  · have hz' : e.1*e.2 = 0 := by exact_mod_cast hz
    rw [mul_right_comm,mul_assoc,hz',mul_zero]
    exact Nat.zero_le _

/-- All boundary and exceptional-origin terms in the overlapping block comparison. -/
theorem block_error_scale {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.W = W → 1000 ≤ A →
      G.Admissible A → ∀ j ∈ G.bins,
      let N := ⌊G.T j⌋₊
      0 < G.M ∧ G.M ≤ N ∧ (∀ e ∈ G.binPairs j, G.h*e.2*e.1 ≤ G.maxStep) ∧
        G.spectralRowBound * ((G.maxStep:ℝ)/G.M + 2*(G.M:ℝ)/N + 1/G.T j +
          2*exp (-(2*⌊L⌋₊:ℕ):ℝ)) ≤ 5*exp (-L/2) := by
  filter_upwards [row_bound_eventually hW,eventually_ge_atTop (110:ℝ)] with L hD hL G A hGL hGW hA ha j hj
  let N := ⌊G.T j⌋₊
  have h1 : 1 ≤ L := by linarith only [hL]
  have he2 : 2 ≤ exp L := by linarith only [add_one_le_exp L,hL]
  have hp := zero_lt_one.trans_le h1
  have hMlo : exp (103*L) ≤ (G.M:ℝ) := hGL ▸ Nat.le_ceil _
  have hMpos : 0 < (G.M:ℝ) := (exp_pos _).trans_le hMlo
  have hMhi : (G.M:ℝ) ≤ exp (104*L) := by
    have hceil := Nat.ceil_lt_add_one (exp_nonneg (103*L))
    have hr : 1 ≤ exp (103*L) := one_le_exp (by positivity)
    have hh := mul_le_mul_of_nonneg_left he2 (exp_nonneg (103*L))
    rw [← exp_add,show 103*L+L=104*L by ring] at hh
    change (⌈exp (103*G.L)⌉₊ : ℝ) ≤ _
    rw [hGL]
    linarith only [hceil,hr,hh]
  have hx := ha.2.1
  rw [hGL] at hx
  have hT : exp (107*L) ≤ G.T j := by
    have hh : 107*L ≤ L^A := by
      refine (by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hp.le,hL] : 107*L ≤ L^2).trans ?_
      simpa using rpow_le_rpow_of_exponent_le h1 (by linarith only [hA] : (2:ℝ)≤A)
    apply ((exp_le_exp.mpr hh).trans hx).trans
    exact le_mul_of_one_le_right ((exp_pos _).trans_le hx).le (one_le_exp (by unfold η; positivity))
  have hNlo : exp (106*L) ≤ (N:ℝ) := by
    have hr := mul_le_mul_of_nonneg_left he2 (exp_nonneg (106*L))
    rw [← exp_add,show 106*L+L=107*L by ring] at hr
    have ho : 1 ≤ exp (106*L) := one_le_exp (by positivity)
    have hfl := Nat.lt_floor_add_one (G.T j)
    change G.T j < (N:ℝ)+1 at hfl
    linarith only [hfl,hT,hr,ho]
  have hN := (exp_pos _).trans_le hNlo
  have hTf := (exp_pos _).trans_le hT
  have hR : (G.maxStep:ℝ) ≤ exp (102*L) := by change (⌊exp (102*G.L)⌋₊:ℝ) ≤ _; rw [hGL]; exact Nat.floor_le (exp_nonneg _)
  have hb₁ : (G.maxStep:ℝ)/G.M ≤ exp (-L) := by
    refine (div_le_div₀ (exp_nonneg _) hR (exp_pos _) hMlo).trans_eq ?_
    rw [← exp_sub]; congr 1; ring
  have hb₂ : (G.M:ℝ)/N ≤ exp (-L) := by
    apply (div_le_div₀ (exp_nonneg _) hMhi (exp_pos _) hNlo).trans
    rw [←exp_sub,exp_le_exp]; linarith only [hL]
  have hb₃ : 1/G.T j ≤ exp (-L) := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr (by linarith only [hL])).trans hT)
  have hb₄ : 2*exp (-(2*⌊L⌋₊:ℕ):ℝ) ≤ exp (-L) := by
    rw [← le_div_iff₀ (exp_pos _),← exp_sub]
    push_cast
    have hf := Nat.lt_floor_add_one L
    exact (by linarith only [add_one_le_exp (1:ℝ)] : 2 ≤ exp 1).trans
      (exp_le_exp.mpr (by linarith only [hL,hf]))
  refine ⟨by exact_mod_cast hMpos,by exact_mod_cast (hMhi.trans ((exp_le_exp.mpr
    (by linarith only [hL] : 104*L≤106*L)).trans hNlo)), G.step_le ha hj,?_⟩
  have hd := hD G hGL hGW ha
  change G.spectralRowBound * ((G.maxStep:ℝ)/G.M + 2*(G.M:ℝ)/N + 1/G.T j +
    2*exp (-(2*⌊L⌋₊:ℕ):ℝ)) ≤ _
  calc
    _ ≤ exp (L/2) * (5*exp (-L)) := by
      apply mul_le_mul hd _ (by positivity) (exp_nonneg _)
      rw [mul_div_assoc]
      linarith only [hb₁,hb₂,hb₃,hb₄]
    _ = _ := by rw [mul_left_comm,← exp_add]; congr 2; ring

end
end AllScalesEPSElliott.Stage2Graph.Data
