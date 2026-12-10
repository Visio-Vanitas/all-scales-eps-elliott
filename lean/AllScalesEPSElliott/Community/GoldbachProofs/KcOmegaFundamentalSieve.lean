import Mathlib

set_option Elab.async false

/-!
Vendored from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0 License)
Upstream path: `lean/Conjectures/Goldbach/KcOmegaFundamentalSieve.lean`
Upstream commit: `b8f12b89085a8e17c41dca5b8c5e281e3284838a`
-/
namespace Aux
open Real Finset
private abbrev mlml := @mul_le_mul_of_nonneg_left
private abbrev mlmr := @mul_le_mul_of_nonneg_right
private abbrev dldr := @div_le_div_of_nonneg_right
private abbrev slsn := @Finset.sum_le_sum_of_subset_of_nonneg
private abbrev mnn := @mul_nonneg
private abbrev NP := Nat.Prime
private abbrev ncn := @Nat.cast_nonneg
private abbrev pnn := @pow_nonneg
private abbrev enn := @Real.exp_nonneg
private abbrev lpos := @Real.log_pos
private abbrev lll := @Real.log_le_log
private lemma mfmp {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} (h : a ∈ s.filter p) : a ∈ s ∧ p a := Finset.mem_filter.mp h
private lemma mfmpr {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} (h : a ∈ s ∧ p a) : a ∈ s.filter p := Finset.mem_filter.mpr h
private lemma mrmp {n a : ℕ} (h : a ∈ Finset.range n) : a < n := Finset.mem_range.mp h
private lemma mrmpr {n a : ℕ} (h : a < n) : a ∈ Finset.range n := Finset.mem_range.mpr h
open scoped BigOperators Classical
private lemma log_two_gt_half : (1 / 2:ℝ) < log 2:=by
  have h1 : exp (1 / 2:ℝ) ^ 2 < 2 ^ 2:=by rw [← exp_nat_mul];norm_num;linarith [exp_one_lt_d9]
  have h2 : exp (1 / 2:ℝ) < 2:=by nlinarith [exp_pos (1 / 2:ℝ)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
private lemma log_four_le_two : log 4 ≤ 2:=by
  rw [log_le_iff_le_exp (by norm_num)]
  have h1 : (2.71:ℝ) < exp 1:=by linarith [exp_one_gt_d9]
  have h2 : (2.71:ℝ) ^ 2 < exp 1 ^ 2:=pow_lt_pow_left₀ h1 (by norm_num) (by norm_num);rw [← exp_nat_mul] at h2;norm_num at h2 ⊢;linarith
private lemma sum_prime_log_le (x:ℝ) (hx : 0 ≤ x) :
    ∑ p ∈ (range (Nat.floor x+1)).filter NP,log (p:ℝ) ≤ 2*x:=by
  have h1:=Chebyshev.theta_le_log4_mul_x hx
  have h2 : Chebyshev.theta x=∑ p ∈ (range (Nat.floor x+1)).filter NP,log (p:ℝ):=by
    rw [Chebyshev.theta_eq_sum_Icc]
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter,mem_Icc,mem_range]
    constructor
    · rintro ⟨⟨_,hp⟩,hpr⟩
      exact ⟨by omega,hpr⟩
    · rintro ⟨hp,hpr⟩
      exact ⟨⟨Nat.zero_le p,by omega⟩,hpr⟩
  rw [← h2];exact h1.trans (mlmr log_four_le_two hx)
private lemma spldi (a b:ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∑ p ∈ (range (Nat.floor b+1)).filter (fun p : ℕ => p.Prime∧a < (p:ℝ)),log (p:ℝ) / (p:ℝ) ≤ 2*(b / a):=by
  have hb0 : 0 ≤ b:=by linarith
  have h1 : ∑ p ∈ (range (Nat.floor b+1)).filter (fun p : ℕ => p.Prime∧a < (p:ℝ)),log (p:ℝ) / (p:ℝ) ≤ ∑ p ∈ (range (Nat.floor b+1)).filter (fun p : ℕ => p.Prime∧a < (p:ℝ)),log (p:ℝ) / a:=by
    apply sum_le_sum
    intro p hp;rcases mfmp hp with ⟨_,hpr,hpa⟩;have hlog0 : 0 ≤ log (p:ℝ):=log_nonneg (by exact_mod_cast hpr.one_le);exact div_le_div_of_nonneg_left hlog0 ha hpa.le
  rw [← sum_div] at h1
  have hsub : (range (Nat.floor b+1)).filter (fun p : ℕ => p.Prime∧a < (p:ℝ)) ⊆ (range (Nat.floor b+1)).filter NP:=by intro p hp;rcases mfmp hp with ⟨hr,hpr,_⟩;exact mfmpr ⟨hr,hpr⟩
  have h2 : ∑ p ∈ (range (Nat.floor b+1)).filter (fun p : ℕ => p.Prime∧a < (p:ℝ)),log (p:ℝ) ≤ ∑ p ∈ (range (Nat.floor b+1)).filter NP,log (p:ℝ):=slsn hsub fun p hp _ =>
      log_nonneg (by exact_mod_cast (mfmp hp).2.one_le)
  have h3:=h2.trans (sum_prime_log_le b hb0)
  calc
    ∑ p ∈ (range (Nat.floor b+1)).filter (fun p : ℕ => p.Prime∧a < (p:ℝ)),log (p:ℝ) / (p:ℝ)
        ≤ (∑ p ∈ (range (Nat.floor b+1)).filter (fun p : ℕ => p.Prime∧a < (p:ℝ)),log (p:ℝ)) / a:=h1
    _ ≤ (2*b) / a:=dldr h3 ha.le
    _=2*(b / a):=by ring
private lemma inv_le_log_succ_div (x:ℝ) (hx : 0 < x) :
    1 / (x+1) ≤ log ((x+1) / x):=by
  have hx1 : 0 < x+1:=by linarith
  have h1 : 1 - x / (x+1) ≤ log ((x+1) / x):=by have hlog:=Real.one_sub_inv_le_log_of_pos (div_pos hx1 hx);simpa [inv_div] using hlog
  have heq : 1 - x / (x+1)=1 / (x+1):=by field_simp [hx1.ne'];ring
  linarith
private lemma sum_inv_shifted_le_log (c:ℝ) (hc : 0 < c) (K:ℕ) :
    ∑ k ∈ range K,(1:ℝ) / (c+(k:ℝ)+1) ≤ log ((c+(K:ℝ)) / c):=by
  induction K with
  | zero =>
    simp [div_self hc.ne']
  | succ K ih =>
    rw [sum_range_succ]
    have hck : 0 < c+(K:ℝ):=by positivity
    have hstep:=inv_le_log_succ_div (c+(K:ℝ)) hck
    have hlog_add : log ((c+(K:ℝ)) / c)+log ((c+(K:ℝ)+1) / (c+(K:ℝ)))=log ((c+((K+1:ℕ):ℝ)) / c):=by rw [← log_mul (div_pos hck hc).ne' (div_pos (by linarith) hck).ne'];congr 1;push_cast;field_simp [hc.ne',hck.ne'];ring
    linarith
private lemma spid (w z:ℝ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ (range (Nat.floor z+1)).filter (fun p : ℕ => p.Prime∧w ≤ (p:ℝ)),(1:ℝ) / (p:ℝ) ≤ 8*log (log z / log w)+10:=by
  have hw0 : 0 < w:=by linarith
  have hz0 : 0 < z:=by linarith
  have hlogw : 0 < log w:=lpos (by linarith);have hlog2 : 0 < log 2:=lpos (by norm_num);have hlog2_half:=log_two_gt_half
  let K : ℕ:=Nat.floor (log (z / w) / log 2)+1
  have hcover : ∀ p ∈ (range (Nat.floor z+1)).filter (fun p : ℕ => p.Prime∧w ≤ (p:ℝ)),∃ k ∈ range K,w*(2:ℝ) ^ k ≤ (p:ℝ)∧(p:ℝ) < w*(2:ℝ) ^ (k+1):=by
    intro p hp;rcases mfmp hp with ⟨hr,_,hpw⟩
    have hpz : (p:ℝ) ≤ z:=by have hlt : p ≤ Nat.floor z:=Nat.lt_succ_iff.mp (mrmp hr);exact (Nat.cast_le.mpr hlt).trans (Nat.floor_le hz0.le)
    let k : ℕ:=Nat.floor (log ((p:ℝ) / w) / log 2)
    have hratio1 : 1 ≤ (p:ℝ) / w:=(one_le_div hw0).mpr hpw;have hlogp0 : 0 ≤ log ((p:ℝ) / w) / log 2:=div_nonneg (log_nonneg hratio1) hlog2.le;have hle_ratio : log ((p:ℝ) / w) / log 2 ≤ log (z / w) / log 2:=dldr
        (lll (div_pos (by linarith) hw0) (dldr hpz hw0.le))
        hlog2.le
    have hkK : k < K:=by have : k ≤ Nat.floor (log (z / w) / log 2):=Nat.floor_mono hle_ratio;omega
    have hk_le : (k:ℝ) ≤ log ((p:ℝ) / w) / log 2:=Nat.floor_le hlogp0;have hk_lt : log ((p:ℝ) / w) / log 2 < (k:ℝ)+1:=Nat.lt_floor_add_one _
    have hlow : w*(2:ℝ) ^ k ≤ (p:ℝ):=by
      have h1 : (k:ℝ)*log 2 ≤ log ((p:ℝ) / w):=(le_div_iff₀ hlog2).mp hk_le
      have h2 : log ((2:ℝ) ^ k) ≤ log ((p:ℝ) / w):=by simpa [log_pow] using h1
      have h3 : (2:ℝ) ^ k ≤ (p:ℝ) / w:=(log_le_log_iff (by positivity) (div_pos (by linarith) hw0)).mp h2
      exact (le_div_iff₀ hw0).mp h3 |>.trans_eq (by ring) |> fun h => by linarith
    have hhigh : (p:ℝ) < w*(2:ℝ) ^ (k+1):=by
      have h1 : log ((p:ℝ) / w) < ((k+1:ℕ):ℝ)*log 2:=by push_cast;exact (div_lt_iff₀ hlog2).mp hk_lt
      have h2 : log ((p:ℝ) / w) < log ((2:ℝ) ^ (k+1)):=by simpa [log_pow] using h1
      have h3 : (p:ℝ) / w < (2:ℝ) ^ (k+1):=(log_lt_log_iff (div_pos (by linarith) hw0) (by positivity)).mp h2;have h4:=(div_lt_iff₀ hw0).mp h3;linarith
    exact ⟨k,mrmpr hkK,hlow,hhigh⟩
  let S:=(range (Nat.floor z+1)).filter (fun p : ℕ => p.Prime∧w ≤ (p:ℝ))
  let slice (k:ℕ):=S.filter (fun p : ℕ => w*(2:ℝ) ^ k ≤ (p:ℝ)∧(p:ℝ) < w*(2:ℝ) ^ (k+1))
  have hS_sub : S ⊆ (range K).biUnion slice:=by intro p hp;rcases hcover p hp with ⟨k,hk,hlow,hhigh⟩;exact mem_biUnion.mpr ⟨k,hk,mfmpr ⟨hp,hlow,hhigh⟩⟩
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ) slice:=by
    intro k₁ _ k₂ _ hne
    change Disjoint (slice k₁) (slice k₂)
    rw [disjoint_left]
    intro p hp1 hp2;rcases mfmp hp1 with ⟨_,hl1,hh1⟩;rcases mfmp hp2 with ⟨_,hl2,hh2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2:ℝ) ^ (k₁+1) ≤ (2:ℝ) ^ k₂:=pow_le_pow_right₀ (by norm_num) (by omega)
      have : w*(2:ℝ) ^ (k₁+1) ≤ w*(2:ℝ) ^ k₂:=mlml hpow hw0.le;linarith
    · have hpow : (2:ℝ) ^ (k₂+1) ≤ (2:ℝ) ^ k₁:=pow_le_pow_right₀ (by norm_num) (by omega)
      have : w*(2:ℝ) ^ (k₂+1) ≤ w*(2:ℝ) ^ k₁:=mlml hpow hw0.le;linarith
  have hsum_le : ∑ p ∈ S,(1:ℝ) / (p:ℝ) ≤ ∑ k ∈ range K,∑ p ∈ slice k,(1:ℝ) / (p:ℝ):=by
    calc
      ∑ p ∈ S,(1:ℝ) / (p:ℝ)
          ≤ ∑ p ∈ (range K).biUnion slice,(1:ℝ) / (p:ℝ) :=
        slsn hS_sub fun _ _ _ => by positivity
      _=∑ k ∈ range K,∑ p ∈ slice k,(1:ℝ) / (p:ℝ):=sum_biUnion hdisj
  have hslice_bound : ∀ k ∈ range K,∑ p ∈ slice k,(1:ℝ) / (p:ℝ) ≤ 4 / (log w+(k:ℝ)*log 2):=by
    intro k _
    have hden_pos : 0 < log w+(k:ℝ)*log 2:=by positivity
    have hlog_wk : log (w*(2:ℝ) ^ k)=log w+(k:ℝ)*log 2:=by rw [log_mul hw0.ne' (by positivity),log_pow]
    have h1 : ∑ p ∈ slice k,(1:ℝ) / (p:ℝ) ≤ ∑ p ∈ slice k,(log (p:ℝ) / (log w+(k:ℝ)*log 2)) / (w*(2:ℝ) ^ k):=by
      apply sum_le_sum
      intro p hp;rcases mfmp hp with ⟨hpS,hlow,_⟩;have hpw : w*(2:ℝ) ^ k ≤ (p:ℝ):=hlow
      have hp0 : 0 < (p:ℝ):=by linarith [(show 0 < w*(2:ℝ) ^ k by positivity)]
      have hlog_le : log w+(k:ℝ)*log 2 ≤ log (p:ℝ):=by rw [← hlog_wk];exact lll (by positivity) hpw
      have hratio1 : 1 ≤ log (p:ℝ) / (log w+(k:ℝ)*log 2):=(one_le_div hden_pos).mpr hlog_le;have hinv : (1:ℝ) / (p:ℝ) ≤ 1 / (w*(2:ℝ) ^ k):=one_div_le_one_div_of_le (by positivity) hpw
      calc
        (1:ℝ) / (p:ℝ) ≤ 1 / (w*(2:ℝ) ^ k):=hinv
        _ ≤ (log (p:ℝ) / (log w+(k:ℝ)*log 2)) / (w*(2:ℝ) ^ k):=dldr hratio1 (by positivity)
    have h2 : ∑ p ∈ slice k,(log (p:ℝ) / (log w+(k:ℝ)*log 2)) / (w*(2:ℝ) ^ k)=(∑ p ∈ slice k,log (p:ℝ)) / ((log w+(k:ℝ)*log 2)*(w*(2:ℝ) ^ k)):=by
      rw [sum_div]
      apply sum_congr rfl
      intro p _;rw [div_div]
    have hsub_k : slice k ⊆ (range (Nat.floor (w*(2:ℝ) ^ (k+1))+1)).filter NP:=by intro p hp;rcases mfmp hp with ⟨hpS,_,hhigh⟩;have hpr:=(mfmp hpS).2.1;have hfle : p ≤ Nat.floor (w*(2:ℝ) ^ (k+1)):=Nat.le_floor hhigh.le;exact mfmpr ⟨mrmpr (by omega),hpr⟩
    have h3 : ∑ p ∈ slice k,log (p:ℝ) ≤ 2*(w*(2:ℝ) ^ (k+1)):=by
      have ha:=slsn (f:=fun p : ℕ => log (p:ℝ)) hsub_k
        fun p hp _ => log_nonneg (by exact_mod_cast (mfmp hp).2.one_le)
      exact ha.trans (sum_prime_log_le (w*(2:ℝ) ^ (k+1)) (by positivity))
    calc
      ∑ p ∈ slice k,(1:ℝ) / (p:ℝ)
          ≤ (∑ p ∈ slice k,log (p:ℝ)) /
              ((log w+(k:ℝ)*log 2)*(w*(2:ℝ) ^ k)):=by linarith [h1,h2]
      _ ≤ (2*(w*(2:ℝ) ^ (k+1))) /
            ((log w+(k:ℝ)*log 2)*(w*(2:ℝ) ^ k)) :=
        dldr h3 (by positivity)
      _=4 / (log w+(k:ℝ)*log 2):=by
        rw [pow_succ]
        have hwk0 : w*(2:ℝ) ^ k ≠ 0:=by positivity
        field_simp [hden_pos.ne',hwk0];ring
  have hsum2 : ∑ k ∈ range K,∑ p ∈ slice k,(1:ℝ) / (p:ℝ) ≤ ∑ k ∈ range K,4 / (log w+(k:ℝ)*log 2):=sum_le_sum hslice_bound
  have hK_split : ∑ k ∈ range K,4 / (log w+(k:ℝ)*log 2)=4 / log w+(4 / log 2)*∑ j ∈ range (K - 1),(1:ℝ) / (log w / log 2+(j:ℝ)+1):=by
    have hKpos : 1 ≤ K:=by omega
    have hKeq : K=(K - 1)+1:=by omega
    conv_lhs => rw [hKeq,sum_range_succ']
    rw [mul_sum];simp only [Nat.cast_zero,zero_mul,add_zero];rw [add_comm];congr 1
    apply sum_congr rfl
    intro j _;push_cast
    have hden : log w+((j:ℝ)+1)*log 2 ≠ 0:=by positivity
    field_simp [hlog2.ne',hden];ring
  have hc_pos : 0 < log w / log 2:=div_pos hlogw hlog2;have htail:=sum_inv_shifted_le_log (log w / log 2) hc_pos (K - 1)
  have hK1_le : ((K - 1:ℕ):ℝ) ≤ log (z / w) / log 2:=by
    have : K - 1=Nat.floor (log (z / w) / log 2):=by omega
    rw [this];exact Nat.floor_le (div_nonneg (log_nonneg ((one_le_div hw0).mpr hwz)) hlog2.le)
  have harg_le : (log w / log 2+((K - 1:ℕ):ℝ)) / (log w / log 2) ≤ log z / log w:=by
    have hnum : log w / log 2+((K - 1:ℕ):ℝ) ≤ log z / log 2:=by
      have hzw : log (z / w)=log z - log w:=log_div hz0.ne' hw0.ne';rw [hzw] at hK1_le
      have : log w / log 2+(log z - log w) / log 2=log z / log 2:=by ring
      linarith
    calc
      (log w / log 2+((K - 1:ℕ):ℝ)) / (log w / log 2)
          ≤ (log z / log 2) / (log w / log 2) :=
        dldr hnum hc_pos.le
      _=log z / log w:=by field_simp [hlog2.ne',hlogw.ne']
  have hlog_arg_le :
      log ((log w / log 2+((K - 1:ℕ):ℝ)) / (log w / log 2)) ≤ log (log z / log w) :=
    lll (div_pos (by positivity) hc_pos) harg_le
  have hterm0 : 4 / log w ≤ 10:=by have hw_log : (1 / 2:ℝ) < log w:=hlog2_half.trans_le (lll (by norm_num) hw);rw [div_le_iff₀ hlogw];linarith
  have h4log2 : 4 / log 2 ≤ 8:=by rw [div_le_iff₀ hlog2];linarith
  have hlog_nonneg : 0 ≤ log (log z / log w):=log_nonneg ((one_le_div hlogw).mpr (lll hw0 hwz))
  have htail2 : (4 / log 2)*∑ j ∈ range (K - 1),(1:ℝ) / (log w / log 2+(j:ℝ)+1) ≤ 8*log (log z / log w):=by
    calc
      (4 / log 2)*∑ j ∈ range (K - 1),(1:ℝ) / (log w / log 2+(j:ℝ)+1)
          ≤ (4 / log 2)*log (log z / log w) :=
        mlml (htail.trans hlog_arg_le) (by positivity)
      _ ≤ 8*log (log z / log w):=mlmr h4log2 hlog_nonneg
  linarith [hsum_le,hsum2,hK_split,hterm0,htail2]
private lemma sip2 (N:ℕ) :
    ∑ p ∈ (range N).filter (fun p => 5 ≤ p),(4:ℝ) / ((p:ℝ)*((p:ℝ) - 2)) ≤ 4:=by
  have h1 : ∑ p ∈ (range N).filter (fun p => 5 ≤ p),(4:ℝ) / ((p:ℝ)*((p:ℝ) - 2)) ≤ ∑ p ∈ (range N).filter (fun p => 5 ≤ p),(4:ℝ)*(1 / ((p:ℝ) - 2) - 1 / ((p:ℝ) - 1)):=by
    apply sum_le_sum
    intro p hp
    have hp5 : (5:ℝ) ≤ (p:ℝ):=by exact_mod_cast (mfmp hp).2
    have hdiff : (1:ℝ) / ((p:ℝ) - 2) - 1 / ((p:ℝ) - 1)=1 / (((p:ℝ) - 2)*((p:ℝ) - 1)):=by
      have h1 : (p:ℝ) - 2 ≠ 0:=by linarith
      have h2 : (p:ℝ) - 1 ≠ 0:=by linarith
      field_simp [h1,h2];ring
    rw [hdiff]
    have hden : ((p:ℝ) - 2)*((p:ℝ) - 1) ≤ (p:ℝ)*((p:ℝ) - 2):=by nlinarith
    have hpos : 0 < ((p:ℝ) - 2)*((p:ℝ) - 1):=by nlinarith
    calc
      (4:ℝ) / ((p:ℝ)*((p:ℝ) - 2))
          ≤ (4:ℝ) / (((p:ℝ) - 2)*((p:ℝ) - 1)) :=
        div_le_div_of_nonneg_left (by norm_num) hpos hden
      _=4*(1 / (((p:ℝ) - 2)*((p:ℝ) - 1))):=by ring
  have h2 : ∑ p ∈ (range N).filter (fun p => 5 ≤ p),(4:ℝ)*(1 / ((p:ℝ) - 2) - 1 / ((p:ℝ) - 1)) ≤ 4*∑ k ∈ range N,(1 / ((k:ℝ)+3) - 1 / ((k:ℝ)+4)):=by
    rw [← mul_sum]
    apply mlml _ (by norm_num)
    have hinj : Set.InjOn (fun p : ℕ => p - 5) (((range N).filter (fun p => 5 ≤ p)) : Set ℕ):=by intro a ha b hb hab;have ha5:=(mfmp ha).2;have hb5:=(mfmp hb).2;dsimp only at hab;omega
    have hsub : ((range N).filter (fun p => 5 ≤ p)).image (fun p => p - 5) ⊆ range N:=by intro k hk;rcases mem_image.mp hk with ⟨p,hp,rfl⟩;have hpN:=mrmp (mfmp hp).1;exact mrmpr (by omega)
    have hcongr : ∑ p ∈ (range N).filter (fun p => 5 ≤ p),(1 / ((p:ℝ) - 2) - 1 / ((p:ℝ) - 1))=∑ p ∈ (range N).filter (fun p => 5 ≤ p),(1 / (((p - 5:ℕ):ℝ)+3) - 1 / (((p - 5:ℕ):ℝ)+4)):=by
      apply sum_congr rfl
      intro p hp;have hp5:=(mfmp hp).2;have hcast : ((p - 5:ℕ):ℝ)=(p:ℝ) - 5:=Nat.cast_sub hp5;rw [hcast];ring
    rw [hcongr,← sum_image (f:=fun k : ℕ => (1:ℝ) / ((k:ℝ)+3) - 1 / ((k:ℝ)+4)) hinj]
    exact slsn hsub fun k _ _ => by
      have h1 : (0:ℝ) < (k:ℝ)+3:=by positivity
      have h2 : (k:ℝ)+3 ≤ (k:ℝ)+4:=by linarith
      linarith [one_div_le_one_div_of_le h1 h2]
  have htel_all : ∀ M : ℕ,∑ k ∈ range M,((1:ℝ) / ((k:ℝ)+3) - 1 / ((k:ℝ)+4))=1 / 3 - 1 / ((M:ℝ)+3):=by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ,ih];push_cast;ring
  have htel:=htel_all N
  have h3 : 4*(1 / 3 - 1 / ((N:ℝ)+3)) ≤ 4:=by
    have : 0 ≤ (1:ℝ) / ((N:ℝ)+3):=by positivity
    linarith
  linarith [h1,h2,htel,h3]
private noncomputable def Lc : ℝ:=6*exp 24
private lemma Lconst_pos : 0 < Lc:=by unfold Lc;positivity
private lemma Vrb (ρ : ℕ→ℕ) (w z:ℝ) (hw : 2 ≤ w) (hwz : w ≤ z)
    (hρ : ∀ l : ℕ,l.Prime→(l:ℝ) < z→ρ l ≤ min 2 (l - 1)) :
    (∏ l ∈ (range (Nat.floor w+1)).filter (fun l : ℕ => l.Prime∧(l:ℝ) < w),(1 - (ρ l:ℝ) / (l:ℝ))) /
      (∏ l ∈ (range (Nat.floor z+1)).filter (fun l : ℕ => l.Prime∧(l:ℝ) < z),(1 - (ρ l:ℝ) / (l:ℝ))) ≤
      Lc*(log z / log w) ^16:=by
  let Pw:=(range (Nat.floor w+1)).filter (fun l : ℕ => l.Prime∧(l:ℝ) < w)
  let Pz:=(range (Nat.floor z+1)).filter (fun l : ℕ => l.Prime∧(l:ℝ) < z)
  have hsub : Pw ⊆ Pz:=by intro l hl;rcases mfmp hl with ⟨hr,hpr,hlw⟩;have hlz : (l:ℝ) < z:=lt_of_lt_of_le hlw hwz;have hfl : l ≤ Nat.floor z:=Nat.le_floor hlz.le;exact mfmpr ⟨mrmpr (by omega),hpr,hlz⟩
  have hfac_pos : ∀ l ∈ Pz,0 < 1 - (ρ l:ℝ) / (l:ℝ):=by
    intro l hl;rcases mfmp hl with ⟨_,hpr,hlz⟩;have hle:=hρ l hpr hlz;have h1 : ρ l ≤ l - 1:=le_trans hle (min_le_right _ _);have hl1 : 1 ≤ l:=hpr.one_le
    have hcast : (ρ l:ℝ) ≤ (l:ℝ) - 1:=by
      have : (ρ l:ℝ) ≤ ((l - 1:ℕ):ℝ):=by exact_mod_cast h1
      rwa [Nat.cast_sub hl1,Nat.cast_one] at this
    have hlpos : (0:ℝ) < (l:ℝ):=by exact_mod_cast hpr.pos
    have hdiv : (ρ l:ℝ) / (l:ℝ) < 1:=by rw [div_lt_one hlpos];linarith
    linarith
  have hprod_split :
      (∏ l ∈ Pz,(1 - (ρ l:ℝ) / (l:ℝ)))=(∏ l ∈ Pw,(1 - (ρ l:ℝ) / (l:ℝ)))*(∏ l ∈ Pz \ Pw,(1 - (ρ l:ℝ) / (l:ℝ))):=by
    rw [← prod_union disjoint_sdiff_self_right,union_sdiff_of_subset hsub]
  have hPw_pos : 0 < ∏ l ∈ Pw,(1 - (ρ l:ℝ) / (l:ℝ)):=prod_pos fun l hl => hfac_pos l (hsub hl);have hdiff_pos : 0 < ∏ l ∈ Pz \ Pw,(1 - (ρ l:ℝ) / (l:ℝ)):=prod_pos fun l hl => hfac_pos l (mem_sdiff.mp hl).1;have hratio_eq :
      (∏ l ∈ Pw,(1 - (ρ l:ℝ) / (l:ℝ))) / (∏ l ∈ Pz,(1 - (ρ l:ℝ) / (l:ℝ)))=∏ l ∈ Pz \ Pw,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹:=by
    rw [hprod_split,prod_inv_distrib];field_simp [hPw_pos.ne',hdiff_pos.ne']
  change (∏ l ∈ Pw,(1 - (ρ l:ℝ) / (l:ℝ))) / (∏ l ∈ Pz,(1 - (ρ l:ℝ) / (l:ℝ))) ≤ _
  rw [hratio_eq]
  let Psmall:=(Pz \ Pw).filter (fun l => l < 5)
  let Pbig:=(Pz \ Pw).filter (fun l => 5 ≤ l)
  have hpart : ∏ l ∈ Pz \ Pw,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹=(∏ l ∈ Psmall,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹)*(∏ l ∈ Pbig,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹):=by
    have h:=prod_filter_mul_prod_filter_not (Pz \ Pw) (fun l : ℕ => l < 5)
      (fun l => (1 - (ρ l:ℝ) / (l:ℝ))⁻¹)
    rw [← h];congr 1
    apply prod_congr _ (fun _ _ => rfl)
    ext l
    simp [Pbig,not_lt]
  have hsmall_le : ∏ l ∈ Psmall,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹ ≤ 6:=by
    have hsub23 : Psmall ⊆ ({2,3} : Finset ℕ):=by
      intro l hl;rcases mfmp hl with ⟨hdiff,hlt5⟩;have hpr:=(mfmp (mem_sdiff.mp hdiff).1).2.1;have hge2:=hpr.two_le
      have hcases : l=2 ∨ l=3 ∨ l=4:=by omega
      rcases hcases with rfl | rfl | rfl
      · simp
      · simp
      · exfalso;exact absurd hpr (by decide)
    have hfac_ge1 : ∀ l ∈ Pz \ Pw,1 ≤ (1 - (ρ l:ℝ) / (l:ℝ))⁻¹:=by
      intro l hl;have hpos:=hfac_pos l (mem_sdiff.mp hl).1
      have hle1 : 1 - (ρ l:ℝ) / (l:ℝ) ≤ 1:=by
        have : 0 ≤ (ρ l:ℝ) / (l:ℝ):=by positivity
        linarith
      exact (one_le_inv₀ hpos).mpr hle1
    have hterm_le : ∀ l ∈ Psmall,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹ ≤ (l:ℝ):=by
      intro l hl;rcases mfmp hl with ⟨hdiff,_⟩;have hmem:=(mem_sdiff.mp hdiff).1;rcases mfmp hmem with ⟨_,hpr,hlz⟩;have hle1 : ρ l ≤ l - 1:=le_trans (hρ l hpr hlz) (min_le_right _ _)
      have hlpos : (0:ℝ) < (l:ℝ):=by exact_mod_cast hpr.pos
      have hcast : (ρ l:ℝ) ≤ (l:ℝ) - 1:=by
        have : (ρ l:ℝ) ≤ ((l - 1:ℕ):ℝ):=by exact_mod_cast hle1
        rwa [Nat.cast_sub hpr.one_le,Nat.cast_one] at this
      have hge : 1 / (l:ℝ) ≤ 1 - (ρ l:ℝ) / (l:ℝ):=by rw [one_sub_div hlpos.ne'];exact dldr (by linarith) hlpos.le
      have hpos:=hfac_pos l hmem
      calc
        (1 - (ρ l:ℝ) / (l:ℝ))⁻¹ ≤ (1 / (l:ℝ))⁻¹:=inv_anti₀ (by positivity) hge
        _=(l:ℝ):=by simp
    have hprod_aux : ∀ T : Finset ℕ,(∀ l ∈ T,0 ≤ (1 - (ρ l:ℝ) / (l:ℝ))⁻¹)→(∀ l ∈ T,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹ ≤ (l:ℝ))→∏ l ∈ T,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹ ≤ ∏ l ∈ T,(l:ℝ):=by
      intro T
      induction T using Finset.induction_on with
      | empty => intros;simp
      | insert a s ha ih =>
        intro hn hf;rw [prod_insert ha,prod_insert ha];exact mul_le_mul (hf a (mem_insert_self a s))
          (ih (fun l hl => hn l (mem_insert_of_mem hl))
              (fun l hl => hf l (mem_insert_of_mem hl)))
          (prod_nonneg fun l hl => hn l (mem_insert_of_mem hl))
          (by positivity)
    have h1:=hprod_aux Psmall
      (fun l hl => inv_nonneg.mpr (hfac_pos l (mem_sdiff.mp (mfmp hl).1).1).le)
      hterm_le
    have h2 : ∏ l ∈ Psmall,(l:ℝ) ≤ ∏ l ∈ ({2,3} : Finset ℕ),(l:ℝ):=by
      have hsp : ∏ l ∈ ({2,3} : Finset ℕ),(l:ℝ)=(∏ l ∈ Psmall,(l:ℝ))*(∏ l ∈ ({2,3} : Finset ℕ) \ Psmall,(l:ℝ)):=by rw [← prod_union disjoint_sdiff_self_right,union_sdiff_of_subset hsub23]
      have hge1 : (1:ℝ) ≤ ∏ l ∈ ({2,3} : Finset ℕ) \ Psmall,(l:ℝ):=by
        have hnat : 1 ≤ ∏ l ∈ ({2,3} : Finset ℕ) \ Psmall,l:=by
          apply Nat.pos_of_ne_zero
          rw [prod_ne_zero_iff]
          intro l hl;have hmem:=(mem_sdiff.mp hl).1;simp only [mem_insert,mem_singleton] at hmem
          rcases hmem with rfl | rfl <;> omega
        have hreal : ((1:ℕ):ℝ) ≤ ((∏ l ∈ ({2,3} : Finset ℕ) \ Psmall,l:ℕ):ℝ):=by exact_mod_cast hnat
        simpa using hreal
      have hpos_ps : 0 ≤ ∏ l ∈ Psmall,(l:ℝ):=prod_nonneg fun _ _ => by positivity
      nlinarith
    have h23 : ∏ l ∈ ({2,3} : Finset ℕ),(l:ℝ)=6:=by rw [prod_pair (by decide : (2:ℕ) ≠ 3)];norm_num
    linarith
  have hbig_le : ∏ l ∈ Pbig,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹ ≤ exp (24)*(log z / log w) ^16:=by
    have hterm : ∀ l ∈ Pbig,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹ ≤ exp (2 / (l:ℝ)+4 / ((l:ℝ)*((l:ℝ) - 2))):=by
      intro l hl;rcases mfmp hl with ⟨hdiff,hge5⟩;have hmem:=(mem_sdiff.mp hdiff).1;rcases mfmp hmem with ⟨_,hpr,hlz⟩
      have hle2 : (ρ l:ℝ) ≤ 2:=by exact_mod_cast le_trans (hρ l hpr hlz) (min_le_left _ _)
      have hl5 : (5:ℝ) ≤ (l:ℝ):=by exact_mod_cast hge5
      have hpos1 : 0 < 1 - 2 / (l:ℝ):=by rw [sub_pos,div_lt_one (by linarith)];linarith
      have hge : 1 - 2 / (l:ℝ) ≤ 1 - (ρ l:ℝ) / (l:ℝ):=by have:=dldr hle2 (by linarith : (0:ℝ) ≤ (l:ℝ));linarith
      have hinv:=inv_anti₀ hpos1 hge
      have heq : (1 - 2 / (l:ℝ))⁻¹=1+(2 / (l:ℝ)+4 / ((l:ℝ)*((l:ℝ) - 2))):=by
        have hl0 : (l:ℝ) ≠ 0:=by linarith
        have hl20 : (l:ℝ) - 2 ≠ 0:=by linarith
        field_simp [hl0,hl20];ring
      rw [heq] at hinv;exact hinv.trans (by linarith [Real.add_one_le_exp (2 / (l:ℝ)+4 / ((l:ℝ)*((l:ℝ) - 2)))])
    have hprod_aux : ∀ T : Finset ℕ,(∀ l ∈ T,0 ≤ (1 - (ρ l:ℝ) / (l:ℝ))⁻¹)→(∀ l ∈ T,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹ ≤ exp (2 / (l:ℝ)+4 / ((l:ℝ)*((l:ℝ) - 2))))→∏ l ∈ T,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹ ≤ ∏ l ∈ T,exp (2 / (l:ℝ)+4 / ((l:ℝ)*((l:ℝ) - 2))):=by
      intro T
      induction T using Finset.induction_on with
      | empty => intros;simp
      | insert a s ha ih =>
        intro hn hf;rw [prod_insert ha,prod_insert ha];exact mul_le_mul (hf a (mem_insert_self a s))
          (ih (fun l hl => hn l (mem_insert_of_mem hl))
              (fun l hl => hf l (mem_insert_of_mem hl)))
          (prod_nonneg fun l hl => hn l (mem_insert_of_mem hl))
          (enn _)
    have h1:=hprod_aux Pbig
      (fun l hl => inv_nonneg.mpr (hfac_pos l (mem_sdiff.mp (mfmp hl).1).1).le)
      hterm
    rw [← exp_sum,sum_add_distrib] at h1
    have hsub_dyad : Pbig ⊆ (range (Nat.floor z+1)).filter (fun p : ℕ => p.Prime∧w ≤ (p:ℝ)):=by
      intro l hl;rcases mfmp hl with ⟨hdiff,_⟩;rcases mem_sdiff.mp hdiff with ⟨hlPz,hlnotPw⟩;rcases mfmp hlPz with ⟨hr,hpr,_⟩
      have hwl : w ≤ (l:ℝ):=by
        by_contra hlt
        push Not at hlt
        have hfl : l ≤ Nat.floor w:=Nat.le_floor hlt.le;exact hlnotPw (mfmpr ⟨mrmpr (by omega),hpr,hlt⟩)
      exact mfmpr ⟨hr,hpr,hwl⟩
    have hsub_tail : Pbig ⊆ (range (Nat.floor z+1)).filter (fun p => 5 ≤ p):=by intro l hl;rcases mfmp hl with ⟨hdiff,hge5⟩;have hr:=(mfmp (mem_sdiff.mp hdiff).1).1;exact mfmpr ⟨hr,hge5⟩
    have hsum_inv : ∑ l ∈ Pbig,(2:ℝ) / (l:ℝ) ≤ 16*log (log z / log w)+20:=by
      have hrew : ∑ l ∈ Pbig,(2:ℝ) / (l:ℝ)=2*∑ l ∈ Pbig,(1:ℝ) / (l:ℝ):=by
        rw [mul_sum]
        apply sum_congr rfl
        intro l _;ring
      rw [hrew];have hs:=slsn (f:=fun l : ℕ => (1:ℝ) / (l:ℝ))
        hsub_dyad fun _ _ _ => by positivity
      linarith [hs,spid w z hw hwz]
    have hsum_tail : ∑ l ∈ Pbig,(4:ℝ) / ((l:ℝ)*((l:ℝ) - 2)) ≤ 4:=by
      have hs:=slsn
        (f:=fun l : ℕ => (4:ℝ) / ((l:ℝ)*((l:ℝ) - 2))) hsub_tail fun l hl _ => by
        have hl5 : (5:ℝ) ≤ (l:ℝ):=by exact_mod_cast (mfmp hl).2
        have hden : 0 < (l:ℝ)*((l:ℝ) - 2):=by nlinarith
        exact div_nonneg (by norm_num) hden.le
      exact hs.trans (sip2 (Nat.floor z+1))
    have hlog_pos : 0 < log z / log w:=div_pos (lpos (by linarith)) (lpos (by linarith))
    have hexp_eq : exp (24+16*log (log z / log w))=exp 24*(log z / log w) ^16:=by
      have h16 : (16:ℝ)=((16:ℕ):ℝ):=by norm_num
      rw [exp_add,h16,← log_pow,exp_log (pow_pos hlog_pos 16)]
    calc
      ∏ l ∈ Pbig,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹
          ≤ exp (∑ l ∈ Pbig,(2:ℝ) / (l:ℝ)+∑ l ∈ Pbig,(4:ℝ) / ((l:ℝ)*((l:ℝ) - 2))):=h1
      _ ≤ exp (24+16*log (log z / log w)):=exp_le_exp.mpr (by linarith)
      _=exp 24*(log z / log w) ^16:=hexp_eq
  rw [hpart];unfold Lc;have hbig_nonneg : 0 ≤ ∏ l ∈ Pbig,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹:=prod_nonneg fun l hl => inv_nonneg.mpr (hfac_pos l (mem_sdiff.mp (mfmp hl).1).1).le
  calc
    (∏ l ∈ Psmall,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹)*(∏ l ∈ Pbig,(1 - (ρ l:ℝ) / (l:ℝ))⁻¹)
        ≤ 6*(exp 24*(log z / log w) ^16) :=
      mul_le_mul hsmall_le hbig_le hbig_nonneg (by norm_num)
    _=6*exp 24*(log z / log w) ^16:=by ring
private lemma primeFactors_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime) :
    (∏ p ∈ s,p).primeFactors=s:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha];have ha_p : a.Prime:=hs a (mem_insert_self a t);have ht_p : ∀ p ∈ t,p.Prime:=fun p hp => hs p (mem_insert_of_mem hp);have ht_ne : (∏ p ∈ t,p) ≠ 0:=prod_ne_zero_iff.mpr fun p hp => (ht_p p hp).ne_zero;rw [Nat.primeFactors_mul ha_p.ne_zero ht_ne,ha_p.primeFactors,ih ht_p]
    ext x
    simp
private lemma tpdc {d : ℕ} (hd : d ≠ 0) :
    2 ^ d.primeFactors.card ≤ d.divisors.card:=by
  rw [← card_powerset]
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s,p) (d.primeFactors.powerset : Set (Finset ℕ)):=by
    intro s₁ hs₁ s₂ hs₂ heq
    have hp₁ : ∀ p ∈ s₁,p.Prime:=fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hs₁ hp)
    have hp₂ : ∀ p ∈ s₂,p.Prime:=fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hs₂ hp)
    have h1:=primeFactors_prod_primes s₁ hp₁;have h2:=primeFactors_prod_primes s₂ hp₂;dsimp only at heq;rw [← h1,← h2,heq]
  have hmaps : d.primeFactors.powerset.image (fun s => ∏ p ∈ s,p) ⊆ d.divisors:=by
    intro m hm;rcases mem_image.mp hm with ⟨s,hs,rfl⟩;have hsub : s ⊆ d.primeFactors:=mem_powerset.mp hs
    refine Nat.mem_divisors.mpr ⟨?_,hd⟩
    have hdvd1 : (∏ p ∈ s,p) ∣ (∏ p ∈ d.primeFactors,p):=prod_dvd_prod_of_subset s d.primeFactors id hsub;exact hdvd1.trans (Nat.prod_primeFactors_dvd d)
  calc
    d.primeFactors.powerset.card
       =(d.primeFactors.powerset.image (fun s => ∏ p ∈ s,p)).card:=(card_image_of_injOn hinj).symm
    _ ≤ d.divisors.card:=card_le_card hmaps
private lemma sdcl (N:ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Icc 1 N,(d.divisors.card:ℝ)) ≤ (N:ℝ)*(1+log (N:ℝ)):=by
  have hdouble : ∑ d ∈ Icc 1 N,d.divisors.card=∑ a ∈ Icc 1 N,((Icc 1 N).filter (fun d => a ∣ d)).card:=by
    have h1 : ∀ d ∈ Icc 1 N,d.divisors.card=∑ a ∈ Icc 1 N,if a ∣ d then 1 else 0:=by
      intro d hd;rcases mem_Icc.mp hd with ⟨hd1,hdN⟩;rw [← card_filter];congr 1
      ext a
      simp only [Nat.mem_divisors,mem_filter,mem_Icc]
      constructor
      · rintro ⟨had,_⟩
        have ha1 : 1 ≤ a:=Nat.pos_of_dvd_of_pos had (by omega);have haN : a ≤ N:=(Nat.le_of_dvd (by omega) had).trans hdN;exact ⟨⟨ha1,haN⟩,had⟩
      · rintro ⟨_,had⟩
        exact ⟨had,by omega⟩
    rw [sum_congr rfl h1,sum_comm]
    apply sum_congr rfl
    intro a _;rw [card_filter]
  have hmult : ∀ a ∈ Icc 1 N,((Icc 1 N).filter (fun d => a ∣ d)).card ≤ N / a:=by
    intro a ha;have ha1 : 1 ≤ a:=(mem_Icc.mp ha).1
    have hinj : Set.InjOn (fun d : ℕ => d / a) (((Icc 1 N).filter (fun d => a ∣ d)) : Set ℕ):=by intro d₁ hd₁ d₂ hd₂ heq;have h1 : a ∣ d₁:=(mfmp hd₁).2;have h2 : a ∣ d₂:=(mfmp hd₂).2;dsimp only at heq;rw [← Nat.mul_div_cancel' h1,← Nat.mul_div_cancel' h2,heq]
    have hmaps : ((Icc 1 N).filter (fun d => a ∣ d)).image (fun d => d / a) ⊆ Icc 1 (N / a):=by
      intro q hq;rcases mem_image.mp hq with ⟨d,hd,rfl⟩;rcases mfmp hd with ⟨hdI,had⟩;rcases mem_Icc.mp hdI with ⟨hd1,hdN⟩
      have hq1 : 1 ≤ d / a:=by
        rcases had with ⟨k,rfl⟩
        have hk : 1 ≤ k:=by
          by_contra hk0
          have : k=0:=by omega
          subst this;omega
        rw [Nat.mul_div_cancel_left k (by omega)];exact hk
      exact mem_Icc.mpr ⟨hq1,Nat.div_le_div_right hdN⟩
    calc
      ((Icc 1 N).filter (fun d => a ∣ d)).card
         =(((Icc 1 N).filter (fun d => a ∣ d)).image (fun d => d / a)).card :=
        (card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 (N / a)).card:=card_le_card hmaps
      _=N / a:=by simp [Nat.card_Icc]
  have hsum_nat : ∑ d ∈ Icc 1 N,d.divisors.card ≤ ∑ a ∈ Icc 1 N,(N / a):=by rw [hdouble];exact sum_le_sum hmult
  have hsum_real : (∑ d ∈ Icc 1 N,(d.divisors.card:ℝ)) ≤ (N:ℝ)*∑ a ∈ Icc 1 N,(1:ℝ) / (a:ℝ):=by
    have h1 : (∑ d ∈ Icc 1 N,(d.divisors.card:ℝ)) ≤ ∑ a ∈ Icc 1 N,((N / a:ℕ):ℝ):=by exact_mod_cast hsum_nat
    rw [mul_sum]
    refine h1.trans (sum_le_sum fun a ha => ?_)
    have ha0 : (0:ℝ) < (a:ℝ):=by exact_mod_cast (mem_Icc.mp ha).1
    rw [mul_one_div];exact Nat.cast_div_le
  have hharm : ∑ a ∈ Icc 1 N,(1:ℝ) / (a:ℝ) ≤ 1+log (N:ℝ):=by
    have hrew : ∑ a ∈ Icc 1 N,(1:ℝ) / (a:ℝ)=1+∑ k ∈ range (N - 1),(1:ℝ) / (1+(k:ℝ)+1):=by
      have hN1 : N=(N - 1)+1:=by omega
      have hsplit : Icc 1 N=insert 1 (Icc 2 N):=by ext x;simp only [mem_Icc,mem_insert];omega
      rw [hsplit,sum_insert (by simp)];norm_num
      refine sum_nbij' (fun a => a - 2) (fun k => k+2) ?_ ?_ ?_ ?_ ?_
      · intro a ha;rcases mem_Icc.mp ha with ⟨ha2,haN⟩;exact mrmpr (by omega)
      · intro k hk;have:=mrmp hk;exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intro a ha;have:=(mem_Icc.mp ha).1;omega
      · intro k _;omega
      · intro a ha
        have ha2:=(mem_Icc.mp ha).1;have hcast : ((a - 2:ℕ):ℝ)=(a:ℝ) - 2:=Nat.cast_sub ha2;rw [hcast];ring_nf
    rw [hrew];have hlog:=sum_inv_shifted_le_log 1 zero_lt_one (N - 1)
    have hcast : (1:ℝ)+((N - 1:ℕ):ℝ)=(N:ℝ):=by rw [Nat.cast_sub hN];ring
    rw [hcast,div_one] at hlog;linarith
  exact hsum_real.trans (mlml hharm (by positivity))
private lemma srl (y:ℝ) (hy : 2 < y) (ρ : ℕ→ℕ)
    (hρ : ∀ p : ℕ,p.Prime→(p:ℝ) < y→ρ p ≤ 2) :
    ∑ d ∈ (range (Nat.floor y+1)).filter (fun d : ℕ => Squarefree d∧(d:ℝ) < y),(∏ p ∈ d.primeFactors,(ρ p:ℝ)) ≤ 3*y*log y:=by
  have hy0 : 0 < y:=by linarith
  have hN1 : 1 ≤ Nat.floor y:=Nat.le_floor (by norm_num;linarith)
  have hsub : (range (Nat.floor y+1)).filter (fun d : ℕ => Squarefree d∧(d:ℝ) < y) ⊆ Icc 1 (Nat.floor y):=by intro d hd;rcases mfmp hd with ⟨hr,hsq,_⟩;have hd0 : d ≠ 0:=hsq.ne_zero;have hle : d ≤ Nat.floor y:=Nat.lt_succ_iff.mp (mrmp hr);exact mem_Icc.mpr ⟨by omega,hle⟩
  have hterm : ∀ d ∈ (range (Nat.floor y+1)).filter (fun d : ℕ => Squarefree d∧(d:ℝ) < y),(∏ p ∈ d.primeFactors,(ρ p:ℝ)) ≤ (d.divisors.card:ℝ):=by
    intro d hd;rcases mfmp hd with ⟨_,hsq,hdy⟩;have hd0 : d ≠ 0:=hsq.ne_zero
    have hnat : (∏ p ∈ d.primeFactors,ρ p) ≤ d.divisors.card:=by
      have h1 : (∏ p ∈ d.primeFactors,ρ p) ≤ ∏ _p ∈ d.primeFactors,(2:ℕ):=by
        apply prod_le_prod
        intro p hp;have hpp : p.Prime:=Nat.prime_of_mem_primeFactors hp
        have hpd : (p:ℝ) ≤ (d:ℝ):=by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        exact hρ p hpp (lt_of_le_of_lt hpd hdy)
      have h2 : (∏ _p ∈ d.primeFactors,(2:ℕ))=2 ^ d.primeFactors.card:=by simp
      exact (h1.trans_eq h2).trans (tpdc hd0)
    exact_mod_cast hnat
  have h1 : ∑ d ∈ (range (Nat.floor y+1)).filter (fun d : ℕ => Squarefree d∧(d:ℝ) < y),(∏ p ∈ d.primeFactors,(ρ p:ℝ)) ≤ ∑ d ∈ Icc 1 (Nat.floor y),(d.divisors.card:ℝ):=by
    calc
      ∑ d ∈ (range (Nat.floor y+1)).filter (fun d : ℕ => Squarefree d∧(d:ℝ) < y),(∏ p ∈ d.primeFactors,(ρ p:ℝ))
          ≤ ∑ d ∈ (range (Nat.floor y+1)).filter (fun d : ℕ => Squarefree d∧(d:ℝ) < y),(d.divisors.card:ℝ):=sum_le_sum hterm
      _ ≤ ∑ d ∈ Icc 1 (Nat.floor y),(d.divisors.card:ℝ):=slsn hsub fun _ _ _ => by positivity
  have h2:=h1.trans (sdcl (Nat.floor y) hN1);have hfy : ((Nat.floor y:ℕ):ℝ) ≤ y:=Nat.floor_le hy0.le;have hlog_le : log ((Nat.floor y:ℕ):ℝ) ≤ log y:=lll (by exact_mod_cast hN1) hfy;have hlog2 : (1 / 2:ℝ) < log y:=log_two_gt_half.trans (log_lt_log (by norm_num) hy)
  have h3 : ((Nat.floor y:ℕ):ℝ)*(1+log ((Nat.floor y:ℕ):ℝ)) ≤ y*(1+log y):=by apply mul_le_mul hfy (by linarith) (by positivity) hy0.le
  nlinarith
private lemma lewm {D t₁ t₂ : ℝ} (hD : 1 < D)
    (ht1 : 1 < t₁) (ht12 : t₁ ≤ t₂) (hsw : 17 ≤ log D / log t₂) :
    (1 / (log t₁) ^17)*exp (-log D / log t₁) ≤ (1 / (log t₂) ^17)*exp (-log D / log t₂):=by
  have hlt1 : 0 < log t₁:=lpos ht1;have hlt2 : 0 < log t₂:=lpos (lt_of_lt_of_le ht1 ht12);have hlogD : 0 < log D:=lpos hD
  let u₁ : ℝ:=log D / log t₁
  let u₂ : ℝ:=log D / log t₂
  have hu2 : 17 ≤ u₂:=hsw
  have hu2_pos : 0 < u₂:=by linarith
  have hu_le : u₂ ≤ u₁:=div_le_div_of_nonneg_left hlogD.le hlt1 (lll (by linarith) ht12)
  have hrew : ∀ t : ℝ,0 < log t→(1 / (log t) ^17)*exp (-log D / log t)=(1 / (log D) ^17)*((log D / log t) ^17*exp (-(log D / log t))):=by intro t hlt;rw [div_pow,neg_div];field_simp [hlogD.ne',hlt.ne']
  rw [hrew t₁ hlt1,hrew t₂ hlt2]
  apply mlml _ (by positivity)
  have hratio : (u₁ / u₂) ^17 ≤ exp (u₁ - u₂):=by
    have h1 : u₁ / u₂=1+(u₁ - u₂) / u₂:=by field_simp [hu2_pos.ne'];ring
    rw [h1]
    have h2 : 1+(u₁ - u₂) / u₂ ≤ exp ((u₁ - u₂) / u₂):=by linarith [Real.add_one_le_exp ((u₁ - u₂) / u₂)]
    have h3 : (1+(u₁ - u₂) / u₂) ^17 ≤ (exp ((u₁ - u₂) / u₂)) ^17:=pow_le_pow_left₀ (by have : 0 ≤ (u₁ - u₂) / u₂:=div_nonneg (by linarith) hu2_pos.le;linarith) h2 17;rw [← exp_nat_mul] at h3
    have h4 : ((17:ℕ):ℝ)*((u₁ - u₂) / u₂) ≤ u₁ - u₂:=by
      have : (17:ℝ) / u₂ ≤ 1:=(div_le_one hu2_pos).mpr hu2
      have hdiff : 0 ≤ u₁ - u₂:=by linarith
      calc
        ((17:ℕ):ℝ)*((u₁ - u₂) / u₂)=((17:ℝ) / u₂)*(u₁ - u₂):=by norm_num;ring
        _ ≤ 1*(u₁ - u₂):=mlmr this hdiff
        _=u₁ - u₂:=one_mul _
    exact h3.trans (exp_le_exp.mpr h4)
  have hmul : u₁ ^17*exp (-u₁) ≤ u₂ ^17*exp (-u₂):=by
    have h1 : (u₁ / u₂) ^17*exp (-u₁) ≤ exp (u₁ - u₂)*exp (-u₁):=mlmr hratio (enn _)
    rw [← exp_add,show u₁ - u₂+-u₁=-u₂ by ring,div_pow] at h1
    have h2:=mlml h1 (pnn hu2_pos.le 17);have hne : u₂ ^17 ≠ 0:=pow_ne_zero 17 hu2_pos.ne'
    have hlhs : u₂ ^17*(u₁ ^17 / u₂ ^17*exp (-u₁))=u₁ ^17*exp (-u₁):=by field_simp [hne]
    linarith
  exact hmul
private lemma spweb (D zcut w:ℝ) (hD : 1 < D) (hzcut : 2 ≤ zcut)
    (hw : zcut < w) (hsw : 17 < log D / log w) :
    ∑ p ∈ (range (Nat.floor w+1)).filter (fun p : ℕ => p.Prime∧zcut < (p:ℝ)∧(p:ℝ) < w),(2:ℝ) / (p:ℝ)*(1 / (log (p:ℝ)) ^16)*exp (-log D / log (p:ℝ)) ≤ (4*exp 1) / (log w) ^16*(1 / log w+1 / (log D / log w - 17))*exp (-log D / log w):=by
  have hw0 : 0 < w:=by linarith
  have hlogw : 0 < log w:=lpos (by linarith);have hlogD : 0 < log D:=lpos hD
  let L₀ : ℝ:=log w
  let sw : ℝ:=log D / L₀
  have hsw17 : 0 < sw - 17:=by linarith
  let S:=(range (Nat.floor w+1)).filter (fun p : ℕ => p.Prime∧zcut < (p:ℝ)∧(p:ℝ) < w)
  let J : ℕ:=Nat.floor L₀+1
  let slice (j:ℕ):=S.filter (fun p : ℕ => w*exp (-((j:ℝ)+1)) < (p:ℝ)∧(p:ℝ) ≤ w*exp (-(j:ℝ)))
  have hS_sub : S ⊆ (range J).biUnion slice:=by
    intro p hp;rcases mfmp hp with ⟨_,hpr,hpz,hpw⟩
    have hp0 : 0 < (p:ℝ):=by linarith
    have hlogwp : 0 < log (w / (p:ℝ)):=lpos ((one_lt_div hp0).mpr hpw)
    let j : ℕ:=Nat.floor (log (w / (p:ℝ)))
    have hlogwp_lt : log (w / (p:ℝ)) < L₀:=by rw [log_div hw0.ne' hp0.ne'];have : 0 < log (p:ℝ):=lpos (by linarith);linarith
    have hjJ : j < J:=by have : j ≤ Nat.floor L₀:=Nat.floor_mono hlogwp_lt.le;omega
    have hj_le : (j:ℝ) ≤ log (w / (p:ℝ)):=Nat.floor_le hlogwp.le;have hj_lt : log (w / (p:ℝ)) < (j:ℝ)+1:=Nat.lt_floor_add_one _
    have hlow : w*exp (-((j:ℝ)+1)) < (p:ℝ):=by
      have h1 : w / (p:ℝ) < exp ((j:ℝ)+1):=(log_lt_iff_lt_exp (div_pos hw0 hp0)).mp hj_lt;have h2:=mul_lt_mul_of_pos_right h1 (exp_pos (-((j:ℝ)+1)));rw [← exp_add,add_neg_cancel,exp_zero] at h2
      have h3 : w*exp (-((j:ℝ)+1)) / (p:ℝ) < 1:=by simpa [div_mul_eq_mul_div] using h2
      exact (div_lt_one hp0).mp h3
    have hhigh : (p:ℝ) ≤ w*exp (-(j:ℝ)):=by
      have h1 : exp (j:ℝ) ≤ w / (p:ℝ):=(Real.le_log_iff_exp_le (div_pos hw0 hp0)).mp hj_le;have h2:=mlmr h1 (enn (-(j:ℝ)));rw [← exp_add,add_neg_cancel,exp_zero] at h2
      have h3 : 1 ≤ w*exp (-(j:ℝ)) / (p:ℝ):=by simpa [div_mul_eq_mul_div] using h2
      exact (one_le_div hp0).mp h3
    exact mem_biUnion.mpr ⟨j,mrmpr hjJ,mfmpr ⟨hp,hlow,hhigh⟩⟩
  have hdisj : Set.PairwiseDisjoint (range J : Set ℕ) slice:=by
    intro j₁ _ j₂ _ hne
    change Disjoint (slice j₁) (slice j₂)
    rw [disjoint_left]
    intro p hp1 hp2;rcases mfmp hp1 with ⟨_,hl1,hh1⟩;rcases mfmp hp2 with ⟨_,hl2,hh2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj : (j₁:ℝ)+1 ≤ (j₂:ℝ):=by exact_mod_cast hlt
      have hexp : exp (-(j₂:ℝ)) ≤ exp (-((j₁:ℝ)+1)):=exp_le_exp.mpr (by linarith);have : w*exp (-(j₂:ℝ)) ≤ w*exp (-((j₁:ℝ)+1)):=mlml hexp hw0.le;linarith
    · have hj : (j₂:ℝ)+1 ≤ (j₁:ℝ):=by exact_mod_cast hgt
      have hexp : exp (-(j₁:ℝ)) ≤ exp (-((j₂:ℝ)+1)):=exp_le_exp.mpr (by linarith);have : w*exp (-(j₁:ℝ)) ≤ w*exp (-((j₂:ℝ)+1)):=mlml hexp hw0.le;linarith
  let term : ℕ→ℝ:=fun p =>
    (2:ℝ) / (p:ℝ)*(1 / (log (p:ℝ)) ^16)*exp (-log D / log (p:ℝ))
  have hterm_nonneg : ∀ p : ℕ,0 ≤ term p:=fun p => by
    dsimp [term]
    have : 0 ≤ (log (p:ℝ)) ^16:=by have : (16:ℕ)=2*8:=rfl;rw [this,pow_mul];positivity
    positivity
  have hsum_le : ∑ p ∈ S,term p ≤ ∑ j ∈ range J,∑ p ∈ slice j,term p:=by
    calc
      ∑ p ∈ S,term p ≤ ∑ p ∈ (range J).biUnion slice,term p:=slsn hS_sub fun p _ _ => hterm_nonneg p
      _=∑ j ∈ range J,∑ p ∈ slice j,term p:=sum_biUnion hdisj
  let q : ℝ:=exp (-((sw - 17) / L₀))
  have hslice_le : ∀ j ∈ range J,∑ p ∈ slice j,term p ≤ (4*exp 1 / L₀ ^17)*exp (-sw)*q ^ j:=by
    intro j _
    by_cases hne : (slice j).Nonempty
    · rcases hne with ⟨p₀,hp₀⟩
      rcases mfmp hp₀ with ⟨hp₀S,_,hp₀_hi⟩
      have hp₀_gt2 : 2 < (p₀:ℝ):=by have:=(mfmp hp₀S).2.2.1;linarith
      let tj : ℝ:=w*exp (-(j:ℝ))
      have htj_gt2 : 2 < tj:=lt_of_lt_of_le hp₀_gt2 hp₀_hi
      have htj_le_w : tj ≤ w:=by
        have : exp (-(j:ℝ)) ≤ 1:=exp_le_one_iff.mpr (by linarith [show (0:ℝ) ≤ (j:ℝ) by exact ncn j])
        simpa [tj] using mlml this hw0.le
      have hlog_tj : log tj=L₀ - (j:ℝ):=by dsimp [tj,L₀];rw [log_mul hw0.ne' (exp_pos _).ne',log_exp];ring
      have hlog_tj_pos : 0 < log tj:=lpos (by linarith)
      have hsw_tj : 17 ≤ log D / log tj:=by have h1 : log D / L₀ ≤ log D / log tj:=div_le_div_of_nonneg_left hlogD.le hlog_tj_pos (lll (by linarith) htj_le_w);linarith
      have hterm_slice : ∀ p ∈ slice j,term p ≤ 2*(log (p:ℝ) / (p:ℝ))*((1 / (log tj) ^17)*exp (-log D / log tj)):=by
        intro p hp;rcases mfmp hp with ⟨hpS,_,hp_hi⟩
        have hp_gt2 : 2 < (p:ℝ):=by have:=(mfmp hpS).2.2.1;linarith
        have hlogp_pos : 0 < log (p:ℝ):=lpos (by linarith);have hmono:=lewm hD (by linarith : 1 < (p:ℝ)) hp_hi hsw_tj
        have heq : term p=2*(log (p:ℝ) / (p:ℝ))*((1 / (log (p:ℝ)) ^17)*exp (-log D / log (p:ℝ))):=by dsimp [term];rw [pow_succ];field_simp [hlogp_pos.ne']
        rw [heq];exact mlml hmono (by positivity)
      have hsum_s1 : ∑ p ∈ slice j,term p ≤ (2*((1 / (log tj) ^17)*exp (-log D / log tj)))*∑ p ∈ slice j,log (p:ℝ) / (p:ℝ):=by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        linarith [hterm_slice p hp]
      have hsub_int : slice j ⊆ (range (Nat.floor tj+1)).filter
          (fun p : ℕ => p.Prime∧w*exp (-((j:ℝ)+1)) < (p:ℝ)):=by
        intro p hp;rcases mfmp hp with ⟨hpS,hp_lo,hp_hi⟩;have hpr:=(mfmp hpS).2.1;have hfl : p ≤ Nat.floor tj:=Nat.le_floor hp_hi;exact mfmpr ⟨mrmpr (by omega),hpr,hp_lo⟩
      have hlogdiv_le : ∑ p ∈ slice j,log (p:ℝ) / (p:ℝ) ≤ 2*exp 1:=by
        have ha : 0 < w*exp (-((j:ℝ)+1)):=by positivity
        have hab : w*exp (-((j:ℝ)+1)) ≤ tj:=by dsimp [tj];exact mlml (exp_le_exp.mpr (by linarith)) hw0.le
        have h1:=slsn
          (f:=fun p : ℕ => log (p:ℝ) / (p:ℝ)) hsub_int fun p hp _ => by
            have hpr:=(mfmp hp).2.1;exact div_nonneg (log_nonneg (by exact_mod_cast hpr.one_le)) (by positivity)
        have h2:=h1.trans (spldi _ tj ha hab)
        have hratio : tj / (w*exp (-((j:ℝ)+1)))=exp 1:=by dsimp [tj];rw [mul_div_mul_left _ _ hw0.ne',← exp_sub];congr 1;ring
        rw [hratio] at h2;exact h2
      have hf_bound : (1 / (log tj) ^17)*exp (-log D / log tj) ≤ (1 / L₀ ^17)*exp (-sw)*q ^ j:=by
        let r : ℝ:=L₀ / (L₀ - (j:ℝ))
        have hLsub : 0 < L₀ - (j:ℝ):=by linarith [hlog_tj,hlog_tj_pos]
        have hr1 : 1 ≤ r:=(one_le_div hLsub).mpr (by linarith)
        have h17 : r ^17*exp (-17*(r - 1)) ≤ 1:=by
          have h1 : r ≤ exp (r - 1):=by linarith [Real.add_one_le_exp (r - 1)]
          have h2 : r ^17 ≤ (exp (r - 1)) ^17:=pow_le_pow_left₀ (by linarith) h1 17;rw [← exp_nat_mul] at h2;have h3:=mlmr h2 (enn (-17*(r - 1)));rw [← exp_add] at h3
          have hz : ((17:ℕ):ℝ)*(r - 1)+-17*(r - 1)=0:=by push_cast;ring
          rw [hz,exp_zero] at h3;exact h3
        have hrsub : (j:ℝ) / L₀ ≤ r - 1:=by
          have heq : r - 1=(j:ℝ) / (L₀ - (j:ℝ)):=by dsimp [r];field_simp [hLsub.ne'];ring
          rw [heq];exact div_le_div_of_nonneg_left (ncn j) hLsub (by linarith)
        have hexp_q : exp (-(sw - 17)*(r - 1)) ≤ q ^ j:=by
          dsimp [q];rw [← exp_nat_mul]
          apply exp_le_exp.mpr
          have hmul : (sw - 17)*((j:ℝ) / L₀) ≤ (sw - 17)*(r - 1):=mlml hrsub hsw17.le
          have hrew : (j:ℝ)*-((sw - 17) / L₀)=-((sw - 17)*((j:ℝ) / L₀)):=by ring
          linarith
        have hrewL : (1 / (log tj) ^17)*exp (-log D / log tj)=(1 / L₀ ^17)*exp (-sw)*(r ^17*exp (-17*(r - 1)))*exp (-(sw - 17)*(r - 1)):=by
          rw [hlog_tj]
          have hpow : (1 / (L₀ - (j:ℝ)) ^17)=(1 / L₀ ^17)*r ^17:=by dsimp [r];rw [div_pow];field_simp [hlogw.ne',hLsub.ne'];exact (div_self hlogw.ne').symm
          have hexp_eq : exp (-log D / (L₀ - (j:ℝ)))=exp (-sw)*exp (-17*(r - 1))*exp (-(sw - 17)*(r - 1)):=by
            rw [← exp_add,← exp_add];congr 1;dsimp [sw,r];have hL0ne : L₀ ≠ 0:=hlogw.ne'
            have h1 : -log D / (L₀ - (j:ℝ))=-(log D / L₀)+-17*(L₀ / (L₀ - (j:ℝ)) - 1)+-(log D / L₀ - 17)*(L₀ / (L₀ - (j:ℝ)) - 1):=by field_simp [hL0ne,hLsub.ne'];ring
            exact h1
          rw [hpow,hexp_eq];ring
        rw [hrewL]
        have hmul1 : (1 / L₀ ^17)*exp (-sw)*(r ^17*exp (-17*(r - 1))) ≤ (1 / L₀ ^17)*exp (-sw):=by have:=mlml h17 (by positivity : 0 ≤ (1 / L₀ ^17)*exp (-sw));linarith
        exact mul_le_mul hmul1 hexp_q (enn _) (by positivity)
      calc
        ∑ p ∈ slice j,term p
            ≤ (2*((1 / (log tj) ^17)*exp (-log D / log tj)))*(2*exp 1) :=
          hsum_s1.trans (mlml hlogdiv_le (by positivity))
        _=(4*exp 1)*((1 / (log tj) ^17)*exp (-log D / log tj)):=by ring
        _ ≤ (4*exp 1)*((1 / L₀ ^17)*exp (-sw)*q ^ j):=mlml hf_bound (by positivity)
        _=(4*exp 1 / L₀ ^17)*exp (-sw)*q ^ j:=by ring
    · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
      positivity
  have hsum_q : ∑ j ∈ range J,q ^ j ≤ 1+L₀ / (sw - 17):=by
    let x : ℝ:=(sw - 17) / L₀
    have hx : 0 < x:=div_pos hsw17 hlogw;have hq_pos : 0 < q:=exp_pos _;have hq_lt1 : q < 1:=exp_lt_one_iff.mpr (by linarith);rw [geom_sum_eq hq_lt1.ne]
    have hrew : (q ^ J - 1) / (q - 1)=(1 - q ^ J) / (1 - q):=by
      have h1 : q - 1 ≠ 0:=by linarith
      have h2 : 1 - q ≠ 0:=by linarith
      field_simp [h1,h2];ring
    rw [hrew];have h1 : (1 - q ^ J) / (1 - q) ≤ 1 / (1 - q):=dldr (by linarith [pnn hq_pos.le J]) (by linarith)
    have h2 : 1 / (1 - q) ≤ 1+1 / x:=by
      have hexp : 1+x ≤ exp x:=by linarith [Real.add_one_le_exp x]
      have hq_le : q ≤ 1 / (1+x):=by dsimp [q];rw [le_div_iff₀ (by linarith)];have:=mlml hexp (enn (-x));rw [← exp_add,neg_add_cancel,exp_zero] at this;linarith
      have h1q : x / (1+x) ≤ 1 - q:=by
        have : 1 - 1 / (1+x)=x / (1+x):=by field_simp [(by linarith : 1+x ≠ 0)];ring
        linarith
      have hinv : 1 / (1 - q) ≤ 1 / (x / (1+x)):=one_div_le_one_div_of_le (div_pos hx (by linarith)) h1q
      have heq : 1 / (x / (1+x))=1+1 / x:=by field_simp [hx.ne',(by linarith : 1+x ≠ 0)];ring
      linarith
    have hinvx : 1 / x=L₀ / (sw - 17):=by dsimp [x];field_simp [hlogw.ne',hsw17.ne']
    linarith
  have hfinal:=hsum_le.trans (sum_le_sum hslice_le);rw [← mul_sum] at hfinal
  calc
    ∑ p ∈ S,term p
        ≤ (4*exp 1 / L₀ ^17)*exp (-sw)*(1+L₀ / (sw - 17)) :=
      hfinal.trans (mlml hsum_q (by positivity))
    _=(4*exp 1) / L₀ ^16*(1 / L₀+1 / (sw - 17))*exp (-sw):=by have hL0ne : L₀ ≠ 0:=hlogw.ne';rw [pow_succ];field_simp [hL0ne,hsw17.ne']
    _=(4*exp 1) / (log w) ^16*(1 / log w+1 / (log D / log w - 17))*exp (-log D / log w):=by dsimp [L₀,sw];rw [neg_div]
private noncomputable def Zc : ℕ:=Nat.ceil (exp (16*exp 2*Lc+2))+2
private noncomputable def Y0 : ℝ:=(Zc:ℝ) ^ Zc
private noncomputable def bN : ℕ:=Nat.ceil (max 250 (16*exp 2*Lc+18))+Zc
private noncomputable def Ac : ℝ:=2*Lc*((bN:ℝ)+1) ^16*exp ((bN:ℝ)+1)
private lemma Zcut_ge_two : 2 ≤ Zc:=by unfold Zc;omega
private lemma Y0_gt_one : 1 < Y0:=by
  unfold Y0
  have hz : (2:ℝ) ≤ (Zc:ℝ):=by exact_mod_cast Zcut_ge_two
  have h1 : (2:ℝ) ^ (2:ℕ) ≤ (Zc:ℝ) ^ Zc:=by
    calc
      (2:ℝ) ^ (2:ℕ) ≤ (2:ℝ) ^ Zc:=pow_le_pow_right₀ (by norm_num) Zcut_ge_two
      _ ≤ (Zc:ℝ) ^ Zc:=pow_le_pow_left₀ (by norm_num) hz Zc
  norm_num at h1
  linarith
private lemma log_Zcut_ge : 16*exp 2*Lc+2 ≤ log (Zc:ℝ):=by
  have h1 : exp (16*exp 2*Lc+2) ≤ (Zc:ℝ):=by unfold Zc;have hc : exp (16*exp 2*Lc+2) ≤ (Nat.ceil (exp (16*exp 2*Lc+2)):ℝ):=Nat.le_ceil _;push_cast;linarith
  exact (Real.le_log_iff_exp_le (by exact_mod_cast (by have:=Zcut_ge_two;omega : 0 < Zc))).mpr h1
private lemma betaNat_ge_250 : 250 ≤ bN:=by
  unfold bN;have h1 : (250:ℝ) ≤ (Nat.ceil (max 250 (16*exp 2*Lc+18)):ℝ):=(le_max_left _ _).trans (Nat.le_ceil _)
  have h2 : 250 ≤ Nat.ceil (max 250 (16*exp 2*Lc+18)):=by exact_mod_cast h1
  omega
private lemma betaNat_ge_Zcut : Zc ≤ bN:=by unfold bN;omega
private lemma betaNat_sub17_ge : 16*exp 2*Lc ≤ (bN:ℝ) - 17:=by
  unfold bN;have h1 : 16*exp 2*Lc+18 ≤ (Nat.ceil (max 250 (16*exp 2*Lc+18)):ℝ):=(le_max_right _ _).trans (Nat.le_ceil _);push_cast
  linarith [show (0:ℝ) ≤ (Zc:ℝ) by positivity]
private lemma Aconst_pos : 0 < Ac:=by unfold Ac;have hL:=Lconst_pos;positivity
private lemma bple15 :
    ((bN:ℝ)+1) ^16 ≤ exp ((bN:ℝ) - 15):=by
  have hb : (250:ℝ) ≤ (bN:ℝ):=by exact_mod_cast betaNat_ge_250
  let x : ℝ:=((bN:ℝ) - 15) / 16
  have hx : (14:ℝ) ≤ x:=by dsimp [x];linarith
  have hx0 : 0 ≤ x:=by linarith
  have hsum:=Real.sum_le_exp_of_nonneg hx0 4
  have h4 : ∑ i ∈ range 4,x ^ i / (i.factorial:ℝ)=1+x+x ^ 2 / 2+x ^ 3 / 6:=by simp [sum_range_succ,Nat.factorial]
  rw [h4] at hsum
  have hlin : (bN:ℝ)+1 ≤ exp x:=by
    have hcube : (bN:ℝ)+1 ≤ x ^ 3 / 6:=by
      have hx2 : 196 ≤ x ^ 2:=by nlinarith
      have h1 : 196 / 6*x ≤ x ^ 3 / 6:=by nlinarith
      dsimp [x] at h1 ⊢;linarith
    have hpos : 0 ≤ 1+x+x ^ 2 / 2:=by positivity
    linarith
  have hpow : ((bN:ℝ)+1) ^16 ≤ (exp x) ^16:=pow_le_pow_left₀ (by linarith) hlin 16;rw [← exp_nat_mul] at hpow
  have hmul : ((16:ℕ):ℝ)*x=(bN:ℝ) - 15:=by dsimp [x];ring
  rw [hmul] at hpow;exact hpow
private lemma speb {s : ℝ} (hs1 : 1 ≤ s) (hsb : s ≤ (bN:ℝ)+1) :
    (((bN:ℝ)+1) / s) ^16*exp (-((bN:ℝ)+1)) ≤ exp (-s):=by
  have hs0 : 0 < s:=by linarith
  by_cases hs16 : 16 ≤ s
  · have hratio : (((bN:ℝ)+1) / s) ^16 ≤ exp ((bN:ℝ)+1 - s):=by
      have h1 : ((bN:ℝ)+1) / s=1+((bN:ℝ)+1 - s) / s:=by field_simp [hs0.ne'];ring
      rw [h1]
      have h2 : 1+((bN:ℝ)+1 - s) / s ≤ exp (((bN:ℝ)+1 - s) / s):=by linarith [Real.add_one_le_exp (((bN:ℝ)+1 - s) / s)]
      have h3 : (1+((bN:ℝ)+1 - s) / s) ^16 ≤ (exp (((bN:ℝ)+1 - s) / s)) ^16:=pow_le_pow_left₀ (by have : 0 ≤ ((bN:ℝ)+1 - s) / s:=div_nonneg (by linarith) hs0.le;linarith) h2 16;rw [← exp_nat_mul] at h3
      have h4 : ((16:ℕ):ℝ)*(((bN:ℝ)+1 - s) / s) ≤ (bN:ℝ)+1 - s:=by
        have h16s : (16:ℝ) / s ≤ 1:=(div_le_one hs0).mpr hs16
        have hdiff : 0 ≤ (bN:ℝ)+1 - s:=by linarith
        calc
          ((16:ℕ):ℝ)*(((bN:ℝ)+1 - s) / s)
             =((16:ℝ) / s)*((bN:ℝ)+1 - s):=by norm_num;ring
          _ ≤ 1*((bN:ℝ)+1 - s):=mlmr h16s hdiff
          _=(bN:ℝ)+1 - s:=one_mul _
      exact h3.trans (exp_le_exp.mpr h4)
    have hmul:=mlmr hratio (enn (-((bN:ℝ)+1)));rw [← exp_add] at hmul
    have heq : (bN:ℝ)+1 - s+-((bN:ℝ)+1)=-s:=by ring
    rwa [heq] at hmul
  · have hdiv : ((bN:ℝ)+1) / s ≤ (bN:ℝ)+1:=div_le_self (by positivity) hs1
    have h1 : (((bN:ℝ)+1) / s) ^16 ≤ ((bN:ℝ)+1) ^16:=pow_le_pow_left₀ (by positivity) hdiv 16;have h2:=h1.trans bple15;have h3 : exp ((bN:ℝ) - 15) ≤ exp ((bN:ℝ)+1 - s):=exp_le_exp.mpr (by linarith);have hmul:=mlmr (h2.trans h3) (enn (-((bN:ℝ)+1)));rw [← exp_add] at hmul
    have heq : (bN:ℝ)+1 - s+-((bN:ℝ)+1)=-s:=by ring
    rwa [heq] at hmul
private noncomputable def inD (sign : Bool) (D:ℝ) (A : Finset ℕ) : Prop:=if hsmall : ∀ p ∈ A,p ≤ Zc then
    Y0 < D
  else
    have hne : A.Nonempty:=by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty;exact hsmall (by simp [hempty])
    let p:=A.max' hne
    have _hcard : (A.erase p).card < A.card:=card_erase_lt_of_mem (max'_mem A hne)
    if sign then
      (p:ℝ) ^ (bN+1) < D∧inD false (D / (p:ℝ)) (A.erase p)
    else
      (p:ℝ) < D∧inD true (D / (p:ℝ)) (A.erase p)
termination_by A.card
private lemma inD_small (sign : Bool) (D:ℝ) {A : Finset ℕ} (hsmall : ∀ p ∈ A,p ≤ Zc) :
    inD sign D A ↔ Y0 < D:=by
  rw [inD,dite_eq_left hsmall]
private lemma inD_insert_gt (sign : Bool) (D:ℝ) {p : ℕ} {A : Finset ℕ}
    (hp : Zc < p) (hmax : ∀ q ∈ A,q < p) :
    inD sign D (insert p A) ↔
      (if sign then (p:ℝ) ^ (bN+1) < D∧inD false (D / (p:ℝ)) A
       else (p:ℝ) < D∧inD true (D / (p:ℝ)) A):=by
  have hnot : ¬ ∀ q ∈ insert p A,q ≤ Zc:=by intro hall;have:=hall p (mem_insert_self p A);omega
  rw [inD,dite_eq_right hnot];have hne : (insert p A).Nonempty:=insert_nonempty p A
  have hmax_eq : (insert p A).max' hne=p:=by
    apply le_antisymm
    · apply max'_le
      intro q hq
      rcases mem_insert.mp hq with rfl | hqA
      · exact le_rfl
      · exact (hmax q hqA).le
    · exact le_max' (insert p A) p (mem_insert_self p A)
  have hp_not : p ∉ A:=fun h => lt_irrefl p (hmax p h);have herase : (insert p A).erase p=A:=erase_insert hp_not;simp only [hmax_eq,herase]
private lemma idpl (sign : Bool) (D:ℝ) (A : Finset ℕ)
    (hge2 : ∀ p ∈ A,2 ≤ p) (hD : inD sign D A) :
    (∏ p ∈ A,(p:ℝ)) < D:=by
  induction hn : A.card using Nat.strong_induction_on generalizing sign D A with
  | ind k ih =>
    by_cases hsmall : ∀ p ∈ A,p ≤ Zc
    · rw [inD_small sign D hsmall] at hD
      have hcard_le : A.card ≤ Zc:=by
        have hsub : A ⊆ Icc 1 Zc:=by intro p hp;exact mem_Icc.mpr ⟨by have:=hge2 p hp;omega,hsmall p hp⟩
        have:=card_le_card hsub;simpa [Nat.card_Icc] using this
      have hprod_nat : ∏ p ∈ A,p ≤ Zc ^ Zc:=by
        have h1 : ∏ p ∈ A,p ≤ ∏ _p ∈ A,Zc:=prod_le_prod fun p hp => hsmall p hp
        have h2 : (∏ _p ∈ A,Zc)=Zc ^ A.card:=by simp
        have h3 : Zc ^ A.card ≤ Zc ^ Zc:=Nat.pow_le_pow_right (by have:=Zcut_ge_two;omega) hcard_le;exact (h1.trans_eq h2).trans h3
      have hprod_real : (∏ p ∈ A,(p:ℝ)) ≤ Y0:=by
        unfold Y0
        have h1 : ((∏ p ∈ A,p:ℕ):ℝ) ≤ ((Zc ^ Zc:ℕ):ℝ):=by exact_mod_cast hprod_nat
        simpa using h1
      linarith
    · have hne : A.Nonempty:=by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty;exact hsmall (by simp [hempty])
      let p:=A.max' hne
      have hp_mem : p ∈ A:=max'_mem A hne
      have hp_gt : Zc < p:=by
        by_contra hle
        apply hsmall
        intro q hq;have:=le_max' A q hq;omega
      let A':=A.erase p
      have hmax : ∀ q ∈ A',q < p:=by intro q hq;rcases mem_erase.mp hq with ⟨hqne,hqA⟩;exact lt_of_le_of_ne (le_max' A q hqA) hqne
      have hA_eq : insert p A'=A:=insert_erase hp_mem
      have hcard' : A'.card < k:=by rw [← hn];exact card_erase_lt_of_mem hp_mem
      have hge2' : ∀ q ∈ A',2 ≤ q:=fun q hq => hge2 q (mem_of_mem_erase hq)
      have hp_pos : (0:ℝ) < (p:ℝ):=by exact_mod_cast (by have:=hge2 p hp_mem;omega : 0 < p)
      rw [← hA_eq,inD_insert_gt sign D hp_gt hmax] at hD
      have hrec : (∏ q ∈ A',(q:ℝ)) < D / (p:ℝ):=by
        cases sign
        · simp only [Bool.false_eq_true,↓reduceIte] at hD
          exact ih A'.card hcard' true (D / (p:ℝ)) A' hge2' hD.2 rfl
        · simp only [↓reduceIte] at hD
          exact ih A'.card hcard' false (D / (p:ℝ)) A' hge2' hD.2 rfl
      have hp_not : p ∉ A':=notMem_erase p A;rw [← hA_eq,prod_insert hp_not];exact (lt_div_iff₀' hp_pos).mp hrec
private lemma sib :
    ∀ k : ℕ,∀ B : Finset ℕ,B.card=k→(∀ p ∈ B,2 ≤ p)→(∀ D : ℝ,Y0 < D→(if B=∅ then (1:ℝ) else 0) ≤ ∑ A ∈ B.powerset.filter (fun A => inD true D A),(-1:ℝ) ^ A.card)∧(∀ D : ℝ,Y0 < D→(∀ p ∈ B,Zc < p→(p:ℝ)*Y0 < D)→∑ A ∈ B.powerset.filter (fun A => inD false D A),(-1:ℝ) ^ A.card ≤ (if B=∅ then (1:ℝ) else 0)):=by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro B hcard hge2
    by_cases hsmall : ∀ p ∈ B,p ≤ Zc
    · constructor
      · intro D hD
        have hfilt : B.powerset.filter (fun A => inD true D A)=B.powerset:=by
          ext A
          simp only [mem_filter,mem_powerset,and_iff_left_iff_imp]
          intro hAB;rw [inD_small true D (fun p hp => hsmall p (hAB hp))];exact hD
        rw [hfilt]
        have heq : ∑ A ∈ B.powerset,(-1:ℝ) ^ A.card=if B=∅ then (1:ℝ) else 0:=by
          by_cases hB : B=∅
          · subst hB;simp
          · rw [ite_eq_right hB]
            have h1:=prod_add (s:=B) (f:=fun _ => (-1:ℝ)) (g:=fun _ => (1:ℝ))
            have hzero : ∏ _x ∈ B,((-1:ℝ)+1)=0:=by rcases nonempty_iff_ne_empty.mpr hB with ⟨a,ha⟩;exact prod_eq_zero ha (by norm_num)
            rw [hzero] at h1
            have h2 : ∑ t ∈ B.powerset,(∏ _i ∈ t,(-1:ℝ))*(∏ _i ∈ B \ t,(1:ℝ))=∑ A ∈ B.powerset,(-1:ℝ) ^ A.card:=by apply sum_congr rfl;intro A _;simp
            linarith
        linarith
      · intro D hD _
        have hfilt : B.powerset.filter (fun A => inD false D A)=B.powerset:=by
          ext A
          simp only [mem_filter,mem_powerset,and_iff_left_iff_imp]
          intro hAB;rw [inD_small false D (fun p hp => hsmall p (hAB hp))];exact hD
        rw [hfilt]
        have heq : ∑ A ∈ B.powerset,(-1:ℝ) ^ A.card=if B=∅ then (1:ℝ) else 0:=by
          by_cases hB : B=∅
          · subst hB;simp
          · rw [ite_eq_right hB]
            have h1:=prod_add (s:=B) (f:=fun _ => (-1:ℝ)) (g:=fun _ => (1:ℝ))
            have hzero : ∏ _x ∈ B,((-1:ℝ)+1)=0:=by rcases nonempty_iff_ne_empty.mpr hB with ⟨a,ha⟩;exact prod_eq_zero ha (by norm_num)
            rw [hzero] at h1
            have h2 : ∑ t ∈ B.powerset,(∏ _i ∈ t,(-1:ℝ))*(∏ _i ∈ B \ t,(1:ℝ))=∑ A ∈ B.powerset,(-1:ℝ) ^ A.card:=by apply sum_congr rfl;intro A _;simp
            linarith
        linarith
    · have hne : B.Nonempty:=by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty;exact hsmall (by simp [hempty])
      have hBne : B ≠ ∅:=nonempty_iff_ne_empty.mp hne
      let p:=B.max' hne
      have hp_mem : p ∈ B:=max'_mem B hne
      have hp_gt : Zc < p:=by
        by_contra hle
        apply hsmall
        intro q hq;have:=le_max' B q hq;omega
      let B':=B.erase p
      have hmax : ∀ q ∈ B',q < p:=by intro q hq;rcases mem_erase.mp hq with ⟨hqne,hqB⟩;exact lt_of_le_of_ne (le_max' B q hqB) hqne
      have hB_eq : insert p B'=B:=insert_erase hp_mem;have hp_not : p ∉ B':=notMem_erase p B
      have hcard' : B'.card < k:=by rw [← hcard];exact card_erase_lt_of_mem hp_mem
      have hge2' : ∀ q ∈ B',2 ≤ q:=fun q hq => hge2 q (mem_of_mem_erase hq);have hIH:=ih B'.card hcard' B' rfl hge2';have hsplit : ∀ (sign : Bool) (D:ℝ),∑ A ∈ B.powerset.filter (fun A => inD sign D A),(-1:ℝ) ^ A.card=(∑ A ∈ B'.powerset.filter (fun A => inD sign D A),(-1:ℝ) ^ A.card) -
              if (if sign then (p:ℝ) ^ (bN+1) < D else (p:ℝ) < D) then
                ∑ A' ∈ B'.powerset.filter (fun A' => inD (!sign) (D / (p:ℝ)) A'),(-1:ℝ) ^ A'.card
              else 0:=by
        intro sign D;rw [← hB_eq,powerset_insert]
        have hdisj : Disjoint B'.powerset (B'.powerset.image (insert p)):=by
          rw [disjoint_left]
          intro A hA1 hA2;rcases mem_image.mp hA2 with ⟨A',_,rfl⟩;exact hp_not (mem_powerset.mp hA1 (mem_insert_self p A'))
        rw [filter_union,sum_union (disjoint_filter_filter hdisj)]
        have hinj : Set.InjOn (insert p) (B'.powerset : Set (Finset ℕ)):=by intro A₁ hA1 A₂ hA2 heq;have h1 : p ∉ A₁:=fun h => hp_not (mem_powerset.mp hA1 h);have h2 : p ∉ A₂:=fun h => hp_not (mem_powerset.mp hA2 h);have:=congrArg (fun s => s.erase p) heq;simpa [erase_insert h1,erase_insert h2] using this
        have hpart2 : ∑ A ∈ (B'.powerset.image (insert p)).filter (fun A => inD sign D A),(-1:ℝ) ^ A.card=- (if (if sign then (p:ℝ) ^ (bN+1) < D else (p:ℝ) < D) then
                ∑ A' ∈ B'.powerset.filter (fun A' => inD (!sign) (D / (p:ℝ)) A'),(-1:ℝ) ^ A'.card
              else 0):=by
          rw [filter_image,sum_image (fun A₁ hA1 A₂ hA2 =>
            hinj (mfmp hA1).1 (mfmp hA2).1)]
          by_cases hcond : (if sign then (p:ℝ) ^ (bN+1) < D else (p:ℝ) < D)
          · rw [ite_eq_left hcond,← sum_neg_distrib]
            apply sum_congr
            · ext A'
              simp only [mem_filter,mem_powerset]
              constructor
              · rintro ⟨hA'B',hD'⟩
                rw [inD_insert_gt sign D hp_gt (fun q hq => hmax q (hA'B' hq))] at hD'
                cases sign <;> simp_all
              · rintro ⟨hA'B',hD'⟩
                refine ⟨hA'B',?_⟩
                rw [inD_insert_gt sign D hp_gt (fun q hq => hmax q (hA'B' hq))]
                cases sign <;> simp_all
            · intro A' hA'
              have hpA' : p ∉ A':=fun h => hp_not (mem_powerset.mp (mfmp hA').1 h);rw [card_insert_of_notMem hpA',pow_succ];ring
          · rw [ite_eq_right hcond,neg_zero]
            apply sum_eq_zero
            intro A' hA'
            exfalso
            rcases mfmp hA' with ⟨hA'B',hD'⟩;rw [inD_insert_gt sign D hp_gt (fun q hq => hmax q (mem_powerset.mp hA'B' hq))] at hD'
            cases sign <;> simp only [Bool.false_eq_true,↓reduceIte] at hcond hD' <;> exact hcond hD'.1
        rw [hpart2];ring
      constructor
      · intro D hD
        rw [ite_eq_right hBne,hsplit true D];simp only [↓reduceIte,Bool.not_true]
        by_cases hpD : (p:ℝ) ^ (bN+1) < D
        · rw [ite_eq_left hpD]
          have hp_pos : (0:ℝ) < (p:ℝ):=by exact_mod_cast (by have:=hge2 p hp_mem;omega : 0 < p)
          have hDp_gt : (p:ℝ) ^ bN < D / (p:ℝ):=by rw [lt_div_iff₀ hp_pos,← pow_succ];exact hpD
          have hY0_le : Y0 ≤ (p:ℝ) ^ bN:=by
            unfold Y0
            have hpz : (Zc:ℝ) ≤ (p:ℝ):=by exact_mod_cast hp_gt.le
            calc
              (Zc:ℝ) ^ Zc ≤ (Zc:ℝ) ^ bN:=pow_le_pow_right₀ (by exact_mod_cast (by have:=Zcut_ge_two;omega : 1 ≤ Zc)) betaNat_ge_Zcut
              _ ≤ (p:ℝ) ^ bN:=pow_le_pow_left₀ (by positivity) hpz bN
          have hDp_Y0 : Y0 < D / (p:ℝ):=lt_of_le_of_lt hY0_le hDp_gt
          have hq_lt : ∀ q ∈ B',Zc < q→(q:ℝ)*Y0 < D / (p:ℝ):=by
            intro q hq _
            have hqp : (q:ℝ) < (p:ℝ):=by exact_mod_cast hmax q hq
            have hY0_p : Y0 ≤ (p:ℝ) ^ Zc:=by unfold Y0;exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp_gt.le) Zc
            have h1 : (q:ℝ)*Y0 < (p:ℝ)*(p:ℝ) ^ Zc:=mul_lt_mul_of_nonneg_of_pos hqp hY0_p (by positivity) (lt_of_lt_of_le (by linarith [Y0_gt_one]) hY0_p)
            have h2 : (p:ℝ)*(p:ℝ) ^ Zc ≤ (p:ℝ) ^ bN:=by
              rw [← pow_succ']
              apply pow_le_pow_right₀ (by exact_mod_cast (by have:=hge2 p hp_mem;omega : 1 ≤ p))
              unfold bN
              have h250 : 250 ≤ Nat.ceil (max 250 (16*exp 2*Lc+18)):=by have : (250:ℝ) ≤ (Nat.ceil (max 250 (16*exp 2*Lc+18)):ℝ):=(le_max_left _ _).trans (Nat.le_ceil _);exact_mod_cast this
              omega
            linarith
          have h1:=hIH.1 D hD;have h2:=hIH.2 (D / (p:ℝ)) hDp_Y0 hq_lt;linarith
        · rw [ite_eq_right hpD,sub_zero]
          have h1:=hIH.1 D hD
          have h0 : (0:ℝ) ≤ if B'=∅ then 1 else 0:=by split_ifs <;> norm_num
          linarith
      · intro D hD hltD
        rw [ite_eq_right hBne,hsplit false D];simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false]
        have hp_pos : (0:ℝ) < (p:ℝ):=by exact_mod_cast (by have:=hge2 p hp_mem;omega : 0 < p)
        have hpY0 : (p:ℝ)*Y0 < D:=hltD p hp_mem hp_gt
        have hpD : (p:ℝ) < D:=by nlinarith [Y0_gt_one]
        have hDp_Y0 : Y0 < D / (p:ℝ):=(lt_div_iff₀' hp_pos).mpr hpY0;rw [ite_eq_left hpD];have h1:=hIH.2 D hD (fun q hq hqz => hltD q (mem_of_mem_erase hq) hqz);have h2:=hIH.1 (D / (p:ℝ)) hDp_Y0;linarith
private def Pl (N:ℕ) : Finset ℕ:=(range N).filter NP
private noncomputable def Vl (g : ℕ→ℝ) (N:ℕ) : ℝ:=∏ p ∈ Pl N,(1 - g p)
private noncomputable def Mv (g : ℕ→ℝ) (sign : Bool) (D:ℝ) (N:ℕ) : ℝ:=∑ A ∈ (Pl N).powerset.filter (fun A => inD sign D A),(-1:ℝ) ^ A.card*∏ p ∈ A,g p
private noncomputable def Ep (g : ℕ→ℝ) (D:ℝ) (N:ℕ) : ℝ:=Mv g true D N - Vl g N
private noncomputable def Em (g : ℕ→ℝ) (D:ℝ) (N:ℕ) : ℝ:=Vl g N - Mv g false D N
private lemma P_lt_succ_prime {n : ℕ} (hn : n.Prime) :
    Pl (n+1)=insert n (Pl n):=by
  ext x
  simp only [Pl,mem_filter,mem_range,mem_insert]
  constructor
  · rintro ⟨hx,hxpr⟩
    by_cases hxn : x=n
    · left;exact hxn
    · right;exact ⟨by omega,hxpr⟩
  · rintro (rfl | ⟨hx,hxpr⟩)
    · exact ⟨by omega,hn⟩
    · exact ⟨by omega,hxpr⟩
private lemma P_lt_succ_not_prime {n : ℕ} (hn : ¬ n.Prime) :
    Pl (n+1)=Pl n:=by
  ext x
  simp only [Pl,mem_filter,mem_range]
  constructor
  · rintro ⟨hx,hxpr⟩
    refine ⟨?_,hxpr⟩
    by_contra hge
    have : x=n:=by omega
    subst this
    exact hn hxpr
  · rintro ⟨hx,hxpr⟩
    exact ⟨by omega,hxpr⟩
private lemma Mveq (g : ℕ→ℝ) (sign : Bool) (D:ℝ) (N:ℕ)
    (hD : Y0 < D) (hN : N ≤ Zc+1) :
    Mv g sign D N=Vl g N:=by
  unfold Mv Vl
  have hfilt : (Pl N).powerset.filter (fun A => inD sign D A)=(Pl N).powerset:=by
    ext A
    simp only [mem_filter,mem_powerset,and_iff_left_iff_imp]
    intro hAP;rw [inD_small sign D]
    · exact hD
    · intro p hp
      have hpN:=mrmp (mfmp (hAP hp)).1;omega
  rw [hfilt]
  have hprod : ∏ p ∈ Pl N,(1 - g p)=∑ A ∈ (Pl N).powerset,(-1:ℝ) ^ A.card*∏ p ∈ A,g p:=by
    have h1:=prod_add (s:=Pl N) (f:=fun p => -g p) (g:=fun _ => (1:ℝ))
    have heq : ∏ p ∈ Pl N,(1 - g p)=∏ p ∈ Pl N,(-g p+(1:ℝ)):=by apply prod_congr rfl;intro _ _;ring
    rw [heq,h1]
    apply sum_congr rfl
    intro A _;simp only [prod_const_one,mul_one,prod_neg]
  exact hprod.symm
private lemma Mvsp (g : ℕ→ℝ) (sign : Bool) (D:ℝ) {n : ℕ}
    (hn : n.Prime) (hgt : Zc < n) :
    Mv g sign D (n+1)=Mv g sign D n -
      if (if sign then (n:ℝ) ^ (bN+1) < D else (n:ℝ) < D) then
        g n*Mv g (!sign) (D / (n:ℝ)) n
      else 0:=by
  unfold Mv;rw [P_lt_succ_prime hn,powerset_insert]
  have hn_not : n ∉ Pl n:=by simp [Pl]
  have hdisj : Disjoint (Pl n).powerset ((Pl n).powerset.image (insert n)):=by
    rw [disjoint_left]
    intro A hA1 hA2;rcases mem_image.mp hA2 with ⟨A',_,rfl⟩;exact hn_not (mem_powerset.mp hA1 (mem_insert_self n A'))
  rw [filter_union,sum_union (disjoint_filter_filter hdisj)]
  have hinj : Set.InjOn (insert n) ((Pl n).powerset : Set (Finset ℕ)):=by intro A₁ hA1 A₂ hA2 heq;have h1 : n ∉ A₁:=fun h => hn_not (mem_powerset.mp hA1 h);have h2 : n ∉ A₂:=fun h => hn_not (mem_powerset.mp hA2 h);have:=congrArg (fun s => s.erase n) heq;simpa [erase_insert h1,erase_insert h2] using this
  have hmax : ∀ q ∈ Pl n,q < n:=fun q hq => mrmp (mfmp hq).1;have hpart2 :
      ∑ A ∈ ((Pl n).powerset.image (insert n)).filter (fun A => inD sign D A),(-1:ℝ) ^ A.card*∏ p ∈ A,g p=- (if (if sign then (n:ℝ) ^ (bN+1) < D else (n:ℝ) < D) then
            g n*∑ A' ∈ (Pl n).powerset.filter (fun A' => inD (!sign) (D / (n:ℝ)) A'),(-1:ℝ) ^ A'.card*∏ p ∈ A',g p
          else 0):=by
    rw [filter_image,sum_image (fun A₁ hA1 A₂ hA2 =>
      hinj (mfmp hA1).1 (mfmp hA2).1)]
    by_cases hcond : (if sign then (n:ℝ) ^ (bN+1) < D else (n:ℝ) < D)
    · rw [ite_eq_left hcond,mul_sum,← sum_neg_distrib]
      apply sum_congr
      · ext A'
        simp only [mem_filter,mem_powerset]
        constructor
        · rintro ⟨hA'P,hD'⟩
          rw [inD_insert_gt sign D hgt (fun q hq => hmax q (hA'P hq))] at hD'
          cases sign <;> simp_all
        · rintro ⟨hA'P,hD'⟩
          refine ⟨hA'P,?_⟩
          rw [inD_insert_gt sign D hgt (fun q hq => hmax q (hA'P hq))]
          cases sign <;> simp_all
      · intro A' hA'
        have hnA' : n ∉ A':=fun h => hn_not (mem_powerset.mp (mfmp hA').1 h);rw [card_insert_of_notMem hnA',prod_insert hnA',pow_succ];ring
    · rw [ite_eq_right hcond,neg_zero]
      apply sum_eq_zero
      intro A' hA'
      exfalso
      rcases mfmp hA' with ⟨hA'P,hD'⟩;rw [inD_insert_gt sign D hgt (fun q hq => hmax q (mem_powerset.mp hA'P hq))] at hD'
      cases sign <;> simp only [Bool.false_eq_true,↓reduceIte] at hcond hD' <;> exact hcond hD'.1
  rw [hpart2];ring
private lemma Epes (g : ℕ→ℝ) (D:ℝ) (N:ℕ) (hD : Y0 < D) :
    Ep g D N=∑ p ∈ (Ico (Zc+1) N).filter NP,if (p:ℝ) ^ (bN+1) < D then g p*Em g (D / (p:ℝ)) p
        else g p*Vl g p:=by
  induction N with
  | zero =>
    have h0 : Ep g D 0=0:=by unfold Ep;rw [Mveq g true D 0 hD (Nat.zero_le _),sub_self]
    rw [h0];simp
  | succ n ih =>
    by_cases hle : n ≤ Zc
    · have h0 : Ep g D (n+1)=0:=by
        unfold Ep;rw [Mveq g true D (n+1) hD (by omega),sub_self]
      rw [h0];have hemp : Ico (Zc+1) (n+1)=∅:=Ico_eq_empty (by omega);simp [hemp]
    · have hgt : Zc < n:=by omega
      have hIco : Ico (Zc+1) (n+1)=insert n (Ico (Zc+1) n):=by ext x;simp only [mem_Ico,mem_insert];omega
      have hn_not : n ∉ Ico (Zc+1) n:=by simp
      by_cases hpr : n.Prime
      · have hfilt : (Ico (Zc+1) (n+1)).filter NP=insert n ((Ico (Zc+1) n).filter NP):=by
          rw [hIco,filter_insert,ite_eq_left hpr]
        rw [hfilt,sum_insert (by simp),← ih];unfold Ep Em Vl;rw [Mvsp g true D hpr hgt,P_lt_succ_prime hpr,prod_insert (by simp [Pl])];simp only [↓reduceIte,Bool.not_true]
        split_ifs <;> ring
      · have hfilt : (Ico (Zc+1) (n+1)).filter NP=(Ico (Zc+1) n).filter NP:=by
          rw [hIco,filter_insert,ite_eq_right hpr]
        rw [hfilt,← ih];unfold Ep Mv Vl;rw [P_lt_succ_not_prime hpr]
private lemma Emes (g : ℕ→ℝ) (D:ℝ) (N:ℕ) (hD : Y0 < D)
    (hN : ∀ p ∈ Pl N,(p:ℝ) < D) :
    Em g D N=∑ p ∈ (Ico (Zc+1) N).filter NP,g p*Ep g (D / (p:ℝ)) p:=by
  induction N with
  | zero =>
    have h0 : Em g D 0=0:=by unfold Em;rw [Mveq g false D 0 hD (Nat.zero_le _),sub_self]
    rw [h0];simp
  | succ n ih =>
    have hN' : ∀ p ∈ Pl n,(p:ℝ) < D:=fun p hp =>
      hN p (mfmpr ⟨mrmpr (by have:=mrmp (mfmp hp).1;omega),(mfmp hp).2⟩)
    by_cases hle : n ≤ Zc
    · have h0 : Em g D (n+1)=0:=by
        unfold Em;rw [Mveq g false D (n+1) hD (by omega),sub_self]
      rw [h0];have hemp : Ico (Zc+1) (n+1)=∅:=Ico_eq_empty (by omega);simp [hemp]
    · have hgt : Zc < n:=by omega
      have hIco : Ico (Zc+1) (n+1)=insert n (Ico (Zc+1) n):=by ext x;simp only [mem_Ico,mem_insert];omega
      by_cases hpr : n.Prime
      · have hfilt : (Ico (Zc+1) (n+1)).filter NP=insert n ((Ico (Zc+1) n).filter NP):=by
          rw [hIco,filter_insert,ite_eq_left hpr]
        rw [hfilt,sum_insert (by simp),← ih hN'];have hnD : (n:ℝ) < D:=hN n (mfmpr ⟨mrmpr (by omega),hpr⟩);unfold Em Ep Vl;rw [Mvsp g false D hpr hgt,P_lt_succ_prime hpr,prod_insert (by simp [Pl])];simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,ite_eq_left hnD];ring
      · have hfilt : (Ico (Zc+1) (n+1)).filter NP=(Ico (Zc+1) n).filter NP:=by
          rw [hIco,filter_insert,ite_eq_right hpr]
        rw [hfilt,← ih hN'];unfold Em Mv Vl;rw [P_lt_succ_not_prime hpr]
private lemma V_lt_eq_V_real (ρ : ℕ→ℕ) (N:ℕ) :
    Vl (fun l => (ρ l:ℝ) / (l:ℝ)) N=∏ l ∈ (range (Nat.floor (N:ℝ)+1)).filter (fun l : ℕ => l.Prime∧(l:ℝ) < (N:ℝ)),(1 - (ρ l:ℝ) / (l:ℝ)):=by
  unfold Vl Pl
  apply prod_congr _ (fun _ _ => rfl)
  ext l
  simp only [mem_filter,mem_range,Nat.floor_natCast]
  constructor
  · rintro ⟨hl,hpr⟩
    exact ⟨by omega,hpr,by exact_mod_cast hl⟩
  · rintro ⟨_,hpr,hlt⟩
    exact ⟨by exact_mod_cast hlt,hpr⟩
private lemma Vlrl (ρ : ℕ→ℕ) (p:ℕ) (z:ℝ) (hp : 2 ≤ p) (hpz : (p:ℝ) ≤ z)
    (N:ℕ) (hNz : ∀ l ∈ Pl N,(l:ℝ) < z) (hρ : ∀ l : ℕ,l.Prime→(l:ℝ) < z→ρ l ≤ min 2 (l - 1)) :
    Vl (fun l => (ρ l:ℝ) / (l:ℝ)) p ≤ Lc*(log z / log (p:ℝ)) ^16*Vl (fun l => (ρ l:ℝ) / (l:ℝ)) N:=by
  have hfac_pos : ∀ l : ℕ,l.Prime→(l:ℝ) < z→0 < 1 - (ρ l:ℝ) / (l:ℝ):=by
    intro l hpr hlz;have h1 : ρ l ≤ l - 1:=le_trans (hρ l hpr hlz) (min_le_right _ _)
    have hcast : (ρ l:ℝ) ≤ (l:ℝ) - 1:=by
      have : (ρ l:ℝ) ≤ ((l - 1:ℕ):ℝ):=by exact_mod_cast h1
      rwa [Nat.cast_sub hpr.one_le,Nat.cast_one] at this
    have hlpos : (0:ℝ) < (l:ℝ):=by exact_mod_cast hpr.pos
    have hdiv : (ρ l:ℝ) / (l:ℝ) < 1:=(div_lt_one hlpos).mpr (by linarith);linarith
  let Pz:=(range (Nat.floor z+1)).filter (fun l : ℕ => l.Prime∧(l:ℝ) < z)
  have hVN_ge : ∏ l ∈ Pz,(1 - (ρ l:ℝ) / (l:ℝ)) ≤ Vl (fun l => (ρ l:ℝ) / (l:ℝ)) N:=by
    unfold Vl
    have hsub : Pl N ⊆ Pz:=by intro l hl;have hlz : (l:ℝ) < z:=hNz l hl;have hpr:=(mfmp hl).2;have hfl : l ≤ Nat.floor z:=Nat.le_floor hlz.le;exact mfmpr ⟨mrmpr (by omega),hpr,hlz⟩
    have hsplit : ∏ l ∈ Pz,(1 - (ρ l:ℝ) / (l:ℝ))=(∏ l ∈ Pl N,(1 - (ρ l:ℝ) / (l:ℝ)))*(∏ l ∈ Pz \ Pl N,(1 - (ρ l:ℝ) / (l:ℝ))):=by rw [← prod_union disjoint_sdiff_self_right,union_sdiff_of_subset hsub]
    have hle1 : ∏ l ∈ Pz \ Pl N,(1 - (ρ l:ℝ) / (l:ℝ)) ≤ 1:=by
      have haux : ∀ T : Finset ℕ,(∀ l ∈ T,0 ≤ 1 - (ρ l:ℝ) / (l:ℝ))→(∀ l ∈ T,1 - (ρ l:ℝ) / (l:ℝ) ≤ 1)→∏ l ∈ T,(1 - (ρ l:ℝ) / (l:ℝ)) ≤ 1:=by
        intro T
        induction T using Finset.induction_on with
        | empty => intros;simp
        | insert a s ha ih =>
          intro h0 h1;rw [prod_insert ha];have hs0 : 0 ≤ ∏ l ∈ s,(1 - (ρ l:ℝ) / (l:ℝ)):=prod_nonneg fun l hl => h0 l (mem_insert_of_mem hl);have hs1:=ih (fun l hl => h0 l (mem_insert_of_mem hl))
            (fun l hl => h1 l (mem_insert_of_mem hl))
          have ha1:=h1 a (mem_insert_self a s)
          nlinarith
      exact haux (Pz \ Pl N)
        (fun l hl => (hfac_pos l (mfmp (mem_sdiff.mp hl).1).2.1
          (mfmp (mem_sdiff.mp hl).1).2.2).le)
        (fun l _ => by
          have : 0 ≤ (ρ l:ℝ) / (l:ℝ):=div_nonneg (ncn _) (ncn _);linarith)
    have hVN_pos : 0 ≤ ∏ l ∈ Pl N,(1 - (ρ l:ℝ) / (l:ℝ)):=prod_nonneg fun l hl => (hfac_pos l (mfmp hl).2 (hNz l hl)).le;rw [hsplit]
    nlinarith
  have hPz_pos : 0 < ∏ l ∈ Pz,(1 - (ρ l:ℝ) / (l:ℝ)):=prod_pos fun l hl => hfac_pos l (mfmp hl).2.1 (mfmp hl).2.2;have hrat:=Vrb ρ (p:ℝ) z (by exact_mod_cast hp) hpz hρ;rw [← V_lt_eq_V_real ρ p] at hrat;have h1 : Vl (fun l => (ρ l:ℝ) / (l:ℝ)) p ≤ Lc*(log z / log (p:ℝ)) ^16*∏ l ∈ Pz,(1 - (ρ l:ℝ) / (l:ℝ)):=(div_le_iff₀ hPz_pos).mp hrat
  have hcoeff_nonneg : 0 ≤ Lc*(log z / log (p:ℝ)) ^16:=by
    have:=Lconst_pos;have hlogp : 0 < log (p:ℝ):=lpos (by exact_mod_cast (by omega : 1 < p))
    have hlogz : 0 < log z:=lpos (by linarith [show (2:ℝ) ≤ (p:ℝ) by exact_mod_cast hp])
    positivity
  exact h1.trans (mlml hVN_ge hcoeff_nonneg)
private lemma Edb (ρ : ℕ→ℕ) (zmax:ℝ) (hρ : ∀ l : ℕ,l.Prime→(l:ℝ) < zmax→ρ l ≤ min 2 (l - 1)) :
    ∀ N : ℕ,(∀ p ∈ Pl N,(p:ℝ) < zmax)→(∀ D z : ℝ,Y0 < D→2 ≤ z→z ≤ zmax→z ≤ D→(∀ p ∈ Pl N,(p:ℝ) < z)→0 ≤ Ep (fun l => (ρ l:ℝ) / (l:ℝ)) D N∧Ep (fun l => (ρ l:ℝ) / (l:ℝ)) D N ≤ Ac*Vl (fun l => (ρ l:ℝ) / (l:ℝ)) N*exp (-log D / log z))∧(∀ D z : ℝ,Y0 < D→2 ≤ z→z ≤ zmax→z ^ bN ≤ D→(∀ p ∈ Pl N,(p:ℝ) < z)→0 ≤ Em (fun l => (ρ l:ℝ) / (l:ℝ)) D N∧Em (fun l => (ρ l:ℝ) / (l:ℝ)) D N ≤ Ac*Vl (fun l => (ρ l:ℝ) / (l:ℝ)) N*exp (-log D / log z)):=by
  let g : ℕ→ℝ:=fun l => (ρ l:ℝ) / (l:ℝ)
  have hg_nonneg : ∀ l : ℕ,0 ≤ g l:=fun l => by dsimp [g];positivity
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hNzmax
    have hV_nonneg : ∀ M : ℕ,M ≤ N→0 ≤ Vl g M:=by
      intro M hMN;unfold Vl
      apply prod_nonneg
      intro l hl;have hlN : l ∈ Pl N:=mfmpr
        ⟨mrmpr (lt_of_lt_of_le (mrmp (mfmp hl).1) hMN),(mfmp hl).2⟩
      have hpr:=(mfmp hl).2;have h1 : ρ l ≤ l - 1:=le_trans (hρ l hpr (hNzmax l hlN)) (min_le_right _ _)
      have hcast : (ρ l:ℝ) ≤ (l:ℝ) - 1:=by
        have : (ρ l:ℝ) ≤ ((l - 1:ℕ):ℝ):=by exact_mod_cast h1
        rwa [Nat.cast_sub hpr.one_le,Nat.cast_one] at this
      have hlpos : (0:ℝ) < (l:ℝ):=by exact_mod_cast hpr.pos
      have : g l ≤ 1:=by dsimp [g];rw [div_le_one hlpos];linarith
      linarith
    have htc : ∀ (D z w:ℝ),Y0 < D→2 ≤ z→z ≤ zmax→z ≤ D→(∀ p ∈ Pl N,(p:ℝ) < z)→(Zc:ℝ) < w→w ≤ z→w ^ bN ≤ D→(log z / log w) ^16*exp (-log D / log w) ≤ exp (-log D / log z)→∑ p ∈ (Ico (Zc+1) N).filter (fun p : ℕ => p.Prime∧(p:ℝ) < w),g p*(Ac*Vl g p*exp (-log (D / (p:ℝ)) / log (p:ℝ))) ≤ (1 / 2:ℝ)*(Ac*Vl g N*exp (-log D / log z)):=by
      intro D z w hD hz2 hzzmax hzD hNz hZw hwz hwD hratio_exp;have hD1 : 1 < D:=lt_trans Y0_gt_one hD
      have hZ2 : (2:ℝ) ≤ (Zc:ℝ):=by exact_mod_cast Zcut_ge_two
      have hlogw : 0 < log w:=lpos (by linarith);have hlogz : 0 < log z:=lpos (by linarith);have hlogD : 0 < log D:=lpos hD1
      have hsw_ge : (bN:ℝ) ≤ log D / log w:=by rw [le_div_iff₀ hlogw];have h1 : log (w ^ bN) ≤ log D:=lll (pow_pos (by linarith) _) hwD;rwa [log_pow] at h1
      have hsw17 : 17 < log D / log w:=by
        have : (250:ℝ) ≤ (bN:ℝ):=by exact_mod_cast betaNat_ge_250
        linarith
      let S:=(Ico (Zc+1) N).filter (fun p : ℕ => p.Prime∧(p:ℝ) < w)
      have hterm_le : ∀ p ∈ S,g p*(Ac*Vl g p*exp (-log (D / (p:ℝ)) / log (p:ℝ))) ≤ (Ac*exp 1*Lc*Vl g N*(log z) ^16)*((2:ℝ) / (p:ℝ)*(1 / (log (p:ℝ)) ^16)*exp (-log D / log (p:ℝ))):=by
        intro p hp;rcases mfmp hp with ⟨hpI,hpr,hpw⟩;rcases mem_Ico.mp hpI with ⟨hpZ,hpN⟩;have hpP : p ∈ Pl N:=mfmpr ⟨mrmpr hpN,hpr⟩;have hpz : (p:ℝ) < z:=hNz p hpP;have hp2 : 2 ≤ p:=hpr.two_le
        have hp0 : (0:ℝ) < (p:ℝ):=by exact_mod_cast hpr.pos
        have hlogp : 0 < log (p:ℝ):=lpos (by exact_mod_cast hpr.one_lt)
        have hg_le : g p ≤ (2:ℝ) / (p:ℝ):=by
          dsimp [g]
          have h2 : (ρ p:ℝ) ≤ 2:=by exact_mod_cast le_trans (hρ p hpr (hNzmax p hpP)) (min_le_left _ _)
          exact dldr h2 hp0.le
        have hV_le:=Vlrl ρ p z hp2 hpz.le N hNz (fun l hl hlz => hρ l hl (lt_of_lt_of_le hlz hzzmax))
        have hexp_eq : exp (-log (D / (p:ℝ)) / log (p:ℝ))=exp 1*exp (-log D / log (p:ℝ)):=by rw [log_div (by linarith) hp0.ne',← exp_add];congr 1;field_simp [hlogp.ne'];ring
        rw [hexp_eq]
        have h1 : g p*(Ac*Vl g p*(exp 1*exp (-log D / log (p:ℝ)))) ≤ ((2:ℝ) / (p:ℝ))*(Ac*(Lc*(log z / log (p:ℝ)) ^16*Vl g N)*(exp 1*exp (-log D / log (p:ℝ)))):=by
          apply mul_le_mul hg_le
          · apply mlmr
            · exact mlml hV_le Aconst_pos.le
            · positivity
          · exact mnn (mnn Aconst_pos.le (hV_nonneg p hpN.le)) (by positivity)
          · positivity
        refine h1.trans_eq ?_
        rw [div_pow];ring
      have hsub_sl : S ⊆ (range (Nat.floor w+1)).filter
          (fun p : ℕ => p.Prime∧(Zc:ℝ) < (p:ℝ)∧(p:ℝ) < w):=by
        intro p hp;rcases mfmp hp with ⟨hpI,hpr,hpw⟩
        have hpZ : Zc < p:=by have:=(mem_Ico.mp hpI).1;omega
        have hfl : p ≤ Nat.floor w:=Nat.le_floor hpw.le
        exact mfmpr ⟨mrmpr (by omega),hpr,by exact_mod_cast hpZ,hpw⟩
      have hsum_sl : ∑ p ∈ S,((2:ℝ) / (p:ℝ)*(1 / (log (p:ℝ)) ^16)*exp (-log D / log (p:ℝ))) ≤ (4*exp 1) / (log w) ^16*(1 / log w+1 / (log D / log w - 17))*exp (-log D / log w):=by
        have h1:=slsn
          (f:=fun p : ℕ => (2:ℝ) / (p:ℝ)*(1 / (log (p:ℝ)) ^16)*exp (-log D / log (p:ℝ)))
          hsub_sl fun p hp _ => by
            have hpr:=(mfmp hp).2.1;have : 0 < log (p:ℝ):=lpos (by exact_mod_cast hpr.one_lt);positivity
        exact h1.trans (spweb D (Zc:ℝ) w hD1 hZ2 hZw hsw17)
      have hsum1 : ∑ p ∈ S,g p*(Ac*Vl g p*exp (-log (D / (p:ℝ)) / log (p:ℝ))) ≤ (Ac*exp 1*Lc*Vl g N*(log z) ^16)*((4*exp 1) / (log w) ^16*(1 / log w+1 / (log D / log w - 17))*exp (-log D / log w)):=by
        calc
          ∑ p ∈ S,g p*(Ac*Vl g p*exp (-log (D / (p:ℝ)) / log (p:ℝ)))
              ≤ ∑ p ∈ S,(Ac*exp 1*Lc*Vl g N*(log z) ^16)*((2:ℝ) / (p:ℝ)*(1 / (log (p:ℝ)) ^16)*exp (-log D / log (p:ℝ))) :=
            sum_le_sum hterm_le
          _=(Ac*exp 1*Lc*Vl g N*(log z) ^16)*∑ p ∈ S,((2:ℝ) / (p:ℝ)*(1 / (log (p:ℝ)) ^16)*exp (-log D / log (p:ℝ))):=by rw [← mul_sum]
          _ ≤ _:=mlml hsum_sl
            (mnn (mnn (mnn (mnn Aconst_pos.le (enn _)) Lconst_pos.le)
              (hV_nonneg N le_rfl)) (pnn hlogz.le 16))
      have hfactor_le : 4*exp 2*Lc*(1 / log w+1 / (log D / log w - 17)) ≤ 1 / 2:=by
        have h1 : 1 / log w ≤ 1 / (16*exp 2*Lc):=by
          have hlw : 16*exp 2*Lc ≤ log w:=by have hZ:=log_Zcut_ge;have hle : log (Zc:ℝ) ≤ log w:=lll (by linarith) hZw.le;linarith
          exact one_div_le_one_div_of_le (by have:=Lconst_pos;positivity) hlw
        have h2 : 1 / (log D / log w - 17) ≤ 1 / (16*exp 2*Lc):=by
          have hle : 16*exp 2*Lc ≤ log D / log w - 17:=by linarith [betaNat_sub17_ge]
          exact one_div_le_one_div_of_le (by have:=Lconst_pos;positivity) hle
        have hpos : 0 < 16*exp 2*Lc:=by have:=Lconst_pos;positivity
        have hsum12 : 1 / log w+1 / (log D / log w - 17) ≤ 2 / (16*exp 2*Lc):=by
          have : 1 / (16*exp 2*Lc)+1 / (16*exp 2*Lc)=2 / (16*exp 2*Lc):=by ring
          linarith
        calc
          4*exp 2*Lc*(1 / log w+1 / (log D / log w - 17))
              ≤ 4*exp 2*Lc*(2 / (16*exp 2*Lc)) :=
            mlml hsum12 (by have:=Lconst_pos;positivity)
          _=1 / 2:=by have hLne : Lc ≠ 0:=Lconst_pos.ne';have hene : exp 2 ≠ 0:=(exp_pos 2).ne';field_simp [hLne,hene];norm_num
      have hrew_rhs :
          (Ac*exp 1*Lc*Vl g N*(log z) ^16)*((4*exp 1) / (log w) ^16*(1 / log w+1 / (log D / log w - 17))*exp (-log D / log w)) =
          (4*exp 2*Lc*(1 / log w+1 / (log D / log w - 17)))*(Ac*Vl g N*((log z / log w) ^16*exp (-log D / log w))):=by
        have he2 : exp 1*exp 1=exp 2:=by rw [← exp_add];norm_num
        rw [div_pow]
        have h1 : exp 1*(4*exp 1)=4*exp 2:=by linarith
        calc
          Ac*exp 1*Lc*Vl g N*log z ^16*(4*exp 1 / log w ^16*(1 / log w+1 / (log D / log w - 17))*exp (-log D / log w))
             =(exp 1*(4*exp 1))*Lc*(1 / log w+1 / (log D / log w - 17))*(Ac*Vl g N*(log z ^16 / log w ^16*exp (-log D / log w))):=by ring
          _=_:=by rw [h1]
      rw [hrew_rhs] at hsum1;have hpart2 : Ac*Vl g N*((log z / log w) ^16*exp (-log D / log w)) ≤ Ac*Vl g N*exp (-log D / log z):=mlml hratio_exp (mnn Aconst_pos.le (hV_nonneg N le_rfl));have hcomb :
          (4*exp 2*Lc*(1 / log w+1 / (log D / log w - 17)))*(Ac*Vl g N*((log z / log w) ^16*exp (-log D / log w))) ≤
          (1 / 2:ℝ)*(Ac*Vl g N*exp (-log D / log z)) :=
        mul_le_mul hfactor_le hpart2
          (mnn (mnn Aconst_pos.le (hV_nonneg N le_rfl)) (by positivity))
          (by norm_num)
      exact hsum1.trans hcomb
    constructor
    · -- Ep bound
      intro D z hD hz2 hzzmax hzD hNz;rw [Epes g D N hD]
      have hterm_nonneg : ∀ p ∈ (Ico (Zc+1) N).filter NP,0 ≤ if (p:ℝ) ^ (bN+1) < D then g p*Em g (D / (p:ℝ)) p else g p*Vl g p:=by
        intro p hp;rcases mfmp hp with ⟨hpI,hpr⟩;rcases mem_Ico.mp hpI with ⟨hpZ,hpN⟩
        split_ifs with hpD
        · have hp_pos : (0:ℝ) < (p:ℝ):=by exact_mod_cast hpr.pos
          have hp_gt : Zc < p:=by omega
          have hDp_ge : (p:ℝ) ^ bN < D / (p:ℝ):=by rw [lt_div_iff₀ hp_pos,← pow_succ];exact hpD
          have hY0_le : Y0 ≤ (p:ℝ) ^ bN:=by
            unfold Y0
            calc
              (Zc:ℝ) ^ Zc ≤ (Zc:ℝ) ^ bN:=pow_le_pow_right₀ (by exact_mod_cast (by have:=Zcut_ge_two;omega : 1 ≤ Zc)) betaNat_ge_Zcut
              _ ≤ (p:ℝ) ^ bN:=pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp_gt.le) bN
          have hIHp:=ih p hpN (fun q hq => hNzmax q (mfmpr
            ⟨mrmpr (lt_trans (mrmp (mfmp hq).1) hpN),(mfmp hq).2⟩))
          have hpzmax : (p:ℝ) ≤ zmax:=(hNz p (mfmpr ⟨mrmpr hpN,hpr⟩)).le.trans hzzmax;have hEm:=(hIHp.2 (D / (p:ℝ)) (p:ℝ) (lt_of_le_of_lt hY0_le hDp_ge)
            (by exact_mod_cast hpr.two_le) hpzmax hDp_ge.le
            (fun q hq => by exact_mod_cast mrmp (mfmp hq).1)).1
          exact mnn (hg_nonneg p) hEm
        · exact mnn (hg_nonneg p) (hV_nonneg p hpN.le)
      refine ⟨sum_nonneg hterm_nonneg,?_⟩
      let Pbig:=(Ico (Zc+1) N).filter (fun p : ℕ => p.Prime∧¬ ((p:ℝ) ^ (bN+1) < D))
      let Psmall:=(Ico (Zc+1) N).filter (fun p : ℕ => p.Prime∧(p:ℝ) ^ (bN+1) < D)
      have hsplit_sum :
          (∑ p ∈ (Ico (Zc+1) N).filter NP,if (p:ℝ) ^ (bN+1) < D then g p*Em g (D / (p:ℝ)) p else g p*Vl g p) =
          (∑ p ∈ Pbig,g p*Vl g p)+(∑ p ∈ Psmall,g p*Em g (D / (p:ℝ)) p):=by
        rw [sum_ite,add_comm];congr 1 <;> (apply sum_congr _ (fun _ _ => rfl);ext p;simp [Pbig,Psmall,and_assoc])
      rw [hsplit_sum]
      have hT1 : ∑ p ∈ Pbig,g p*Vl g p ≤ (1 / 2:ℝ)*(Ac*Vl g N*exp (-log D / log z)):=by
        by_cases hne : Pbig.Nonempty
        · let pmin:=Pbig.min' hne
          have hpmin_mem : pmin ∈ Pbig:=min'_mem Pbig hne;rcases mfmp hpmin_mem with ⟨hpminI,hpmin_pr,hpmin_ge⟩;rcases mem_Ico.mp hpminI with ⟨_,hpminN⟩
          have htel : ∀ M : ℕ,pmin ≤ M→M ≤ N→∑ p ∈ (Ico pmin M).filter NP,g p*Vl g p=Vl g pmin - Vl g M:=by
            intro M
            induction M with
            | zero =>
              intro h1 _
              have h0 : pmin=0:=by omega
              simp [h0]
            | succ m ihm =>
              intro h1 h2
              by_cases hpm : pmin=m+1
              · rw [← hpm,Ico_self];simp
              · have hpm' : pmin ≤ m:=by omega
                have hIco : Ico pmin (m+1)=insert m (Ico pmin m):=by ext x;simp only [mem_Ico,mem_insert];omega
                by_cases hmpr : m.Prime
                · rw [hIco,filter_insert,ite_eq_left hmpr,sum_insert (by simp),ihm hpm' (by omega)]
                  unfold Vl;rw [P_lt_succ_prime hmpr,prod_insert (by simp [Pl])];ring
                · rw [hIco,filter_insert,ite_eq_right hmpr,ihm hpm' (by omega)]
                  unfold Vl;rw [P_lt_succ_not_prime hmpr]
          have hPbig_sub : Pbig ⊆ (Ico pmin N).filter NP:=by intro p hp;rcases mfmp hp with ⟨hpI,hpr,_⟩;exact mfmpr ⟨mem_Ico.mpr ⟨min'_le Pbig p hp,(mem_Ico.mp hpI).2⟩,hpr⟩
          have hT1_le_V : ∑ p ∈ Pbig,g p*Vl g p ≤ Vl g pmin:=by
            have h1:=slsn (f:=fun p : ℕ => g p*Vl g p) hPbig_sub
              fun p hp _ => mnn (hg_nonneg p) (hV_nonneg p (mem_Ico.mp (mfmp hp).1).2.le)
            rw [htel N hpminN.le le_rfl] at h1;linarith [hV_nonneg N le_rfl]
          have hpmin_z : (pmin:ℝ) < z:=hNz pmin (mfmpr ⟨mrmpr hpminN,hpmin_pr⟩);have hVrat:=Vlrl ρ pmin z hpmin_pr.two_le hpmin_z.le N hNz
            (fun l hl hlz => hρ l hl (lt_of_lt_of_le hlz hzzmax))
          have hD_le : D ≤ (pmin:ℝ) ^ (bN+1):=le_of_not_gt hpmin_ge;have hlogp : 0 < log (pmin:ℝ):=lpos (by exact_mod_cast hpmin_pr.one_lt);have hlogz : 0 < log z:=lpos (by linarith);have hlogD : 0 < log D:=lpos (lt_trans Y0_gt_one hD)
          have hlogD_le : log D ≤ ((bN:ℝ)+1)*log (pmin:ℝ):=by have h1:=lll (lt_trans (by linarith [Y0_gt_one]) hD) hD_le;rw [log_pow] at h1;push_cast at h1;exact h1
          have hratio_le : log z / log (pmin:ℝ) ≤ (bN:ℝ)+1:=by have hs1 : 1 ≤ log D / log z:=(one_le_div hlogz).mpr (lll (by linarith) hzD);have h1 : log z ≤ log D:=lll (by linarith) hzD;have h2 : log z ≤ ((bN:ℝ)+1)*log (pmin:ℝ):=h1.trans hlogD_le;exact (div_le_iff₀ hlogp).mpr h2
          have hs_le : log D / log z ≤ (bN:ℝ)+1:=by rw [div_le_iff₀ hlogz];have h1 : log (pmin:ℝ) ≤ log z:=lll (by exact_mod_cast hpmin_pr.pos) hpmin_z.le;exact hlogD_le.trans (mlml h1 (by positivity))
          have hexp_ge : exp (-((bN:ℝ)+1)) ≤ exp (-log D / log z):=by
            apply exp_le_exp.mpr
            rw [neg_div];linarith
          have hpow_le : (log z / log (pmin:ℝ)) ^16 ≤ ((bN:ℝ)+1) ^16:=pow_le_pow_left₀ (by positivity) hratio_le 16
          have h1 : Vl g pmin ≤ Lc*((bN:ℝ)+1) ^16*Vl g N:=by
            have:=mlmr
              (mlml hpow_le Lconst_pos.le) (hV_nonneg N le_rfl)
            exact hVrat.trans this
          have h2 : Lc*((bN:ℝ)+1) ^16*Vl g N ≤ (1 / 2:ℝ)*(Ac*Vl g N*exp (-log D / log z)):=by
            unfold Ac;have hmul:=mlml hexp_ge
              (mnn (mnn (mnn Lconst_pos.le (by positivity : (0:ℝ) ≤ ((bN:ℝ)+1) ^16))
                (enn ((bN:ℝ)+1))) (hV_nonneg N le_rfl))
            have hcancel : exp ((bN:ℝ)+1)*exp (-((bN:ℝ)+1))=1:=by rw [← exp_add,add_neg_cancel,exp_zero]
            calc
              Lc*((bN:ℝ)+1) ^16*Vl g N
                 =Lc*((bN:ℝ)+1) ^16*(exp ((bN:ℝ)+1)*exp (-((bN:ℝ)+1)))*Vl g N:=by rw [hcancel,mul_one]
              _=Lc*((bN:ℝ)+1) ^16*exp ((bN:ℝ)+1)*Vl g N*exp (-((bN:ℝ)+1)):=by ring
              _ ≤ Lc*((bN:ℝ)+1) ^16*exp ((bN:ℝ)+1)*Vl g N*exp (-log D / log z):=hmul
              _=(1 / 2:ℝ)*(2*Lc*((bN:ℝ)+1) ^16*exp ((bN:ℝ)+1)*Vl g N*exp (-log D / log z)):=by ring
          exact hT1_le_V.trans (h1.trans h2)
        · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
          exact mnn (by norm_num) (mnn (mnn Aconst_pos.le (hV_nonneg N le_rfl)) (enn _))
      have hT2 : ∑ p ∈ Psmall,g p*Em g (D / (p:ℝ)) p ≤ (1 / 2:ℝ)*(Ac*Vl g N*exp (-log D / log z)):=by
        let w : ℝ:=min z (exp (log D / ((bN:ℝ)+1)))
        by_cases hZw : (Zc:ℝ) < w
        · have hwz : w ≤ z:=min_le_left _ _
          have hwD : w ^ (bN+1) ≤ D:=by
            have hw1 : w ≤ exp (log D / ((bN:ℝ)+1)):=min_le_right _ _
            have h1 : w ^ (bN+1) ≤ (exp (log D / ((bN:ℝ)+1))) ^ (bN+1):=pow_le_pow_left₀ (by linarith [show (2:ℝ) ≤ (Zc:ℝ) by exact_mod_cast Zcut_ge_two]) hw1 _
            rw [← exp_nat_mul] at h1
            have hmul : ((bN+1:ℕ):ℝ)*(log D / ((bN:ℝ)+1))=log D:=by
              push_cast
              have hne : (bN:ℝ)+1 ≠ 0:=by positivity
              field_simp [hne]
            rw [hmul,exp_log (lt_trans (by linarith [Y0_gt_one]) hD)] at h1;exact h1
          have hPsmall_sub : Psmall ⊆ (Ico (Zc+1) N).filter (fun p : ℕ => p.Prime∧(p:ℝ) < w):=by
            intro p hp;rcases mfmp hp with ⟨hpI,hpr,hpD⟩;have hpN:=(mem_Ico.mp hpI).2;have hpz : (p:ℝ) < z:=hNz p (mfmpr ⟨mrmpr hpN,hpr⟩)
            have hpexp : (p:ℝ) < exp (log D / ((bN:ℝ)+1)):=by have h1 : log ((p:ℝ) ^ (bN+1)) < log D:=log_lt_log (pow_pos (by exact_mod_cast hpr.pos) _) hpD;rw [log_pow] at h1;push_cast at h1;have h2 : log (p:ℝ) < log D / ((bN:ℝ)+1):=(lt_div_iff₀' (by positivity)).mpr h1;exact (log_lt_iff_lt_exp (by exact_mod_cast hpr.pos)).mp h2
            exact mfmpr ⟨hpI,hpr,lt_min hpz hpexp⟩
          have hratio_exp : (log z / log w) ^16*exp (-log D / log w) ≤ exp (-log D / log z):=by
            by_cases hcase : z ≤ exp (log D / ((bN:ℝ)+1))
            · have hw_eq : w=z:=min_eq_left hcase
              rw [hw_eq,div_self (lpos (by linarith)).ne'];norm_num
            · push Not at hcase
              have hw_eq : w=exp (log D / ((bN:ℝ)+1)):=min_eq_right hcase.le
              have hlogw : log w=log D / ((bN:ℝ)+1):=by rw [hw_eq,log_exp]
              let s : ℝ:=log D / log z
              have hlogz : 0 < log z:=lpos (by linarith);have hlogD : 0 < log D:=lpos (lt_trans Y0_gt_one hD);have hs1 : 1 ≤ s:=(one_le_div hlogz).mpr (lll (by linarith) hzD)
              have hsb : s ≤ (bN:ℝ)+1:=by have h1 : log D / ((bN:ℝ)+1) < log z:=(Real.lt_log_iff_exp_lt (by linarith)).mpr hcase;dsimp [s];rw [div_le_iff₀ hlogz,mul_comm];exact ((div_lt_iff₀ (by positivity)).mp h1).le
              have hrew1 : log z / log w=((bN:ℝ)+1) / s:=by rw [hlogw];dsimp [s];field_simp [hlogz.ne',hlogD.ne']
              have hrew2 : -log D / log w=-((bN:ℝ)+1):=by rw [hlogw];field_simp [hlogD.ne',(by positivity : (bN:ℝ)+1 ≠ 0)]
              rw [hrew1,hrew2,show -log D / log z=-s by dsimp [s];rw [neg_div]]
              exact speb hs1 hsb
          have hterm_E : ∀ p ∈ Psmall,g p*Em g (D / (p:ℝ)) p ≤ g p*(Ac*Vl g p*exp (-log (D / (p:ℝ)) / log (p:ℝ))):=by
            intro p hp;rcases mfmp hp with ⟨hpI,hpr,hpD⟩;rcases mem_Ico.mp hpI with ⟨hpZ,hpN⟩
            have hp_pos : (0:ℝ) < (p:ℝ):=by exact_mod_cast hpr.pos
            have hp_gt : Zc < p:=by omega
            have hDp_ge : (p:ℝ) ^ bN < D / (p:ℝ):=by rw [lt_div_iff₀ hp_pos,← pow_succ];exact hpD
            have hY0_le : Y0 ≤ (p:ℝ) ^ bN:=by
              unfold Y0
              calc
                (Zc:ℝ) ^ Zc ≤ (Zc:ℝ) ^ bN:=pow_le_pow_right₀ (by exact_mod_cast (by have:=Zcut_ge_two;omega : 1 ≤ Zc)) betaNat_ge_Zcut
                _ ≤ (p:ℝ) ^ bN:=pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp_gt.le) bN
            have hIHp:=ih p hpN (fun q hq => hNzmax q (mfmpr
              ⟨mrmpr (lt_trans (mrmp (mfmp hq).1) hpN),(mfmp hq).2⟩))
            have hpzmax : (p:ℝ) ≤ zmax:=(hNz p (mfmpr ⟨mrmpr hpN,hpr⟩)).le.trans hzzmax;have hEm:=(hIHp.2 (D / (p:ℝ)) (p:ℝ) (lt_of_le_of_lt hY0_le hDp_ge)
              (by exact_mod_cast hpr.two_le) hpzmax hDp_ge.le
              (fun q hq => by exact_mod_cast mrmp (mfmp hq).1)).2
            exact mlml hEm (hg_nonneg p)
          have h1:=(sum_le_sum hterm_E).trans
            (slsn
              (f:=fun p : ℕ => g p*(Ac*Vl g p*exp (-log (D / (p:ℝ)) / log (p:ℝ))))
              hPsmall_sub fun p hp _ =>
                mnn (hg_nonneg p) (mnn (mnn Aconst_pos.le
                  (hV_nonneg p (mem_Ico.mp (mfmp hp).1).2.le)) (enn _)))
          exact h1.trans (htc D z w hD hz2 hzzmax hzD hNz hZw hwz ((pow_le_pow_right₀ (by have : (2:ℝ) ≤ (Zc:ℝ):=(by exact_mod_cast Zcut_ge_two);linarith) (Nat.le_succ _)).trans hwD) hratio_exp)
        · have hemp : Psmall=∅:=by
            ext p
            simp only [Psmall,mem_filter,mem_Ico,notMem_empty,iff_false,not_and]
            intro hpI hpr hpD
            have hpZ : (Zc:ℝ) < (p:ℝ):=by exact_mod_cast (show Zc < p by omega)
            have hpz : (p:ℝ) < z:=hNz p (mfmpr ⟨mrmpr hpI.2,hpr⟩)
            have hpexp : (p:ℝ) < exp (log D / ((bN:ℝ)+1)):=by have h1 : log ((p:ℝ) ^ (bN+1)) < log D:=log_lt_log (pow_pos (by exact_mod_cast hpr.pos) _) hpD;rw [log_pow] at h1;push_cast at h1;have h2 : log (p:ℝ) < log D / ((bN:ℝ)+1):=(lt_div_iff₀' (by positivity)).mpr h1;exact (log_lt_iff_lt_exp (by exact_mod_cast hpr.pos)).mp h2
            exact hZw (lt_trans hpZ (lt_min hpz hpexp))
          rw [hemp,sum_empty];exact mnn (by norm_num) (mnn (mnn Aconst_pos.le (hV_nonneg N le_rfl)) (enn _))
      linarith [hT1,hT2]
    · -- Em bound (for z ^ bN ≤ D)
      intro D z hD hz2 hzzmax hzD_beta hNz
      have hzD : z ≤ D:=by
        have h1 : z ≤ z ^ bN:=by have:=pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ z) (by have:=betaNat_ge_250;omega : 1 ≤ bN);simpa using this
        linarith
      have hN_lt_D : ∀ p ∈ Pl N,(p:ℝ) < D:=fun p hp => lt_of_lt_of_le (hNz p hp) hzD;rw [Emes g D N hD hN_lt_D]
      have hterm_both : ∀ p ∈ (Ico (Zc+1) N).filter NP,0 ≤ g p*Ep g (D / (p:ℝ)) p∧g p*Ep g (D / (p:ℝ)) p ≤ g p*(Ac*Vl g p*exp (-log (D / (p:ℝ)) / log (p:ℝ))):=by
        intro p hp;rcases mfmp hp with ⟨hpI,hpr⟩;rcases mem_Ico.mp hpI with ⟨hpZ,hpN⟩
        have hp_pos : (0:ℝ) < (p:ℝ):=by exact_mod_cast hpr.pos
        have hp_gt : Zc < p:=by omega
        have hpz : (p:ℝ) < z:=hNz p (mfmpr ⟨mrmpr hpN,hpr⟩);have hpD_beta : (p:ℝ) ^ bN < D:=lt_of_lt_of_le (pow_lt_pow_left₀ hpz hp_pos.le (by have:=betaNat_ge_250;omega)) hzD_beta
        have hDp_ge : (p:ℝ) ^ (bN - 1) < D / (p:ℝ):=by
          rw [lt_div_iff₀ hp_pos,← pow_succ]
          have hsub : bN - 1+1=bN:=by have:=betaNat_ge_250;omega
          rwa [hsub]
        have hY0_le : Y0 ≤ (p:ℝ) ^ (bN - 1):=by
          unfold Y0
          have hZle : Zc ≤ bN - 1:=by
            unfold bN
            have h250 : 250 ≤ Nat.ceil (max 250 (16*exp 2*Lc+18)):=by have : (250:ℝ) ≤ (Nat.ceil (max 250 (16*exp 2*Lc+18)):ℝ):=(le_max_left _ _).trans (Nat.le_ceil _);exact_mod_cast this
            omega
          calc
            (Zc:ℝ) ^ Zc ≤ (Zc:ℝ) ^ (bN - 1):=pow_le_pow_right₀ (by exact_mod_cast (by have:=Zcut_ge_two;omega : 1 ≤ Zc)) hZle
            _ ≤ (p:ℝ) ^ (bN - 1):=pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp_gt.le) _
        have hp_le_Dp : (p:ℝ) ≤ D / (p:ℝ):=by
          have h1 : (p:ℝ) ≤ (p:ℝ) ^ (bN - 1):=by
            have:=pow_le_pow_right₀ (by exact_mod_cast hpr.one_le : (1:ℝ) ≤ (p:ℝ))
              (by have:=betaNat_ge_250;omega : 1 ≤ bN - 1)
            simpa using this
          linarith
        have hIHp:=ih p hpN (fun q hq => hNzmax q (mfmpr
          ⟨mrmpr (lt_trans (mrmp (mfmp hq).1) hpN),(mfmp hq).2⟩))
        have hEp:=hIHp.1 (D / (p:ℝ)) (p:ℝ) (lt_of_le_of_lt hY0_le hDp_ge)
          (by exact_mod_cast hpr.two_le) (hpz.le.trans hzzmax) hp_le_Dp
          (fun q hq => by exact_mod_cast mrmp (mfmp hq).1)
        exact ⟨mnn (hg_nonneg p) hEp.1,mlml hEp.2 (hg_nonneg p)⟩
      refine ⟨sum_nonneg fun p hp => (hterm_both p hp).1,?_⟩
      by_cases hZz : (Zc:ℝ) < z
      · have h1:=sum_le_sum fun p hp => (hterm_both p hp).2
        have hlogz : 0 < log z:=lpos (by linarith)
        have hEqSet : (Ico (Zc+1) N).filter NP=(Ico (Zc+1) N).filter (fun p : ℕ => p.Prime∧(p:ℝ) < z):=by
          ext p;simp only [mem_filter,mem_Ico]
          exact ⟨fun ⟨hI,hpr⟩ => ⟨hI,hpr,hNz p (mfmpr ⟨mrmpr hI.2,hpr⟩)⟩,fun ⟨hI,hpr,_⟩ => ⟨hI,hpr⟩⟩
        have htc0:=htc D z z hD hz2 hzzmax hzD hNz hZz le_rfl hzD_beta (by rw [div_self hlogz.ne',one_pow,one_mul]);rw [← hEqSet] at htc0;have hnn : 0 ≤ Ac*Vl g N*exp (-log D / log z):=mnn (mnn Aconst_pos.le (hV_nonneg N le_rfl)) (enn _);linarith [h1.trans htc0]
      · have hemp : (Ico (Zc+1) N).filter NP=∅:=by
          ext p
          simp only [mem_filter,mem_Ico,notMem_empty,iff_false,not_and]
          intro hpI hpr;have hpz : (p:ℝ) < z:=hNz p (mfmpr ⟨mrmpr hpI.2,hpr⟩)
          have hpZ : (Zc:ℝ) < (p:ℝ):=by exact_mod_cast (show Zc < p by omega)
          exact hZz (lt_trans hpZ hpz)
        rw [hemp,sum_empty];exact mnn (mnn Aconst_pos.le (hV_nonneg N le_rfl)) (enn _)
end Aux
open Aux in
open Real Finset Aux in
theorem Conjectures.Goldbach.KcOmegaFundamentalSieve : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (z0 y : ℝ) (ρ : ℕ → ℕ) (Cls : ℕ → Finset ℕ) (K : Finset ℤ) (X : ℝ),
      2 ≤ z0 → z0 < y → 0 < X →
      (∀ l : ℕ, Nat.Prime l → (l:ℝ) ≤ z0 → (Cls l).card = ρ l ∧ ρ l ≤ min 2 (l - 1) ∧ ∀ c ∈ Cls l, c < l) →
      (∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, (p:ℝ) ≤ z0) → (d:ℝ) < y → ∃ rd : ℝ, |rd| ≤ (∏ p ∈ d.primeFactors, (ρ p : ℝ)) ∧ (((K.filter (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p:ℤ)) ∈ Cls p)).card : ℝ) = X * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d:ℝ) + rd)) →
      let s : ℝ := Real.log y / Real.log z0
      let V : ℝ := ∏ l ∈ (Finset.range (Nat.floor z0 + 1)).filter Nat.Prime, (1 - (ρ l : ℝ) / (l:ℝ))
      |(((K.filter (fun m => ∀ l ∈ (Finset.range (Nat.floor z0 + 1)).filter Nat.Prime, Int.toNat (m % (l:ℤ)) ∉ Cls l)).card : ℝ) - X * V)| ≤ C * (X * V * Real.exp (-s) + y * Real.log y)) := by
  classical
  let VminY0 : ℝ:=∏ l ∈ Pl (Nat.floor Y0+1),(1 / (l:ℝ))
  have hVmin_pos : 0 < VminY0:=prod_pos fun l hl => one_div_pos.mpr (by exact_mod_cast (mfmp hl).2.pos)
  let Csmall : ℝ:=(2 / VminY0)*exp (log Y0 / log 2)+4
  let Cbig : ℝ:=max (Ac+3) (exp (bN:ℝ)+3)
  refine ⟨max Csmall Cbig+1,by
    have h1 : 0 < Cbig:=lt_of_lt_of_le (by have:=Aconst_pos;linarith) (le_max_left _ _);linarith [le_max_right Csmall Cbig],?_⟩
  intro z0 y ρ Cls K X hz0 hz0y hX hCls hA s V
  let N : ℕ:=Nat.floor z0+1
  let P : Finset ℕ:=Pl N
  let g : ℕ→ℝ:=fun l => (ρ l:ℝ) / (l:ℝ)
  have hP_eq : P=(range (Nat.floor z0+1)).filter NP:=rfl;have hV_eq : V=Vl g N:=rfl
  have hp_le_z0 : ∀ l ∈ P,(l:ℝ) ≤ z0:=by intro l hl;have hfl : l ≤ Nat.floor z0:=Nat.lt_succ_iff.mp (mrmp (mfmp hl).1);exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le (by linarith))
  have hV_pos : 0 < V:=by
    dsimp [V]
    apply prod_pos
    intro l hl;have hpr:=(mfmp hl).2;have hle:=(hCls l hpr (hp_le_z0 l hl)).2.1;have h1 : ρ l ≤ l - 1:=le_trans hle (min_le_right _ _)
    have hcast : (ρ l:ℝ) ≤ (l:ℝ) - 1:=by
      have : (ρ l:ℝ) ≤ ((l - 1:ℕ):ℝ):=by exact_mod_cast h1
      rwa [Nat.cast_sub hpr.one_le,Nat.cast_one] at this
    have hlpos : (0:ℝ) < (l:ℝ):=by exact_mod_cast hpr.pos
    have : (ρ l:ℝ) / (l:ℝ) < 1:=(div_lt_one hlpos).mpr (by linarith);linarith
  have hy2 : 2 < y:=lt_of_le_of_lt hz0 hz0y;have hylog_pos : 0 < y*log y:=mul_pos (by linarith) (lpos (by linarith))
  have hC_ge_small : Csmall ≤ max Csmall Cbig+1:=by linarith [le_max_left Csmall Cbig]
  have hC_ge_big : Cbig ≤ max Csmall Cbig+1:=by linarith [le_max_right Csmall Cbig]
  let bad : ℤ→ℕ→Prop:=fun m l => Int.toNat (Int.emod m (l:ℤ)) ∈ Cls l
  let Scount : ℝ:=((K.filter (fun m => ∀ l ∈ P,¬ bad m l)).card:ℝ)
  change |Scount - X*V| ≤ (max Csmall Cbig+1)*(X*V*exp (-s)+y*log y)
  by_cases hyY0 : y ≤ Y0
  · -- Small y <= Y0 case
    have hK_card : (K.card:ℝ) ≤ X+1:=by
      rcases hA 1 squarefree_one (by simp) (by norm_num;linarith) with ⟨r1,hr1,hcard1⟩
      have hfilt1 : K.filter (fun m => ∀ p ∈ (1:ℕ).primeFactors,Int.toNat (Int.emod m (p:ℤ)) ∈ Cls p)=K:=by ext m;simp
      change ((K.filter (fun m => ∀ p ∈ (1:ℕ).primeFactors,Int.toNat (Int.emod m (p:ℤ)) ∈ Cls p)).card:ℝ)=_ at hcard1
      rw [hfilt1] at hcard1;simp only [Nat.primeFactors_one,prod_empty,Nat.cast_one,mul_one,div_one] at hr1 hcard1;have : r1 ≤ 1:=(abs_le.mp hr1).2;linarith
    have hS_le_K : Scount ≤ (K.card:ℝ):=by dsimp [Scount];exact_mod_cast card_le_card (filter_subset _ K)
    have hS_nonneg : 0 ≤ Scount:=by dsimp [Scount];positivity
    have hV_ge_min : VminY0 ≤ V:=by
      have hsub : P ⊆ Pl (Nat.floor Y0+1):=by intro l hl;have hpr:=(mfmp hl).2;have hlY0 : (l:ℝ) ≤ Y0:=(hp_le_z0 l hl).trans (hz0y.le.trans hyY0);have hfl : l ≤ Nat.floor Y0:=Nat.le_floor hlY0;exact mfmpr ⟨mrmpr (by omega),hpr⟩
      have hterm_ge : ∀ l ∈ P,(1 / (l:ℝ)) ≤ 1 - (ρ l:ℝ) / (l:ℝ):=by
        intro l hl;have hpr:=(mfmp hl).2;have h1 : ρ l ≤ l - 1:=le_trans (hCls l hpr (hp_le_z0 l hl)).2.1 (min_le_right _ _)
        have hcast : (ρ l:ℝ) ≤ (l:ℝ) - 1:=by
          have : (ρ l:ℝ) ≤ ((l - 1:ℕ):ℝ):=by exact_mod_cast h1
          rwa [Nat.cast_sub hpr.one_le,Nat.cast_one] at this
        have hlpos : (0:ℝ) < (l:ℝ):=by exact_mod_cast hpr.pos
        rw [one_sub_div hlpos.ne'];exact dldr (by linarith) hlpos.le
      have hprod_aux : ∀ T : Finset ℕ,(∀ l ∈ T,0 ≤ (1:ℝ) / (l:ℝ))→(∀ l ∈ T,(1:ℝ) / (l:ℝ) ≤ 1 - (ρ l:ℝ) / (l:ℝ))→∏ l ∈ T,(1:ℝ) / (l:ℝ) ≤ ∏ l ∈ T,(1 - (ρ l:ℝ) / (l:ℝ)):=by
        intro T
        induction T using Finset.induction_on with
        | empty => intros;simp
        | insert a t ha ih =>
          intro h0 hle;rw [prod_insert ha,prod_insert ha];exact mul_le_mul (hle a (mem_insert_self a t))
            (ih (fun l hl => h0 l (mem_insert_of_mem hl))
                (fun l hl => hle l (mem_insert_of_mem hl)))
            (prod_nonneg fun l hl => h0 l (mem_insert_of_mem hl))
            (le_trans (h0 a (mem_insert_self a t)) (hle a (mem_insert_self a t)))
      have h1 : ∏ l ∈ P,(1:ℝ) / (l:ℝ) ≤ V:=hprod_aux P (fun _ _ => by positivity) hterm_ge
      have h2 : VminY0 ≤ ∏ l ∈ P,(1:ℝ) / (l:ℝ):=by
        dsimp [VminY0]
        have hsp : ∏ l ∈ Pl (Nat.floor Y0+1),(1:ℝ) / (l:ℝ)=(∏ l ∈ P,(1:ℝ) / (l:ℝ))*(∏ l ∈ Pl (Nat.floor Y0+1) \ P,(1:ℝ) / (l:ℝ)):=by rw [← prod_union disjoint_sdiff_self_right,union_sdiff_of_subset hsub]
        have hle1 : ∏ l ∈ Pl (Nat.floor Y0+1) \ P,(1:ℝ) / (l:ℝ) ≤ 1:=by
          have ha : ∀ T : Finset ℕ,(∀ l ∈ T,0 ≤ (1:ℝ) / (l:ℝ))→(∀ l ∈ T,(1:ℝ) / (l:ℝ) ≤ 1)→∏ l ∈ T,(1:ℝ) / (l:ℝ) ≤ 1:=by
            intro T
            induction T using Finset.induction_on with
            | empty => intros;simp
            | insert a t ha ih =>
              intro h0 h1;rw [prod_insert ha];have ht0 : 0 ≤ ∏ l ∈ t,(1:ℝ) / (l:ℝ):=prod_nonneg fun l hl => h0 l (mem_insert_of_mem hl);have ht1:=ih (fun l hl => h0 l (mem_insert_of_mem hl))
                (fun l hl => h1 l (mem_insert_of_mem hl))
              have ha1:=h1 a (mem_insert_self a t)
              nlinarith
          exact ha _ (fun _ _ => by positivity) fun l hl => by
            have hpr:=(mfmp (mem_sdiff.mp hl).1).2;exact div_le_one_of_le₀ (by exact_mod_cast hpr.one_le) (by positivity)
        have hP0 : 0 ≤ ∏ l ∈ P,(1:ℝ) / (l:ℝ):=prod_nonneg fun _ _ => by positivity
        rw [hsp]
        nlinarith
      exact h2.trans h1
    have hs_le : s ≤ log Y0 / log 2:=by
      dsimp [s];have hlog2 : 0 < log 2:=lpos (by norm_num);have hlogz0 : log 2 ≤ log z0:=lll (by norm_num) hz0;have hlogy : log y ≤ log Y0:=lll (by linarith) hyY0
      calc
        log y / log z0 ≤ log Y0 / log z0:=dldr hlogy (lt_of_lt_of_le hlog2 hlogz0).le
        _ ≤ log Y0 / log 2:=div_le_div_of_nonneg_left (log_nonneg Y0_gt_one.le) hlog2 hlogz0
    have hexp_ge : exp (-(log Y0 / log 2)) ≤ exp (-s):=exp_le_exp.mpr (by linarith)
    have hV_le1 : V ≤ 1:=by
      have ha : ∀ T : Finset ℕ,(∀ l ∈ T,0 ≤ 1 - (ρ l:ℝ) / (l:ℝ))→(∀ l ∈ T,1 - (ρ l:ℝ) / (l:ℝ) ≤ 1)→∏ l ∈ T,(1 - (ρ l:ℝ) / (l:ℝ)) ≤ 1:=by
        intro T
        induction T using Finset.induction_on with
        | empty => intros;simp
        | insert a t ha ih =>
          intro h0 h1;rw [prod_insert ha];have ht0 : 0 ≤ ∏ l ∈ t,(1 - (ρ l:ℝ) / (l:ℝ)):=prod_nonneg fun l hl => h0 l (mem_insert_of_mem hl);have ht1:=ih (fun l hl => h0 l (mem_insert_of_mem hl))
            (fun l hl => h1 l (mem_insert_of_mem hl))
          have ha1:=h1 a (mem_insert_self a t)
          nlinarith
      exact ha P (fun l hl => by
        have hpr:=(mfmp hl).2;have h1 : ρ l ≤ l - 1:=le_trans (hCls l hpr (hp_le_z0 l hl)).2.1 (min_le_right _ _)
        have hcast : (ρ l:ℝ) ≤ (l:ℝ) - 1:=by
          have : (ρ l:ℝ) ≤ ((l - 1:ℕ):ℝ):=by exact_mod_cast h1
          rwa [Nat.cast_sub hpr.one_le,Nat.cast_one] at this
        have hlpos : (0:ℝ) < (l:ℝ):=by exact_mod_cast hpr.pos
        have : (ρ l:ℝ) / (l:ℝ) ≤ 1:=(div_le_one hlpos).mpr (by linarith);linarith)
        (fun l _ => by
          have : 0 ≤ (ρ l:ℝ) / (l:ℝ):=div_nonneg (ncn _) (ncn _);linarith)
    have habs : |Scount - X*V| ≤ X+1+X*V:=by
      have hXV : 0 ≤ X*V:=by positivity
      rw [abs_le]
      constructor <;> linarith
    have hX_le : X+X*V ≤ (2 / VminY0)*exp (log Y0 / log 2)*(X*V*exp (-s)):=by
      have h1 : X+X*V ≤ 2*X:=by nlinarith
      have h2 : 2*X=(2 / VminY0)*exp (log Y0 / log 2)*(X*VminY0*exp (-(log Y0 / log 2))):=by
        have hc : exp (log Y0 / log 2)*exp (-(log Y0 / log 2))=1:=by rw [← exp_add,add_neg_cancel,exp_zero]
        have hne : VminY0 ≠ 0:=hVmin_pos.ne'
        calc
          2*X=2*X*(VminY0 / VminY0)*(exp (log Y0 / log 2)*exp (-(log Y0 / log 2))):=by rw [div_self hne,hc,mul_one,mul_one]
          _=(2 / VminY0)*exp (log Y0 / log 2)*(X*VminY0*exp (-(log Y0 / log 2))):=by ring
      have h3 : X*VminY0*exp (-(log Y0 / log 2)) ≤ X*V*exp (-s):=by apply mul_le_mul (mlml hV_ge_min hX.le) hexp_ge (enn _) (by positivity)
      rw [h2] at h1;exact h1.trans (mlml h3 (by positivity))
    have h1_le : (1:ℝ) ≤ 4*(y*log y):=by
      have hlogy : (1 / 2:ℝ) < log y:=log_two_gt_half.trans (log_lt_log (by norm_num) hy2)
      nlinarith
    have hCsmall_bound : |Scount - X*V| ≤ Csmall*(X*V*exp (-s)+y*log y):=by
      dsimp [Csmall]
      have hpos1 : 0 ≤ X*V*exp (-s):=by positivity
      have hpos2 : 0 ≤ (2 / VminY0)*exp (log Y0 / log 2)*(y*log y):=by positivity
      nlinarith
    exact hCsmall_bound.trans (mlmr hC_ge_small (by positivity))
  · -- Main case: Y0 < y
    push Not at hyY0
    have hAD : ∀ A ∈ P.powerset,inD true y A ∨ inD false y A→∃ rA : ℝ,|rA| ≤ (∏ p ∈ A,(ρ p:ℝ))∧(((K.filter (fun m => ∀ p ∈ A,bad m p)).card:ℝ)=X*(∏ p ∈ A,g p)+rA):=by
      intro A hAP hD_or;have hApr : ∀ p ∈ A,p.Prime:=fun p hp => (mfmp (mem_powerset.mp hAP hp)).2;have hAge2 : ∀ p ∈ A,2 ≤ p:=fun p hp => (hApr p hp).two_le
      let d : ℕ:=∏ p ∈ A,p
      have hpf : d.primeFactors=A:=primeFactors_prod_primes A hApr
      have hsq : Squarefree d:=by
        have hne0 : d ≠ 0:=prod_ne_zero_iff.mpr fun p hp => (hApr p hp).ne_zero;rw [Nat.squarefree_iff_prime_squarefree]
        intro p hpp hp2d;have hpmem : p ∈ d.primeFactors:=Nat.mem_primeFactors.mpr ⟨hpp,dvd_trans (dvd_mul_left p p) hp2d,hne0⟩;rw [hpf] at hpmem;have hsplit : d=p*∏ q ∈ A.erase p,q:=(mul_prod_erase A id hpmem).symm;rw [hsplit] at hp2d;have hdvd_er : p ∣ ∏ q ∈ A.erase p,q:=(mul_dvd_mul_iff_left hpp.ne_zero).mp hp2d;have hmem_er : p ∈ (∏ q ∈ A.erase p,q).primeFactors:=Nat.mem_primeFactors.mpr ⟨hpp,hdvd_er,prod_ne_zero_iff.mpr fun q hq => (hApr q (mem_of_mem_erase hq)).ne_zero⟩
        rw [primeFactors_prod_primes (A.erase p) (fun q hq => hApr q (mem_of_mem_erase hq))] at hmem_er;exact (mem_erase.mp hmem_er).1 rfl
      have hdy : (d:ℝ) < y:=by
        have hd_cast : (d:ℝ)=∏ p ∈ A,(p:ℝ):=by dsimp [d];push_cast;rfl
        rw [hd_cast]
        rcases hD_or with hDt | hDf
        · exact idpl true y A hAge2 hDt
        · exact idpl false y A hAge2 hDf
      have hdp_le : ∀ p ∈ d.primeFactors,(p:ℝ) ≤ z0:=by rw [hpf];intro p hp;exact hp_le_z0 p (mem_powerset.mp hAP hp)
      rcases hA d hsq hdp_le hdy with ⟨rd,hrd,hcardd⟩
      refine ⟨rd,by rwa [hpf] at hrd,?_⟩
      change ((K.filter (fun m => ∀ p ∈ d.primeFactors,bad m p)).card:ℝ)=_ at hcardd
      rw [hpf] at hcardd;rw [hcardd];congr 1
      have hd_cast : (d:ℝ)=∏ p ∈ A,(p:ℝ):=by dsimp [d];push_cast;rfl
      rw [hd_cast,mul_div_assoc,← prod_div_distrib]
    have hrem_sum : ∀ (sign : Bool),∑ A ∈ P.powerset.filter (fun A => inD sign y A),(∏ p ∈ A,(ρ p:ℝ)) ≤ 3*y*log y:=by
      intro sign
      let F:=P.powerset.filter (fun A => inD sign y A)
      have hinj : Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A,p) (F : Set (Finset ℕ)):=by
        intro A₁ hA1 A₂ hA2 heq
        have hp1 : ∀ p ∈ A₁,p.Prime:=fun p hp =>
          (mfmp (mem_powerset.mp (mfmp hA1).1 hp)).2
        have hp2 : ∀ p ∈ A₂,p.Prime:=fun p hp =>
          (mfmp (mem_powerset.mp (mfmp hA2).1 hp)).2
        dsimp only at heq;rw [← primeFactors_prod_primes A₁ hp1,← primeFactors_prod_primes A₂ hp2,heq]
      have hmaps : F.image (fun A => ∏ p ∈ A,p) ⊆ (range (Nat.floor y+1)).filter (fun d : ℕ => Squarefree d∧(d:ℝ) < y):=by
        intro d hd;rcases mem_image.mp hd with ⟨A,hAF,rfl⟩;rcases mfmp hAF with ⟨hAP,hDin⟩;have hApr : ∀ p ∈ A,p.Prime:=fun p hp => (mfmp (mem_powerset.mp hAP hp)).2;have hAge2 : ∀ p ∈ A,2 ≤ p:=fun p hp => (hApr p hp).two_le
        have hdy : ((∏ p ∈ A,p:ℕ):ℝ) < y:=by simpa using idpl sign y A hAge2 hDin
        have hfl : (∏ p ∈ A,p) ≤ Nat.floor y:=Nat.le_floor hdy.le
        have hsq : Squarefree (∏ p ∈ A,p):=by
          have hne0 : (∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr fun p hp => (hApr p hp).ne_zero;rw [Nat.squarefree_iff_prime_squarefree]
          intro p hpp hp2d;have hpmem : p ∈ (∏ q ∈ A,q).primeFactors:=Nat.mem_primeFactors.mpr ⟨hpp,dvd_trans (dvd_mul_left p p) hp2d,hne0⟩;rw [primeFactors_prod_primes A hApr] at hpmem;have hsplit : (∏ q ∈ A,q)=p*∏ q ∈ A.erase p,q:=(mul_prod_erase A id hpmem).symm;rw [hsplit] at hp2d;have hdvd_er : p ∣ ∏ q ∈ A.erase p,q:=(mul_dvd_mul_iff_left hpp.ne_zero).mp hp2d;have hmem_er : p ∈ (∏ q ∈ A.erase p,q).primeFactors:=Nat.mem_primeFactors.mpr ⟨hpp,hdvd_er,prod_ne_zero_iff.mpr fun q hq => (hApr q (mem_of_mem_erase hq)).ne_zero⟩
          rw [primeFactors_prod_primes (A.erase p) (fun q hq => hApr q (mem_of_mem_erase hq))] at hmem_er;exact (mem_erase.mp hmem_er).1 rfl
        exact mfmpr ⟨mrmpr (by omega),hsq,hdy⟩
      have hcongr : ∑ A ∈ F,(∏ p ∈ A,(ρ p:ℝ))=∑ d ∈ F.image (fun A => ∏ p ∈ A,p),(∏ p ∈ d.primeFactors,(ρ p:ℝ)):=by
        rw [sum_image hinj]
        apply sum_congr rfl
        intro A hAF
        have hApr : ∀ p ∈ A,p.Prime:=fun p hp =>
          (mfmp (mem_powerset.mp (mfmp hAF).1 hp)).2
        rw [primeFactors_prod_primes A hApr]
      rw [hcongr];have h1:=slsn
        (f:=fun d : ℕ => ∏ p ∈ d.primeFactors,(ρ p:ℝ)) hmaps fun _ _ _ => by positivity
      let ρ' : ℕ→ℕ:=fun p => if (p:ℝ) ≤ z0 then ρ p else 0
      have hρ'2 : ∀ p : ℕ,p.Prime→(p:ℝ) < y→ρ' p ≤ 2:=by
        intro p hpr _;dsimp [ρ']
        split_ifs with hpz
        · exact le_trans (hCls p hpr hpz).2.1 (min_le_left _ _)
        · omega
      have hcongr' : ∑ d ∈ F.image (fun A => ∏ p ∈ A,p),(∏ p ∈ d.primeFactors,(ρ p:ℝ))=∑ d ∈ F.image (fun A => ∏ p ∈ A,p),(∏ p ∈ d.primeFactors,(ρ' p:ℝ)):=by
        apply sum_congr rfl
        intro d hd;rcases mem_image.mp hd with ⟨A,hAF,rfl⟩
        have hApr : ∀ p ∈ A,p.Prime:=fun p hp =>
          (mfmp (mem_powerset.mp (mfmp hAF).1 hp)).2
        rw [primeFactors_prod_primes A hApr]
        apply prod_congr rfl
        intro p hpA;have hpz : (p:ℝ) ≤ z0:=hp_le_z0 p (mem_powerset.mp (mfmp hAF).1 hpA);simp [ρ',hpz]
      rw [hcongr'];have h1':=slsn
        (f:=fun d : ℕ => ∏ p ∈ d.primeFactors,(ρ' p:ℝ)) hmaps fun _ _ _ => by positivity
      exact h1'.trans (srl y hy2 ρ' hρ'2)
    have hdouble : ∀ (sign : Bool),∑ m ∈ K,∑ A ∈ (P.filter (fun l => bad m l)).powerset.filter (fun A => inD sign y A),(-1:ℝ) ^ A.card=∑ A ∈ P.powerset.filter (fun A => inD sign y A),(-1:ℝ) ^ A.card*((K.filter (fun m => ∀ p ∈ A,bad m p)).card:ℝ):=by
      intro sign
      have hL : ∀ m ∈ K,∑ A ∈ (P.filter (fun l => bad m l)).powerset.filter (fun A => inD sign y A),(-1:ℝ) ^ A.card=∑ A ∈ P.powerset.filter (fun A => inD sign y A),if ∀ p ∈ A,bad m p then (-1:ℝ) ^ A.card else 0:=by
        intro m _;rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext A
        simp only [mem_filter,mem_powerset]
        constructor
        · rintro ⟨hAsub,hDin⟩
          refine ⟨⟨fun p hp => (mfmp (hAsub hp)).1,hDin⟩,fun p hp => (mfmp (hAsub hp)).2⟩
        · rintro ⟨⟨hAP,hDin⟩,hbad⟩
          exact ⟨fun p hp => mfmpr ⟨hAP hp,hbad p hp⟩,hDin⟩
      rw [sum_congr rfl hL,sum_comm]
      apply sum_congr rfl
      intro A _;rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    let ρ' : ℕ→ℕ:=fun l => if (l:ℝ) ≤ z0 then ρ l else 0
    have hρ' : ∀ l : ℕ,l.Prime→(l:ℝ) < y+1→ρ' l ≤ min 2 (l - 1):=by
      intro l hpr _;dsimp [ρ']
      split_ifs with hlz
      · exact (hCls l hpr hlz).2.1
      · exact Nat.zero_le _
    have hV_eq' : Vl (fun l => (ρ' l:ℝ) / (l:ℝ)) N=V:=by
      unfold Vl;dsimp [V]
      apply prod_congr rfl
      intro l hl;have hlz : (l:ℝ) ≤ z0:=hp_le_z0 l hl;simp [ρ',hlz]
    have hM_eq' : ∀ sign : Bool,Mv (fun l => (ρ' l:ℝ) / (l:ℝ)) sign y N=Mv g sign y N:=by
      intro sign;unfold Mv
      apply sum_congr rfl
      intro A hA;congr 1
      apply prod_congr rfl
      intro l hlA;have hlz : (l:ℝ) ≤ z0:=hp_le_z0 l (mem_powerset.mp (mfmp hA).1 hlA);simp [ρ',g,hlz]
    have hN_lt_y1 : ∀ p ∈ Pl N,(p:ℝ) < y+1:=fun p hp => by linarith [hp_le_z0 p hp]
    have hdecay:=Edb ρ' (y+1) hρ' N hN_lt_y1
    have hUpper_E : Scount - X*V ≤ X*Ep g y N+3*y*log y:=by
      have hS_le : Scount ≤ ∑ m ∈ K,∑ A ∈ (P.filter (fun l => bad m l)).powerset.filter (fun A => inD true y A),(-1:ℝ) ^ A.card:=by
        have hScard : Scount=∑ m ∈ K,if P.filter (fun l => bad m l)=∅ then (1:ℝ) else 0:=by
          dsimp [Scount];rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];congr 2
          ext m
          simp only [mem_filter,filter_eq_empty_iff]
        rw [hScard]
        apply sum_le_sum
        intro m _;exact (sib (P.filter (fun l => bad m l)).card (P.filter (fun l => bad m l)) rfl
          (fun p hp => (mfmp (mfmp hp).1).2.two_le)).1 y hyY0
      rw [hdouble true] at hS_le
      have hsum_A : ∑ A ∈ P.powerset.filter (fun A => inD true y A),(-1:ℝ) ^ A.card*((K.filter (fun m => ∀ p ∈ A,bad m p)).card:ℝ) ≤ X*Mv g true y N+3*y*log y:=by
        have hterm_A : ∀ A ∈ P.powerset.filter (fun A => inD true y A),(-1:ℝ) ^ A.card*((K.filter (fun m => ∀ p ∈ A,bad m p)).card:ℝ) ≤ X*((-1:ℝ) ^ A.card*∏ p ∈ A,g p)+∏ p ∈ A,(ρ p:ℝ):=by
          intro A hAF;rcases mfmp hAF with ⟨hAP,hDt⟩;rcases hAD A hAP (Or.inl hDt) with ⟨rA,hrA,hcardA⟩;rw [hcardA]
          have hsign : |(-1:ℝ) ^ A.card*rA| ≤ ∏ p ∈ A,(ρ p:ℝ):=by rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact hrA
          have h1 : (-1:ℝ) ^ A.card*rA ≤ ∏ p ∈ A,(ρ p:ℝ):=(abs_le.mp hsign).2
          linarith [show (-1:ℝ) ^ A.card*(X*∏ p ∈ A,g p+rA)=X*((-1:ℝ) ^ A.card*∏ p ∈ A,g p)+(-1:ℝ) ^ A.card*rA by ring]
        calc
          ∑ A ∈ P.powerset.filter (fun A => inD true y A),(-1:ℝ) ^ A.card*((K.filter (fun m => ∀ p ∈ A,bad m p)).card:ℝ)
              ≤ ∑ A ∈ P.powerset.filter (fun A => inD true y A),(X*((-1:ℝ) ^ A.card*∏ p ∈ A,g p)+∏ p ∈ A,(ρ p:ℝ)) :=
            sum_le_sum hterm_A
          _=X*Mv g true y N+∑ A ∈ P.powerset.filter (fun A => inD true y A),∏ p ∈ A,(ρ p:ℝ):=by
            rw [sum_add_distrib,← mul_sum];unfold Mv
            rfl
          _ ≤ X*Mv g true y N+3*y*log y:=by linarith [hrem_sum true]
      have hE_def : X*Mv g true y N - X*V=X*Ep g y N:=by unfold Ep;rw [hV_eq];ring
      linarith [hS_le,hsum_A,hE_def]
    have hEplus_bound : Ep g y N ≤ Ac*V*exp (-s):=by
      have hfor : ∀ z' : ℝ,z0 < z'→z' ≤ y→Ep g y N ≤ Ac*V*exp (-log y / log z'):=by
        intro z' hz'1 hz'2;have hEp:=(hdecay.1 y z' hyY0 (by linarith) (by linarith) hz'2
          (fun p hp => lt_of_le_of_lt (hp_le_z0 p hp) hz'1)).2
        unfold Ep at hEp ⊢;rw [hM_eq' true,hV_eq'] at hEp;simpa [hV_eq] using hEp
      have htend : Filter.Tendsto (fun k : ℕ => Ac*V*exp (-log y / log (z0+(y - z0) / ((k:ℝ)+1))))
          Filter.atTop (nhds (Ac*V*exp (-s))):=by
        have hseq : Filter.Tendsto (fun k : ℕ => z0+(y - z0) / ((k:ℝ)+1)) Filter.atTop (nhds z0):=by have h0 : Filter.Tendsto (fun k : ℕ => (y - z0) / ((k:ℝ)+1)) Filter.atTop (nhds 0):=tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop);simpa using tendsto_const_nhds.add h0
        have hlog : Filter.Tendsto (fun k : ℕ => log (z0+(y - z0) / ((k:ℝ)+1))) Filter.atTop (nhds (log z0)):=(Real.continuousAt_log (by linarith)).tendsto.comp hseq;have hdiv : Filter.Tendsto (fun k : ℕ => -log y / log (z0+(y - z0) / ((k:ℝ)+1)))
            Filter.atTop (nhds (-s)):=by
          have h1:=(tendsto_const_nhds (x:=-log y)).div hlog (lpos (by linarith)).ne'
          have hlim : -log y / log z0=-s:=by dsimp [s];rw [neg_div]
          rw [← hlim];exact h1
        exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hdiv)
      apply ge_of_tendsto htend
      filter_upwards with k
      have hk1 : (1:ℝ) ≤ (k:ℝ)+1:=by linarith [show (0:ℝ) ≤ (k:ℝ) by exact ncn k]
      have hpos : 0 < (y - z0) / ((k:ℝ)+1):=div_pos (by linarith) (by positivity);have hle : (y - z0) / ((k:ℝ)+1) ≤ y - z0:=div_le_self (by linarith) hk1;exact hfor (z0+(y - z0) / ((k:ℝ)+1)) (by linarith) (by linarith)
    have hUpper : Scount - X*V ≤ Cbig*(X*V*exp (-s)+y*log y):=by
      have h1 : Scount - X*V ≤ Ac*(X*V*exp (-s))+3*(y*log y):=by have:=mlml hEplus_bound hX.le;linarith [hUpper_E]
      have hA_le : Ac ≤ Cbig:=le_trans (by linarith) (le_max_left _ _);have h3_le : (3:ℝ) ≤ Cbig:=le_trans (by have:=Aconst_pos;linarith) (le_max_left _ _)
      nlinarith [show 0 ≤ X*V*exp (-s) by positivity,hylog_pos]
    have hLower : X*V - Scount ≤ Cbig*(X*V*exp (-s)+y*log y):=by
      by_cases hsbeta : s ≤ (bN:ℝ)
      · have hS0 : 0 ≤ Scount:=by dsimp [Scount];positivity
        have hexp_ge : exp (-(bN:ℝ)) ≤ exp (-s):=exp_le_exp.mpr (by linarith)
        have h1 : X*V ≤ exp (bN:ℝ)*(X*V*exp (-s)):=by
          have hc : exp (bN:ℝ)*exp (-(bN:ℝ))=1:=by rw [← exp_add,add_neg_cancel,exp_zero]
          have hmul:=mlml hexp_ge (by positivity : 0 ≤ exp (bN:ℝ)*(X*V))
          calc
            X*V=exp (bN:ℝ)*(X*V)*exp (-(bN:ℝ)):=by
              calc
                X*V=(exp (bN:ℝ)*exp (-(bN:ℝ)))*(X*V):=by rw [hc,one_mul]
                _=_:=by ring
            _ ≤ exp (bN:ℝ)*(X*V)*exp (-s):=hmul
            _=exp (bN:ℝ)*(X*V*exp (-s)):=by ring
        have hC_ge : exp (bN:ℝ) ≤ Cbig:=le_trans (by linarith) (le_max_right _ _)
        have hpos_t : 0 ≤ X*V*exp (-s):=by positivity
        have h2 : exp (bN:ℝ)*(X*V*exp (-s)) ≤ Cbig*(X*V*exp (-s)):=mlmr hC_ge hpos_t;have hCpos : 0 ≤ Cbig:=le_trans (enn _) hC_ge;have h3 : 0 ≤ Cbig*(y*log y):=mnn hCpos hylog_pos.le;linarith
      · push Not at hsbeta
        have hz0_beta : z0 ^ bN < y:=by
          have h1 : (bN:ℝ)*log z0 < log y:=(lt_div_iff₀ (lpos (by linarith))).mp hsbeta
          have h2 : log (z0 ^ bN) < log y:=by simpa [log_pow] using h1
          exact (log_lt_log_iff (by positivity) (by linarith)).mp h2
        have hS_ge : ∑ m ∈ K,∑ A ∈ (P.filter (fun l => bad m l)).powerset.filter (fun A => inD false y A),(-1:ℝ) ^ A.card ≤ Scount:=by
          have hScard : Scount=∑ m ∈ K,if P.filter (fun l => bad m l)=∅ then (1:ℝ) else 0:=by dsimp [Scount];rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];congr 2;ext m;simp only [mem_filter,filter_eq_empty_iff]
          rw [hScard]
          apply sum_le_sum
          intro m _
          refine (sib (P.filter (fun l => bad m l)).card (P.filter (fun l => bad m l)) rfl
            (fun p hp => (mfmp (mfmp hp).1).2.two_le)).2 y hyY0 ?_
          intro p hp hpZ;have hpP:=(mfmp hp).1;have hpz0 : (p:ℝ) ≤ z0:=hp_le_z0 p hpP
          have hY0_z0 : Y0 ≤ z0 ^ Zc:=by
            unfold Y0
            have : (Zc:ℝ) ≤ z0:=by linarith [show (Zc:ℝ) < (p:ℝ) by exact_mod_cast hpZ]
            exact pow_le_pow_left₀ (by positivity) this Zc
          have h1 : (p:ℝ)*Y0 ≤ z0*z0 ^ Zc:=mul_le_mul hpz0 hY0_z0 (by linarith [Y0_gt_one]) (by linarith)
          have h2 : z0*z0 ^ Zc ≤ z0 ^ bN:=by
            rw [← pow_succ']
            apply pow_le_pow_right₀ (by linarith)
            unfold bN
            have h250 : 250 ≤ Nat.ceil (max 250 (16*exp 2*Lc+18)):=by have : (250:ℝ) ≤ (Nat.ceil (max 250 (16*exp 2*Lc+18)):ℝ):=(le_max_left _ _).trans (Nat.le_ceil _);exact_mod_cast this
            omega
          linarith
        rw [hdouble false] at hS_ge
        have hsum_A : X*Mv g false y N - 3*y*log y ≤ ∑ A ∈ P.powerset.filter (fun A => inD false y A),(-1:ℝ) ^ A.card*((K.filter (fun m => ∀ p ∈ A,bad m p)).card:ℝ):=by
          have hterm_A : ∀ A ∈ P.powerset.filter (fun A => inD false y A),X*((-1:ℝ) ^ A.card*∏ p ∈ A,g p) - ∏ p ∈ A,(ρ p:ℝ) ≤ (-1:ℝ) ^ A.card*((K.filter (fun m => ∀ p ∈ A,bad m p)).card:ℝ):=by
            intro A hAF;rcases mfmp hAF with ⟨hAP,hDf⟩;rcases hAD A hAP (Or.inr hDf) with ⟨rA,hrA,hcardA⟩;rw [hcardA]
            have hsign : |(-1:ℝ) ^ A.card*rA| ≤ ∏ p ∈ A,(ρ p:ℝ):=by rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact hrA
            have h1 : -(∏ p ∈ A,(ρ p:ℝ)) ≤ (-1:ℝ) ^ A.card*rA:=(abs_le.mp hsign).1
            linarith [show (-1:ℝ) ^ A.card*(X*∏ p ∈ A,g p+rA)=X*((-1:ℝ) ^ A.card*∏ p ∈ A,g p)+(-1:ℝ) ^ A.card*rA by ring]
          calc
            X*Mv g false y N - 3*y*log y
                ≤ X*Mv g false y N - ∑ A ∈ P.powerset.filter (fun A => inD false y A),∏ p ∈ A,(ρ p:ℝ):=by
              linarith [hrem_sum false]
            _=∑ A ∈ P.powerset.filter (fun A => inD false y A),(X*((-1:ℝ) ^ A.card*∏ p ∈ A,g p) - ∏ p ∈ A,(ρ p:ℝ)):=by
              rw [sum_sub_distrib,← mul_sum];unfold Mv
              rfl
            _ ≤ _:=sum_le_sum hterm_A
        have hLower_E : X*V - Scount ≤ X*Em g y N+3*y*log y:=by
          have hE_def : X*V - X*Mv g false y N=X*Em g y N:=by unfold Em;rw [hV_eq];ring
          linarith [hS_ge,hsum_A,hE_def]
        have hEminus_bound : Em g y N ≤ Ac*V*exp (-s):=by
          let y1 : ℝ:=exp (log y / (bN:ℝ))
          have hbeta_pos : (0:ℝ) < (bN:ℝ):=by exact_mod_cast (by have:=betaNat_ge_250;omega : 0 < bN)
          have hz0_y1 : z0 < y1:=by
            dsimp [y1]
            have h1 : log z0 < log y / (bN:ℝ):=by rw [lt_div_iff₀ hbeta_pos];have h:=log_lt_log (by positivity) hz0_beta;rwa [log_pow,mul_comm] at h
            exact (log_lt_iff_lt_exp (by linarith)).mp h1
          have hy1_le_y : y1 ≤ y:=by dsimp [y1];have h1 : log y / (bN:ℝ) ≤ log y:=div_le_self (log_nonneg (by linarith)) (by exact_mod_cast (by have:=betaNat_ge_250;omega : 1 ≤ bN));exact (Real.le_log_iff_exp_le (by linarith)).mp h1
          have hfor : ∀ z' : ℝ,z0 < z'→z' ≤ y1→Em g y N ≤ Ac*V*exp (-log y / log z'):=by
            intro z' hz'1 hz'2
            have hz'beta : z' ^ bN ≤ y:=by
              have h1 : z' ^ bN ≤ y1 ^ bN:=pow_le_pow_left₀ (by linarith) hz'2 bN;dsimp [y1] at h1;rw [← exp_nat_mul] at h1
              have hmul : (bN:ℝ)*(log y / (bN:ℝ))=log y:=by field_simp [hbeta_pos.ne']
              rw [hmul,exp_log (by linarith)] at h1;exact h1
            have hEm:=(hdecay.2 y z' hyY0 (by linarith) (by linarith) hz'beta
              (fun p hp => lt_of_le_of_lt (hp_le_z0 p hp) hz'1)).2
            unfold Em at hEm ⊢;rw [hM_eq' false,hV_eq'] at hEm;simpa [hV_eq] using hEm
          have htend : Filter.Tendsto (fun k : ℕ => Ac*V*exp (-log y / log (z0+(y1 - z0) / ((k:ℝ)+1))))
              Filter.atTop (nhds (Ac*V*exp (-s))):=by
            have hseq : Filter.Tendsto (fun k : ℕ => z0+(y1 - z0) / ((k:ℝ)+1)) Filter.atTop (nhds z0):=by have h0 : Filter.Tendsto (fun k : ℕ => (y1 - z0) / ((k:ℝ)+1)) Filter.atTop (nhds 0):=tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop);simpa using tendsto_const_nhds.add h0
            have hlog : Filter.Tendsto (fun k : ℕ => log (z0+(y1 - z0) / ((k:ℝ)+1))) Filter.atTop (nhds (log z0)):=(Real.continuousAt_log (by linarith)).tendsto.comp hseq;have hdiv : Filter.Tendsto (fun k : ℕ => -log y / log (z0+(y1 - z0) / ((k:ℝ)+1)))
                Filter.atTop (nhds (-s)):=by
              have h1:=(tendsto_const_nhds (x:=-log y)).div hlog (lpos (by linarith)).ne'
              have hlim : -log y / log z0=-s:=by dsimp [s];rw [neg_div]
              rw [← hlim];exact h1
            exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hdiv)
          apply ge_of_tendsto htend
          filter_upwards with k
          have hk1 : (1:ℝ) ≤ (k:ℝ)+1:=by linarith [show (0:ℝ) ≤ (k:ℝ) by exact ncn k]
          have hpos : 0 < (y1 - z0) / ((k:ℝ)+1):=div_pos (by linarith) (by positivity);have hle : (y1 - z0) / ((k:ℝ)+1) ≤ y1 - z0:=div_le_self (by linarith) hk1;exact hfor (z0+(y1 - z0) / ((k:ℝ)+1)) (by linarith) (by linarith)
        have h1 : X*V - Scount ≤ Ac*(X*V*exp (-s))+3*(y*log y):=by have:=mlml hEminus_bound hX.le;linarith [hLower_E]
        have hA_le : Ac ≤ Cbig:=le_trans (by linarith) (le_max_left _ _);have h3_le : (3:ℝ) ≤ Cbig:=le_trans (by have:=Aconst_pos;linarith) (le_max_left _ _)
        nlinarith [show 0 ≤ X*V*exp (-s) by positivity,hylog_pos]
    have hboth : |Scount - X*V| ≤ Cbig*(X*V*exp (-s)+y*log y):=abs_le.mpr ⟨by linarith [hLower],hUpper⟩;exact hboth.trans (mlmr hC_ge_big (by positivity))
