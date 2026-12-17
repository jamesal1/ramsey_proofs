module

public import Discard.FiveLinks

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Five
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

variable {L e : ℝ} {t : ℕ}

lemma parameters (he : 0 < e) (hs : e ≤ 1/10000)
    (ht : exp L = (t:ℝ)) (hl : 0 < L) (hx : 200 ≤ e^5 * L) (h1 : 1 ≤ e*L) :
    ∃ r : ℕ, Params L e (ceiling t L e) (exp (-(e^2*(3*L)))) r := by
  have hu : e ≤ 1 := by linarith
  have hh : 200 ≤ e*L := hx.trans (mul_le_mul_of_nonneg_right
    (by simpa using (pow_le_pow_of_le_one he.le hu (show 1 ≤ (5:ℕ) by decide))) hl.le)
  have hm := exponential_margin he hl hx
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hm
  have heL : 100*L ≤ e*exp (e*L) := hm.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by nlinarith) hl.le)) he.le)
  let r := ⌈60/e⌉₊
  have hr : 60 ≤ e*r := by
    rw [mul_comm]; exact (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hr' : (r:ℝ) ≤ L := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 60/e by positivity)).le.trans
    rw [← le_sub_iff_add_le,div_le_iff₀ he]
    linarith
  refine ⟨r,⟨he,by linarith,by linarith,rfl,exponential_margin he (by positivity)
    (by linarith),?_⟩,hs,h1,hx,hr,by linarith⟩
  have hg : gain e ≤ 1 := (mul_le_of_le_one_right (by linarith : 0 ≤ 1-e)
    (by linarith : 1-40*e ≤ 1)).trans (by linarith)
  have gp := gain_pos (show e ≤ 1/100 by linarith)
  have hL : 2*(gain e*L) ≤ exp (e*L) := by
    linarith [mul_le_of_le_one_left hl.le hg,mul_le_of_le_one_left (exp_pos (e*L)).le hu]
  have hd : 2*gain e^2*L^2 ≤ exp (e*(3*L)) := by
    apply le_trans _ (exp_le_exp.mpr (show e*L+e*L ≤ e*(3*L) by linarith))
    rw [exp_add]
    linarith only [mul_self_le_mul_self (show 0 ≤ 2*(gain e*L) by positivity) hL,
      show 0 ≤ gain e^2*L^2 by positivity]
  unfold ceiling
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
  rw [← ht,← exp_nat_mul,← exp_add]
  exact le_of_eq (by congr 1; push_cast; ring)

lemma rough_order (ht : exp L = (t:ℝ)) (hL : 6 ≤ L) (hg : 1 ≤ gain e * L)
    (hi : G.IndepSetFree t) (hd : M G s ≤ N s * ceiling t L e) :
    N s ≤ exp (5*L) := by
  have h6 : 6 ≤ (t:ℝ) := by linarith [add_one_le_exp L]
  have tp : 0 < (t:ℝ) := by linarith
  have hu : ceiling t L e ≤ (t:ℝ)^3 := div_le_self (by positivity)
    (by nlinarith [sq_nonneg (gain e * L-1)])
  have hn : 0 ≤ N s := by unfold N; positivity
  have hm := hd.trans (mul_le_mul_of_nonneg_left hu hn)
  have a := greedy G s (show 0 < 2*(t:ℝ)^3 by positivity)
  have b : 1/(2*(t:ℝ)^3)*M G s ≤ N s/2 := by
    apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
    exact le_of_eq (by field_simp)
  have c := mul_le_mul_of_nonneg_left (alpha_lt (s:=s) hi).le
    (show 0 ≤ 1+2*(t:ℝ)^3 by positivity)
  have d : 1 ≤ (t:ℝ)^3 := one_le_pow₀ (by linarith)
  rw [show (5:ℝ)*L = (↑(5:ℕ):ℝ)*L by norm_num,exp_nat_mul,ht]
  linarith only [a,b,c,mul_le_mul_of_nonneg_right h6 (show 0 ≤ (t:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_right d tp.le]

lemma five_constant (he : 0 < e) (hs : e ≤ 1/10000) :
    1 ≤ (1/6+1000*e)*(6*gain e^2*(1-2000*e)) := by
  have h : 1-82*e ≤ gain e^2 := by linarith [gain_lower (c:=e),sq_nonneg (gain e-1)]
  have h' : 1-2082*e ≤ gain e^2*(1-2000*e) := by
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 1-2000*e by linarith),sq_nonneg e]
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ 1+6000*e by positivity),
      mul_le_mul_of_nonneg_left hs he.le,he]

/-- Order bound for every induced subset of a graph avoiding both targets. -/
theorem avoiding_five (he : 0 < e) (hs : e ≤ 1/10000)
    (ht : exp L = (t:ℝ)) (hl : 0 < L) (hx : 200 ≤ e^5 * L) (h1 : 1 ≤ e*L)
    (h : G.CliqueFree 5) (hi : G.IndepSetFree t) :
    N s < (1/6+1000*e)*(t:ℝ)^4/L^3 := by
  have tp : 0 < (t:ℝ) := ht ▸ exp_pos _
  by_cases ns : 1 ≤ N s
  case neg =>
    have hz : s.card = 0 := by
      unfold N at ns
      exact Nat.eq_zero_of_not_pos (fun h => ns (by exact_mod_cast h))
    rw [N,hz,Nat.cast_zero]; positivity
  obtain ⟨s1,s2⟩ := initial_scales he (by linarith) hl ht hx h1
  have hL : 6 ≤ L := by nlinarith
  have hg : 1 ≤ gain e * L := by nlinarith [gain_lower (c:=e)]
  obtain ⟨hm,hc⟩ := five_bounds (s:=s) h hi ht s1 s2 hg
  have hn := rough_order ht hL hg hi hm
  have hf : ((sets G s).card:ℝ) ≤ exp (10*L) := by
    apply sets_card.trans
    rw [show 10*L = 5*L+5*L by ring,exp_add,← sq]
    exact pow_le_pow_left₀ (by linarith) hn _
  obtain ⟨r,A⟩ := parameters he hs ht hl hx h1
  have H := (thinning (G:=G) (s:=s) (F:=sets G s) (r:=r)
    ⟨A,family_five h hi ht hl,ns,hn,hf,hc,hm⟩).trans_lt (alpha_lt hi)
  have gp := gain_pos s1.small
  have h2 : 0 < 1-2000*e := by linarith
  unfold ceiling at H
  field_simp at H
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 6*gain e^2*(1-2000*e) by positivity)
  linarith only [H,mul_le_mul_of_nonneg_right (five_constant he hs)
    (show 0 ≤ (t:ℝ)^4 by positivity)]

end Discard.Five
