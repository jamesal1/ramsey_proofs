module

public import Discard.HitWindow

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

lemma bend_step {a d : ℝ} (hd : 0 < d) :
    min (exp a) 1*d ≤ bend (a+d)-bend a := by
  unfold bend
  rcases le_total 0 a with h|h
  · rw [min_eq_right h, min_eq_right (by linarith : 0 ≤ a+d),max_eq_left h,
        max_eq_left (by linarith : 0 ≤ a+d),min_eq_right (one_le_exp_iff.mpr h)]
    linarith
  rw [min_eq_left h,max_eq_right h,min_eq_left (exp_le_one_iff.mpr h)]
  rcases le_total (a+d) 0 with g|g
  · rw [min_eq_left g,max_eq_right g]; linarith [exp_inc (a:=a) (b:=a+d)]
  rw [min_eq_right g,max_eq_left g]
  linarith only [exp_inc (a:=a) (b:=0),mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr h) g]

def burn (P : Plan) (x : ℝ) :=
  3-2*slopeT P x-min (exp (x-stage P)) 1

namespace Plan
variable (P : Plan) {x d q : ℝ}
lemma cost_pos (x : ℝ) : 0 < tolerance P x := by
  unfold tolerance slopeT; split <;> positivity
lemma kpos (x : ℝ) : 0 < price P x := one_div_pos.mpr (P.cost_pos _)
lemma kh (x : ℝ) : price P x ≤ P.H := by
  by_cases u : x ≤ stage P
  · rw [price,tolerance,ite_eq_left u,div_one]; linarith [P.span,P.big]
  have h := one_div_le_one_div_of_le (exp_pos (-P.h)) (show exp (-P.h) ≤ slopeT P x by
    unfold slopeT; exact le_add_of_nonneg_right (exp_pos _).le)
  simpa [exp_neg,P.scale,price,tolerance,u] using h
lemma kx {x : ℝ} (hx : x ≤ finish P) : price P x ≤ exp ((finish P-x)/2+2) := by
  by_cases u : x ≤ stage P
  · rw [price,tolerance,ite_eq_left u,div_one,one_le_exp_iff]; linarith
  have h := one_div_le_one_div_of_le (exp_pos ((x-finish P)/2-2))
    (show exp ((x-finish P)/2-2) ≤ slopeT P x from le_add_of_nonneg_left (exp_pos _).le)
  rw [one_div,one_div,← exp_neg,show -((x-finish P)/2-2) = (finish P-x)/2+2 by ring] at h
  simpa [price,one_div,tolerance,u] using h
lemma burn_le (x : ℝ) : burn P x ≤ 3 := by
  unfold burn
  linarith [show 0 < slopeT P x by unfold slopeT; positivity,show 0 ≤ min (exp (x-stage P)) 1 from le_min (exp_pos _).le zero_le_one]
lemma burn_spec (h0 : 0 ≤ x) (hx : x ≤ finish P) (hq : exp (P.H-x-W P.h) ≤ q) :
    burn P x*q ≤ max (3*q-3*barrier P x) ((2-2*tolerance P x)*q) := by
  have hp := (exp_pos _).trans_le hq
  unfold burn
  rcases le_or_gt x (stage P) with u|u
  · have h := exp_le_one_iff.mpr (sub_nonpos.mpr u)
    rw [min_eq_left h]; apply le_trans _ (le_max_left _ _)
    unfold slopeT
    linarith only [P.cap h0 hx hq,mul_pos (exp_pos (-P.h)) hp,
      mul_pos (exp_pos ((x-finish P)/2-2)) hp]
  · have h := one_le_exp_iff.mpr (sub_nonneg.mpr u.le)
    rw [min_eq_right h,tolerance,ite_eq_right (not_le.mpr u)]; apply le_trans _ (le_max_right _ _); linarith

lemma env_step (hd : 0 < d) :
    (2*exp (-P.h)-burn P x)*d ≤ envelope P (x+d)-envelope P x := by
  have h := bend_step (a:=x-stage P) hd
  rw [show x-stage P+d=x+d-stage P by ring] at h
  have h' := exp_inc (a:=(x-finish P)/2) (b:=(x+d-finish P)/2)
  have h'' : 2*exp ((x-finish P)/2-2) ≤ exp ((x-finish P)/2)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_right_comm]
    apply mulExp
    rw [show (x-finish P)/2-((x-finish P)/2-2)=2 by ring,show (2:ℝ)=1+1 by norm_num,
      exp_add]
    nlinarith [add_one_le_exp 1]
  unfold burn slopeT envelope
  linarith only [h,h',mul_le_mul_of_nonneg_right h'' hd.le]

lemma env_floor (hx : x ≤ finish P) (h0 : 0 ≤ x) :
    -5*P.H ≤ envelope P x := by
  have u := hx.trans P.fh
  unfold envelope bend
  linarith [P.high,P.lo,P.span,P.big,exp_pos (min (x-stage P) 0),le_max_right (x-stage P) 0,
    exp_pos ((x-finish P)/2),mul_nonneg h0 (exp_pos (-P.h)).le]

lemma env_upper (hx : x ≤ finish P) :
    envelope P x ≤ P.h-P.L-3*x+6+max (x-stage P) 0 := by
  have u := (mul_le_mul_of_nonneg_right (hx.trans P.fh) (exp_pos (-P.h)).le).trans P.Hinv.le
  unfold envelope bend
  linarith [exp_le_one_iff.mpr (min_le_right (x-stage P) 0),
    exp_le_one_iff.mpr (by linarith : (x-finish P)/2 ≤ 0)]

lemma triangle_bill (hx : x ≤ finish P) :
    (1+3*price P x)*exp (envelope P x)*exp (3*x+W P.g) ≤ charge P x / 4 := by
  have ku := P.kx hx
  have e := P.env_upper hx
  have small := P.small
  have big := P.big
  have gh := P.gh
  have g : (1:ℝ)+3*price P x ≤ exp ((finish P-x)/2+6) := by
    rw [show (finish P-x)/2+6=((finish P-x)/2+2)+4 by ring,exp_add]
    nlinarith [numExp (show (5:ℝ) ≤ 4+1 by norm_num),
      one_le_exp_iff.mpr (by linarith : 0 ≤ (finish P-x)/2+2)]
  unfold charge
  rw [add_div]
  rcases le_total x (stage P) with t|t
  · have h : (1:ℝ)+3*price P x ≤ exp 4 := by
      rw [price,tolerance,ite_eq_left t,div_one]; apply numExp; norm_num
    rw [max_eq_right (by linarith : x-stage P ≤ 0)] at e
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (exp_pos _).le)
      (exp_pos _).le)
    rw [← exp_add,← exp_add,le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
    apply mulExp; apply numExp; unfold W; linarith
  · rw [max_eq_left (by linarith : 0 ≤ x-stage P)] at e
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g (exp_pos _).le)
      (exp_pos _).le)
    rw [← exp_add,← exp_add,le_div_iff₀ (by norm_num : (0:ℝ)<4),
      le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_assoc,mul_comm]
    apply mulExp; apply numExp
    unfold stage W at e
    unfold finish W at *
    linarith

end Plan
end Discard.Hit
