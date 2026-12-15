module

public import Discard.HitTriangle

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

def reserve (P : Plan) (x : ℝ) := exp (-2*x)*cushion P x

namespace Plan
variable (P : Plan) {x d : ℝ}

lemma cpos (x : ℝ) : 0 < charge P x := by unfold charge; positivity
lemma cu (hx : 0 ≤ x) : cushion P x ≤ exp (-P.g-2) := by
  unfold cushion
  exact (sub_le_self _ (exp_pos _).le).trans (sub_le_self _ (mul_nonneg hx (exp_pos _).le))
lemma cl (hx : x ≤ finish P) : exp (-2*W P.g) ≤ cushion P x := by
  have l : x*exp (-2*P.h-6) ≤ exp (-P.h-6) := by
    apply mulExp; rw [show -P.h-6-(-2*P.h-6)=P.h by ring,P.scale]; exact hx.trans P.fh
  have t : exp (-P.h-6+(x-finish P)/4) ≤ exp (-P.h-6) := exp_le_exp.mpr (by linarith)
  have a : exp (-2*W P.g) ≤ exp (-P.g-6) := exp_le_exp.mpr (by unfold W; linarith)
  have c : exp (-P.h-6) ≤ exp (-P.g-6) := exp_le_exp.mpr (by linarith [P.gh])
  have b : 3*exp (-P.g-6) ≤ exp (-P.g-2) := by apply mulExp; apply numExp; linarith
  unfold cushion; linarith

lemma first (H0 : 0 ≤ x) : cushion P x ≤ 1 := by
  apply (P.cu H0).trans; rw [exp_le_one_iff]; linarith [P.gp]

lemma tiny (hd : d ≤ exp (-2*P.h-12)) : d ≤ 1/8 := by
  apply hd.trans
  rw [show -2*P.h-12= -(2*P.h+12) by ring,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (numExp (by linarith [P.big]))

lemma reserve_step (h0 : 0 ≤ x) (hx : x+d ≤ finish P) (hd : 0 < d)
    (hs : d ≤ exp (-2*P.h-12)) :
    reserve P (x+d) ≤ (1-2*d)*reserve P x - d*exp (-2*x)*(charge P x/2) := by
  have a : cushion P (x+d) ≤ cushion P x - d*charge P x := by
    have h := exp_inc (a:=-P.h-6+(x-finish P)/4) (b:=-P.h-6+(x+d-finish P)/4)
    unfold cushion charge; linarith only [h]
  have h8 := P.tiny hs
  have l : 1-2*d ≤ exp (-2*d) := by linarith [add_one_le_exp (-2*d)]
  have u : exp (-2*d) ≤ 1-2*d+4*d^2 := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*d)) (exp_pos (-(2*d))).le
    rw [← exp_add,add_neg_cancel,exp_zero,← neg_mul] at h
    apply le_of_mul_le_mul_left _ (show 0 < 2*d+1 by positivity)
    linarith only [h,show 0 ≤ d^3 by positivity]
  have e : 16*d ≤ charge P x := by
    apply le_add_of_le_of_nonneg _ (by positivity)
    have r : 16*exp (-2*P.h-12) ≤ exp (-2*P.h-6) := by
      apply mulExp
      rw [show -2*P.h-6-(-2*P.h-12)=(3:ℝ)+3 by ring,exp_add]
      nlinarith [add_one_le_exp (3:ℝ)]
    linarith
  have v : 0 ≤ cushion P x := (exp_pos _).le.trans (P.cl (by linarith))
  have h : exp (-2*d)*cushion P (x+d) ≤
      (1-2*d)*cushion P x-d*(charge P x/2) := by
    linarith only [mul_le_mul_of_nonneg_left a (exp_pos (-2*d)).le,
      mul_le_mul_of_nonneg_right u v,
      mul_le_mul_of_nonneg_left (P.first h0) (sq_nonneg d),
      mul_le_mul_of_nonneg_left e hd.le,
      mul_le_mul_of_nonneg_right (show 3/4 ≤ exp (-2*d) by linarith)
        (mul_pos hd (P.cpos x)).le]
  unfold reserve
  rw [mul_add,exp_add]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos (-2*x)).le]

lemma degree_bill (hx : x ≤ finish P) :
    3*exp (-x) ≤ exp P.H*exp (-2*x)*(charge P x/4) := by
  have h : 12*exp (-x) ≤ exp P.H*exp (-2*x)*exp (-2*P.h-6) := by
    rw [← exp_add,← exp_add]; apply mulExp; apply numExp
    unfold finish at hx; linarith [P.lo,P.big]
  unfold charge
  linarith only [h,show 0 ≤ exp P.H*exp (-2*x)*exp (-P.h-6+(x-finish P)/4) by positivity]

end Plan
end Discard.Hit
