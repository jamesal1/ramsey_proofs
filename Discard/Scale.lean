module

public import Discard.Update

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

structure Scale (L e b U : ℝ) : Prop where
  he : 0 < e
  small : e ≤ 1/100
  large : 1 ≤ e*L
  bdef : b = exp (-(e^2*L))
  tiny : 100*L*b ≤ e
  ub : exp ((1-e)*L) ≤ U

def goal (L e : ℝ) := (1-40*e)*L
def cut (L e : ℝ) := (1/2-10*e)*L
def slope (e : ℝ) (x L : ℝ) := (2-2*e)*x + min x (cut L e)
def edgeExp (b θ x u : ℝ) := -(2+θ)*u + (θ+θ^2+10*b)*x

namespace Scale
variable {L e b U : ℝ} (S : Scale L e b U)
include S
lemma lp : 1 ≤ L := by nlinarith [S.he,S.small,S.large,show 0 < L by by_contra! h; nlinarith [S.he,S.large]]
lemma up : 0 < U := lt_of_lt_of_le (exp_pos _) S.ub
lemma bp : 0 < b := S.bdef.symm ▸ exp_pos _
lemma be : 100*b ≤ e := by nlinarith [S.tiny,S.lp,S.bp]
lemma bu : b ≤ 1 := by linarith [S.be,S.small]
lemma ge : 0 < goal L e := mul_pos (by linarith [S.small]) (by linarith [S.lp])
lemma ce : 0 < cut L e := mul_pos (by linarith [S.small]) (by linarith [S.lp])
lemma ee : e^2*L ≤ e*L := by
  have := S.small
  nlinarith only [mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith) (show 0 ≤ e*L by linarith [S.large])]

lemma qlarge {x u : ℝ} (hx : x ≤ goal L e) (hu : u ≤ x+5*e*L) :
    1 ≤ b * (b * (U * exp (-u))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right S.ub (exp_pos (-u)).le) S.bp.le) S.bp.le)
  rw [S.bdef,← exp_add,← exp_add,← exp_add,one_le_exp_iff]
  unfold goal at hx
  linarith [S.ee,S.large]

lemma early {x u q : ℝ} (hx : x ≤ cut L e) (hu : u ≤ x+5*e*L)
    (hq : b * (U * exp (-u)) ≤ q) :
    3 * exp (L/2) ≤ 2*e*q := by
  have he : exp (L/2) ≤ b * q := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hq S.bp.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right S.ub (exp_pos (-u)).le) S.bp.le) S.bp.le)
    rw [S.bdef,← exp_add,← exp_add,← exp_add,exp_le_exp]
    unfold cut at hx
    linarith [S.ee,S.large]
  have hp := S.bp
  have up := S.up
  have hqp : 0 ≤ q := le_trans (by positivity) hq
  linarith [mul_le_mul_of_nonneg_right (show 3*b ≤ 2*e by linarith [S.be,S.he]) hqp]

lemma triangle {x u : ℝ} (hx : x ≤ goal L e) (hu : u ≤ x+5*e*L) :
    exp (L/2) * exp (-slope e x L) ≤ b^4 * U * (exp (-u))^3 := by
  have hp := S.bp
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    S.ub (show 0 ≤ b^4 by positivity)) (show 0 ≤ (exp (-u))^3 by positivity))
  rw [S.bdef, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  norm_num
  have hz : e*x ≤ e*L := by
    apply mul_le_mul_of_nonneg_left _ S.he.le
    unfold goal at hx; linarith [S.large]
  unfold slope cut
  unfold goal at hx
  rcases le_total x ((1/2-10*e)*L) with h|h
  · rw [min_eq_left h]
    linarith [S.ee, mul_le_mul_of_nonneg_right S.small (show 0 ≤ L by linarith [S.lp]), S.lp]
  · rw [min_eq_right h]
    linarith [S.ee,S.large]

lemma clock {x u : ℝ} (hx : x ≤ L) (he : -2*u-e^2*L ≤ edgeExp b e x u) :
    u ≤ x + 3*e*L := by
  have h : 10*b*x ≤ e^2*L := by
    have hp := S.he
    have hb := S.bp
    linarith only [S.tiny, S.he, mul_le_mul_of_nonneg_left hx hb.le,
      mul_le_mul_of_nonneg_left S.large hp.le]
  apply le_of_mul_le_mul_left _ S.he
  unfold edgeExp at he
  nlinarith only [he,h,mul_le_mul_of_nonneg_left hx (sq_nonneg e)]

lemma reward {x u q : ℝ} (hx : x ≤ L)
    (hm : q * exp (-u) ≤ U * exp (edgeExp b 0 x u)) :
    (1-e)*q ≤ U * exp (-u) := by
  have hr : (1-e)*exp (10*b*x) ≤ 1 := by
    rw [← le_div_iff₀ (exp_pos _), one_div, ← exp_neg]
    apply le_trans _ (add_one_le_exp _)
    linarith [S.tiny,S.he,mul_le_mul_of_nonneg_left hx S.bp.le]
  have hp := S.up
  apply le_of_mul_le_mul_right _ (exp_pos (-u))
  rw [mul_assoc, mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left hm (show 0 ≤ 1-e by linarith [S.small]))
  rw [show edgeExp b 0 x u = 10*b*x + (-u + -u) by unfold edgeExp; ring, exp_add, exp_add]
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ U * (exp (-u)*exp (-u)) by positivity)]

end Scale
end Discard
