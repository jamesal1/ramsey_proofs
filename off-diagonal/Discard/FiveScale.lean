module

public import Discard.Restart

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

/-- The running edge barrier and the logarithmic scale used at restart. -/
def bar (L e x : ℝ) := exp ((2+e)*L-(1-e)*x)
def tailL (L e : ℝ) := (2+84*e)*L
def cost (F : Finset (Finset V)) (L e : ℝ) (r : ℕ) (x : ℝ) :=
  (F.card:ℝ)*exp (-(e*L))^r*(1+2*x*r)

structure Params (L e U b : ℝ) (r : ℕ) : Prop where
  main : Scale (3*L) e b U
  small : e ≤ 1/10000
  large : 1 ≤ e*L
  big : 200 ≤ e^5*L
  low : 60 ≤ e*r
  high : 8*(r:ℝ) ≤ e*exp (e*L)

namespace Params
variable {L e U b x u q d : ℝ} {r : ℕ} (A : Params L e U b r)
include A

lemma lp : 1 ≤ L := by
  have : 0 < L := by by_contra! h; nlinarith [A.main.he,A.large]
  nlinarith [A.large,A.small]
lemma ee : e^2*L ≤ e*L := by linarith [A.main.ee]
lemma xle (hx : x ≤ goal L e) : x ≤ goal (3*L) e := by
  unfold goal at *
  nlinarith [A.small,A.lp, mul_le_mul_of_nonneg_right A.small (show 0 ≤ L by linarith [A.lp])]
lemma qlow (hu : u ≤ x+3*e*(3*L)) (hq : b*(U*exp (-u)) ≤ q) :
    exp (3*L-x-15*e*L) ≤ q := by
  apply le_trans _ ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    A.main.ub (exp_pos (-u)).le) A.main.bp.le).trans hq)
  rw [A.main.bdef,← exp_add,← exp_add,exp_le_exp]
  linarith [A.ee]
lemma win (hx : x ≤ goal L e) (h0 : 0 ≤ x) (hq : exp (3*L-x-15*e*L) ≤ q)
    (hd : 0 < d) (hs : d*r ≤ 1/2) :
    Window (exp L) q e (bar L e x) (bar L e (x+d)) (exp (-(e*L))) d r (bar L e x) (exp L) := by
  have hp := A.main.he
  have hh : 1 ≤ (r:ℝ) := by nlinarith [A.low,A.small]
  have h : 8*(r:ℝ) ≤ e*exp (e*L) := A.high
  unfold goal at hx
  unfold bar
  refine ⟨exp_pos _,exp_pos _,(exp_pos _).le,hp,by linarith [A.small],hd,hs,?_,?_,?_⟩
  · rw [← exp_nat_mul,← exp_nat_mul,← exp_add]; exact le_of_eq (by congr 1; ring)
  · apply (mul_le_mul_of_nonneg_right h (exp_pos L).le).trans
    rw [mul_assoc,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [exp_le_exp]; nlinarith [A.large]
  · rw [mul_assoc (8*(r:ℝ)),← sq]
    have B := exp_pos ((2+e)*L-(1-e)*x)
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg (exp L))) B.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity))
    simp only [sq,mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [exp_le_exp]; linarith [A.large]

lemma bar_small (hx : x ≤ goal L e) (h0 : 0 ≤ x) (hq : exp (3*L-x-15*e*L) ≤ q) :
    bar L e x ≤ b^3*q := by
  have bp := A.main.bp
  apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ b^3))
  unfold goal at hx
  unfold bar
  rw [A.main.bdef,← exp_nat_mul,← exp_add,exp_le_exp]
  norm_num
  linarith [A.ee,mul_le_mul_of_nonneg_left (show x ≤ L by linarith [A.large]) A.main.he.le,
    mul_le_mul_of_nonneg_right A.small (show 0 ≤ L by linarith [A.lp]),A.lp]

lemma tail (hq : exp (3*L-goal L e-15*e*L) ≤ q) :
    Scale (tailL L e) (50*e) (exp (-((50*e)^2 * tailL L e))) (50*e*q) ∧
    bar L e (goal L e) ≤ exp (tailL L e/2) := by
  have he := A.main.he
  have hl : 0 < L := by linarith [A.lp]
  have hL : 2*L ≤ tailL L e := by unfold tailL; linarith [A.large]
  have hL' : 0 < tailL L e := by linarith
  have hx : 200 ≤ (50*e)^5*tailL L e := A.big.trans (by gcongr <;> linarith)
  refine ⟨⟨by positivity,by linarith [A.small],?_,rfl,exponential_margin (by positivity) hL' hx,?_⟩,?_⟩
  · linarith [A.large,mul_le_mul_of_nonneg_left hL he.le]
  · have h1 : 1 ≤ e*exp (e*L) := by nlinarith [A.high,A.low,A.small]
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (show 0 ≤ 50*e by positivity))
    apply le_trans (le_mul_of_one_le_left (exp_pos _).le h1)
    rw [mul_assoc,← exp_add]
    gcongr
    · linarith
    · unfold tailL goal; linarith [A.large,show 0 ≤ e^2*L by positivity]
  · unfold bar goal tailL; rw [exp_le_exp]; linarith [show 0 ≤ e^2*L by positivity]
end Params

end Discard.Five
