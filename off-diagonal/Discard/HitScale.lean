module

public import Discard.HitRisk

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

/-- H is the log of the padded degree target. We reserve a shorter
terminal interval for a static codegree cap. -/
structure Plan where
  H : ℝ
  h : ℝ
  L : ℝ
  /-- Log of the independence cap used in the hit calculation. -/
  A : ℝ
  ap : 0 ≤ A
  /-- Logarithmic saving in the initial edge cap. -/
  D : ℝ
  u : ℝ
  /-- Logarithmic slack parameter used in the degree reserve. -/
  g : ℝ
  hits : ℕ
  power : ℕ
  big : 5000 ≤ h
  scale : exp h = H
  span : 100*h ≤ H
  small : 3*h+g/2+100 ≤ L
  gp : 0 ≤ g
  gh : g ≤ h
  jp : 0 < hits
  high : L+u+2*h ≤ H
  ds : 3*h ≤ D
  dl : D ≤ L
  lo : 0 ≤ u
  hi : 10*u ≤ H
  floor : hits*(h+log hits+10)+A ≤ L+u+80 ∨ H+h ≤ D+L+u
  edge : A+20 ≤ hits*(D-5*h-g/2-140) ∨
    (A+20 ≤ hits*(D-3*h-g/2-140) ∧ hits*(h+log hits+18)+A ≤ L+u+80)
  rlo : exp (h+6) ≤ power
  rhi : (power:ℝ) ≤ exp (h+7)

def W (h : ℝ) := h/2+4
def threshold (P : Plan) := P.H+P.h-P.D-P.L-P.u
def finish (P : Plan) := P.H-P.u-3*P.h-1000
def stage (P : Plan) := P.H-P.L-P.u-W P.h-120
def line (P : Plan) (x : ℝ) :=
  let y := min x (threshold P)
  P.H+P.h-P.D+100-y+y*exp (-P.h)+exp ((y-threshold P)/P.hits)
def barrier (P : Plan) (x : ℝ) := exp (line P x)
def eta (P : Plan) (x : ℝ) := exp (-P.h)+exp ((x-threshold P)/P.hits-log P.hits-2)
def ell (P : Plan) (x : ℝ) :=
  max (-2*P.h-15) ((x-threshold P)/P.hits-P.h-log P.hits-10)
def slopeT (P : Plan) (x : ℝ) := exp (-P.h)+exp ((x-finish P)/2-2)
def tolerance (P : Plan) (x : ℝ) := if x ≤ stage P then (1:ℝ) else slopeT P x
def price (P : Plan) (x : ℝ) := 1/tolerance P x
def bend (z : ℝ) := exp (min z 0) + max z 0
def envelope (P : Plan) (x : ℝ) :=
  P.h-P.L-3*x+4*x*exp (-P.h)+bend (x-stage P)+exp ((x-finish P)/2)
def cushion (P : Plan) (x : ℝ) :=
  exp (-P.g-2) - x*exp (-2*P.h-6) - exp (-P.h-6+(x-finish P)/4)
def charge (P : Plan) (x : ℝ) :=
  exp (-2*P.h-6) + exp (-P.h-6+(x-finish P)/4)/4

lemma numExp {a b : ℝ} (h : a ≤ b+1) : a ≤ exp b := h.trans (add_one_le_exp b)
lemma exp_inc {a b : ℝ} : (b-a)*exp a ≤ exp b-exp a := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add,sub_add_cancel] at h
  linarith

lemma mulExp {a b c : ℝ} (h : a ≤ exp (c-b)) : a*exp b ≤ exp c := by
  rw [exp_sub] at h
  exact (le_div_iff₀ (exp_pos _)).mp h

namespace Plan
variable (P : Plan) {x q d : ℝ}
lemma hp : 0 < P.H := P.scale ▸ exp_pos _
lemma lp : 0 < P.L := by linarith [P.big,P.small,P.gp]
lemma Hinv : P.H*exp (-P.h) = 1 := by rw [← P.scale,exp_neg,mul_inv_cancel₀ (exp_pos _).ne']
lemma invsmall : exp (-P.h) ≤ 1/4 := by
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (numExp (by linarith [P.big]))
lemma fp : 0 < finish P := by unfold finish; linarith [P.hi,P.span,P.big]
lemma fh : finish P ≤ P.H := by unfold finish; linarith [P.lo,P.big]
lemma posStage : 0 < stage P := by unfold stage W; linarith [P.big,P.hi,P.high,P.span]
lemma lower (hx : x ≤ finish P) : 1 ≤ exp (P.H-x-W P.h) := by
  rw [one_le_exp_iff]; unfold finish at hx; unfold W; linarith [P.lo,P.big]
lemma baseD : P.H+P.h-P.D ≤ -1 + line P 0 := by
  unfold line
  dsimp only
  have h := mul_le_mul_of_nonpos_left P.invsmall (min_le_left 0 (threshold P))
  have l := mul_le_mul_of_nonpos_left (show exp (-P.h) ≤ 1 by linarith [P.invsmall])
    (min_le_left 0 (threshold P))
  linarith [exp_pos ((min 0 (threshold P)-threshold P)/P.hits)]
lemma base : P.H+P.h-P.L ≤ -1 + line P 0 := by linarith [P.baseD,P.dl]
lemma top (hx : x ≤ P.H) :
    line P x ≤ max (P.H+P.h-P.D+102-x) (P.L+P.u+102) := by
  have h1 : min x (threshold P)*exp (-P.h) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hx) (exp_pos _).le).trans P.Hinv.le
  have h2 : exp ((min x (threshold P)-threshold P)/P.hits) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (min_le_right _ _)) (by positivity))
  unfold line; dsimp only
  rcases le_total x (threshold P) with h|h
  · apply le_trans _ (le_max_left _ _)
    rw [min_eq_left h] at *; linarith
  · apply le_trans _ (le_max_right _ _)
    rw [min_eq_right h] at *
    unfold threshold at *; linarith
lemma eSmall (hx : x ≤ threshold P) : eta P x ≤ 1 := by
  have l : (1:ℝ) ≤ P.hits := by exact_mod_cast P.jp
  have a : (x-threshold P)/P.hits ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)
  have h : exp ((x-threshold P)/P.hits-log P.hits-2) ≤ 1/3 := by
    rw [← neg_neg ((x-threshold P)/P.hits-log P.hits-2),exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (numExp (by linarith [log_nonneg l]))
  unfold eta; linarith [P.invsmall]
lemma slide (hx : x ≤ threshold P) (hd : 0 < d) :
    -((1-eta P x)*d) + line P x ≤ line P (x+d) := by
  have ue := P.eSmall hx
  let y := min (x+d) (threshold P)
  have hy : min (x+d) (threshold P) = y := rfl
  have hy1 : x ≤ y := hy ▸ le_min (by linarith) hx
  have hy2 : y ≤ x+d := hy ▸ min_le_left _ _
  have jp' : (0:ℝ) < P.hits := by exact_mod_cast P.jp
  have hg : exp ((x-threshold P)/P.hits-log P.hits-2) ≤ exp ((x-threshold P)/P.hits)/P.hits := by
    apply le_trans (exp_le_exp.mpr (by linarith :
      (x-threshold P)/P.hits-log P.hits-2 ≤ (x-threshold P)/P.hits-log P.hits))
    rw [exp_sub,exp_log jp']
  have h := exp_inc (a:=(x-threshold P)/P.hits) (b:=(y-threshold P)/P.hits)
  rw [← sub_div,sub_sub_sub_cancel_right,div_mul_eq_mul_div,mul_div_assoc] at h
  have h' := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hy1)
  have h'' := mul_le_mul_of_nonneg_left hy2 (sub_nonneg.mpr ue)
  unfold line; dsimp only; rw [min_eq_left hx,hy]
  unfold eta at *
  linarith only [h,h',h'']

end Plan
end Discard.Hit
