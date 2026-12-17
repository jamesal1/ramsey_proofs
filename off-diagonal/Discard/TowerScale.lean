module

public import Discard.Tower

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Factor
open Five Law
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

def span (m : ℕ) (L : ℝ) := (m:ℝ)*L
def budget (m : ℕ) (L : ℝ) := (m:ℝ)*span m L
def err (m : ℕ) (e : ℝ) := e*(m:ℝ)*m
def finish (m : ℕ) (L e : ℝ) := span m L - 2*L - 40*e*budget m L
def tailL (m : ℕ) (L e : ℝ) := (2+86*err m e)*L

/-- Every level follows a moving exponential down to a level-dependent floor.
The gap between consecutive floors controls the second moment of hits. -/
def line (m : ℕ) (L e x : ℝ) (j : ℕ) := max
  (((j:ℝ)+1)*L + 2*e*L - (1-e)*x)
  (L + 12*((j:ℝ)+1)*e*span m L)
def bar (m : ℕ) (L e x : ℝ) (j : ℕ) := exp (line m L e x j)

variable {L e U b x u q d : ℝ} {m r : ℕ}

lemma bp (j : ℕ) : 0 < bar m L e x j := exp_pos _

structure Params (m : ℕ) (L e U b : ℝ) (r : ℕ) : Prop where
  main : Scale (span m L) e b U
  row : 3 ≤ m
  small : err m e ≤ 1/10000
  large : 1 ≤ e*L
  big : 200 ≤ e^5*L
  low : 60*(m:ℝ)*m ≤ e*r
  high : 8*(r:ℝ) ≤ e*exp (e*L)

namespace Params
variable (A : Params m L e U b r)
include A
lemma rowR : 3 ≤ (m:ℝ) := by exact_mod_cast A.row
lemma lp : 1 ≤ L := by
  have : 0 < L := by by_contra! h; nlinarith [A.main.he,A.large]
  nlinarith [A.large,A.main.small]
lemma D : 3*L ≤ span m L := mul_le_mul_of_nonneg_right A.rowR (by linarith [A.lp])
lemma W : span m L ≤ budget m L :=
  le_mul_of_one_le_left (by linarith [A.D,A.lp]) (by linarith [A.rowR])
lemma ee : e*budget m L ≤ L/10000 := by
  have h := mul_le_mul_of_nonneg_right A.small (show 0 ≤ L by linarith [A.lp])
  unfold budget span; unfold err at h; linarith
lemma ge : e*span m L ≤ e*budget m L := mul_le_mul_of_nonneg_left A.W A.main.he.le
lemma el : e*L ≤ e*span m L := mul_le_mul_of_nonneg_left (by linarith [A.D,A.lp]) A.main.he.le
lemma ltE : e ≤ err m e := by
  unfold err
  have h := A.main.he
  have hm : 1 ≤ (m:ℝ) := by linarith [A.rowR]
  exact (le_mul_of_one_le_right h.le hm).trans (le_mul_of_one_le_right (by positivity) hm)
lemma fp : 0 < finish m L e := by unfold finish; linarith [A.D,A.ee,A.lp]
lemma xle (hx : x ≤ finish m L e) : x ≤ goal (span m L) e := by
  unfold finish at hx
  unfold goal
  linarith [A.ge,A.lp]
lemma xs (hx : x ≤ finish m L e) : x ≤ span m L := by
  unfold finish at hx; linarith [A.ge,A.el,A.large,A.lp]
lemma qlow (hu : u ≤ x+3*e*span m L) (hq : b*(U*exp (-u)) ≤ q) :
    exp (span m L-x-5*e*span m L) ≤ q := by
  apply le_trans _ ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    A.main.ub (exp_pos (-u)).le) A.main.bp.le).trans hq)
  rw [A.main.bdef,← exp_add,← exp_add,exp_le_exp]
  linarith [A.main.ee]

lemma upper (hx : x ≤ finish m L e) :
    line m L e x (m-2) ≤ span m L-L+3*e*span m L-x := by
  have hm : (↑(m-2):ℝ) = (m:ℝ)-2 := by
    rw [Nat.cast_sub (by have := A.row; omega)]; norm_num
  have htop : (m:ℝ)*e*span m L = e*budget m L := by unfold budget;ring
  have hD := mul_le_mul_of_nonneg_left (A.xs hx) A.main.he.le
  unfold line;rw [hm]
  apply max_le
  · unfold span at *
    have H := A.el
    unfold span at H
    linarith
  · unfold finish at hx;linarith [A.ge,A.el,A.large]

/-- Logarithmic separation of successive bounds, including at the floor. -/
lemma gap (j : ℕ) : child (bar m L e x) j ≤ exp (line m L e x j - 12*e*span m L) := by
  cases j with
  | zero => simp [child,(exp_pos _).le]
  | succ j =>
    simp only [child,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,bar,exp_le_exp,line,Nat.cast_succ]
    rw [le_sub_iff_add_le,← max_add_add_right]
    apply max_le_max
    · linarith [A.ge,A.ee,A.lp]
    · exact le_of_eq (by ring)

lemma bar_small (hx : x ≤ finish m L e) (hq : exp (span m L-x-5*e*span m L) ≤ q) :
    bar m L e x (m-2) ≤ b^3*q := by
  have hb := A.main.bp
  apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ b^3))
  unfold bar
  rw [A.main.bdef,← exp_nat_mul,← exp_add,exp_le_exp]
  norm_num
  linarith [A.upper hx,A.ge,A.ee,A.lp,A.main.ee]
end Params

namespace Params
variable (A : Params m L e U b r)
include A
lemma win (hx : x ≤ finish m L e) (hq : exp (span m L-x-5*e*span m L) ≤ q)
    (hd : 0 < d) (hs : d*r ≤ 1/2) (j : ℕ) :
    Window (exp L) q e (bar m L e x j) (bar m L e (x+d) j) (exp (-(e*L))) d r
      (bar m L e x (m-2)) (child (bar m L e x) j) := by
  have hp := A.main.he
  have h := A.high
  have eu : e ≤ 1 := by linarith [A.main.small]
  have hB := bp (m:=m) (L:=L) (e:=e) (x:=x) j
  refine ⟨hB,bp _,(exp_pos _).le,hp,eu,hd,hs,?_,?_,?_⟩
  · have hline : line m L e x j ≤ line m L e (x+d) j + (1-e)*d := by
      unfold line
      rw [← max_add_add_right]
      apply max_le_max
      · exact le_of_eq (by ring)
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr eu) hd.le)
    unfold bar
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hline (Nat.cast_nonneg (α:=ℝ) r)]
  · apply (mul_le_mul_of_nonneg_right h (exp_pos L).le).trans
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold bar
    rw [← exp_add,exp_le_exp]
    have hl : L+12*((j:ℝ)+1)*e*span m L ≤ line m L e x j := le_max_right _ _
    have hD : 0 < span m L := by linarith [A.D,A.lp]
    linarith [A.el,A.large,show 0 ≤ (j:ℝ)*e*span m L by positivity]
  · have hg := A.gap (x:=x) j
    have hu := exp_le_exp.mpr (A.upper hx)
    have hz : 0 ≤ child (bar m L e x) j := by unfold child;split;exact le_rfl; exact (bp _).le
    apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h (exp_pos L).le)
      hg hz (by positivity)) hu (bp _).le (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity))
    unfold bar
    simp only [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [exp_le_exp]
    linarith [A.el,A.large]

lemma tail (hq : exp (span m L-finish m L e-5*e*span m L) ≤ q) :
    Scale (tailL m L e) (50*err m e) (exp (-((50*err m e)^2 * tailL m L e))) (50*err m e*q) ∧
    bar m L e (finish m L e) (m-2) ≤ exp (tailL m L e/2) := by
  have he := A.main.he
  have he' := he.trans_le A.ltE
  have hl : 0 < L := by linarith [A.lp]
  have hL : 2*L ≤ tailL m L e := by unfold tailL; nlinarith
  have hL' : 0 < tailL m L e := by linarith
  have hl' : e ≤ 50*err m e := by linarith [A.ltE]
  have heq : e*budget m L = err m e*L := by unfold err budget span;ring
  have hx : 200 ≤ (50*err m e)^5*tailL m L e := A.big.trans (by gcongr; linarith)
  refine ⟨⟨by positivity,by linarith [A.small],?_,rfl,exponential_margin (by positivity) hL' hx,?_⟩,?_⟩
  · exact A.large.trans (mul_le_mul hl' (by linarith) hl.le (by positivity))
  · have h1 : 1 ≤ e*exp (e*L) := by
      have hr : 1 ≤ (r:ℝ) := by nlinarith [A.rowR,A.low,A.main.small]
      linarith [A.high]
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (show 0 ≤ 50*err m e by positivity))
    apply le_trans (le_mul_of_one_le_left (exp_pos _).le h1)
    rw [mul_assoc,← exp_add]
    apply mul_le_mul hl' _ (exp_pos _).le (by positivity)
    rw [exp_le_exp]
    unfold tailL finish
    linarith [A.ge,A.el,A.large,show 0 ≤ (err m e)^2*L by positivity]
  · unfold bar; rw [exp_le_exp]
    apply (A.upper le_rfl).trans
    unfold finish tailL; linarith [A.ge]
end Params
end Discard.Factor
