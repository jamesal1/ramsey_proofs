module

public import Discard.CenteredBooks

/-! Explicit cost of the adaptive monitor with ranks up to the reciprocal
of Hq, subject to a cubic loss in log t. -/
@[expose] public section
noncomputable section
open Finset Real
namespace Discard.CenteredHits
set_option maxHeartbeats 2200000

structure Scale where
  H : ℝ
  q : ℝ
  L : ℝ
  s : ℝ
  c : ℝ
  K : ℕ
  qp : 0 < q
  time : 1+K*q ≤ H
  height : log H ≤ L
  logSize : 1 ≤ L
  rank : L ≤ s
  coef : 1 ≤ c
  room : 10^10*c^2*H*q*s*L^3 ≤ 1

namespace Scale
variable (W : Scale)

def excess := W.c*W.q*W.L/W.s
def slope := 1/(200*W.s*W.L)
def rate := 1/(100000*W.H*W.s)
def width := 2000*W.s*W.L

lemma hp : 1 ≤ W.H := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) W.qp.le)).trans W.time
lemma lp : 0 < W.L := zero_lt_one.trans_le W.logSize
lemma sp : 0 < W.s := W.lp.trans_le W.rank
lemma cp : 0 < W.c := zero_lt_one.trans_le W.coef
lemma dp : 0 < W.excess := by
  have := W.cp
  have := W.qp
  have := W.sp
  have := W.lp
  unfold excess; positivity

lemma high : W.q+4*W.excess ≤ 5*W.c*W.q := by
  have b : W.excess ≤ W.c*W.q := by
    exact (div_le_iff₀ W.sp).mpr (mul_le_mul_of_nonneg_left W.rank (mul_pos W.cp W.qp).le)
  linarith only [b,le_mul_of_one_le_left W.qp.le W.coef]

def cost := W.c^2*W.H*W.q*W.s*W.L^3

lemma cheap : W.cost ≤ 1/10^10 := by
  unfold cost; linarith only [W.room]

lemma part : W.c*W.H*W.q*W.s ≤ W.cost := by
  have := W.hp
  have := W.qp
  have := W.sp
  have := W.cp
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ W.coef (show (2:ℕ) ≠ 0 by decide)) (zero_le_one.trans W.hp)) W.qp.le) W.sp.le).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ W.logSize))

lemma low : W.q+4*W.excess+W.q ≤ W.rate := by
  have hp := zero_lt_one.trans_le W.hp
  have sp := W.sp
  have h : W.q+4*W.excess+W.q ≤ 6*W.c*W.q := by
    linarith only [W.high,le_mul_of_one_le_left W.qp.le W.coef]
  refine h.trans ((le_div_iff₀ (by positivity : 0 < 100000*W.H*W.s)).mpr ?_)
  linarith only [W.part,W.cheap]

lemma payment :
    W.K*(8*(W.q+4*W.excess)*W.q + 64*(W.q+4*W.excess)^2/W.slope) +
      (8*W.excess*W.width/W.rate)*log W.H ≤ 1/5 := by
  have hp := zero_lt_one.trans_le W.hp
  have sp := W.sp
  have lp := W.lp
  have cp := W.cp
  have dp := W.dp
  have qp := W.qp
  have bp : 0 < W.slope := by unfold slope; positivity
  have μp : 0 < W.rate := by unfold rate; positivity
  have wp : 0 < W.width := by unfold width; positivity
  have time : W.K*W.q ≤ W.H := by linarith only [W.time]
  have a : W.K*(8*(W.q+4*W.excess)*W.q+64*(W.q+4*W.excess)^2/W.slope) ≤
      40*(W.c*W.H*W.q) + 320000*(W.c^2*W.H*W.q*W.s*W.L) := by
    calc
      _ ≤ W.K*(8*(5*W.c*W.q)*W.q+64*(5*W.c*W.q)^2/W.slope) := by
        have := W.high
        gcongr
      _ = 40*(W.K*W.q)*(W.c*W.q) + 320000*(W.K*W.q)*(W.c^2*W.q*W.s*W.L) := by
        unfold slope; field_simp; ring
      _ ≤ 40*W.H*(W.c*W.q) + 320000*W.H*(W.c^2*W.q*W.s*W.L) := by gcongr
      _ = _ := by ring
  have b : 8*W.excess*W.width/W.rate*log W.H ≤ 1600000000*W.cost := by
    apply (mul_le_mul_of_nonneg_left W.height (by positivity : 0 ≤ 8*W.excess*W.width/W.rate)).trans
    have eq : 8*W.excess*W.width/W.rate*W.L = 1600000000*(W.c*W.H*W.q*W.s*W.L^3) := by
      unfold excess width rate; field_simp; ring
    rw [eq,cost]
    have h := le_self_pow₀ W.coef (show (2:ℕ) ≠ 0 by decide)
    gcongr
  have a₁ : W.c*W.H*W.q ≤ W.cost :=
    (le_mul_of_one_le_right (by positivity) (W.logSize.trans W.rank)).trans W.part
  have a₂ : W.c^2*W.H*W.q*W.s*W.L ≤ W.cost :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ W.logSize (show (3:ℕ) ≠ 0 by decide)) (by positivity)
  linarith only [a,b,a₁,a₂,W.cheap]

def schedule : Schedule where
  K := W.K
  H := W.H
  q := W.q
  β := W.slope
  d := W.excess
  μ := W.rate
  M := W.width
  qn := W.qp.le
  bp := by have := W.sp; have := W.lp; unfold slope; positivity
  dp := W.dp
  mp := by have := W.sp; have := zero_lt_one.trans_le W.hp; unfold rate; positivity
  width := by have := W.sp; have := W.lp; unfold width; positivity
  time := W.time
  cost := W.payment

end Scale
end Discard.CenteredHits
