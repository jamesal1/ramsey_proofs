module

public import Discard.IdealBound
public import Discard.HitFive

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit.Adaptive
open Info.Half
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H B Y : ℝ}

/-- Absolute loss in the divisor at log degree H. -/
def lossAt (t : ℕ) (L H : ℝ) : ℝ :=
  if H = L then 4
  else if 12*log H ≤ L then
    (if H+log H ≤ 2*L+2 then 3 else 5)*log H + 1010
  else max (102400*L) (640000*H^3/t)

/-- The extra rank used in the large-degree case. At rank 2 the edge
cap already supplies everything. -/
def rankAt (t : ℕ) (L H : ℝ) : ℕ :=
  if 12*log H ≤ L then 2
  else ⌈if 100*L^3 ≤ lossAt t L H then L else (32:ℝ)⌉₊

lemma large_loss (W : Window t L H) (big : ¬12*log H ≤ L) :
    lossAt t L H = max (102400*L) (640000*H^3/t) := by
  have ne : H ≠ L := by intro e; rw [e] at big; linarith [W.wide,W.big]
  simp [lossAt,ne,big]

lemma beyond (W : Window t L H) (big : ¬12*log H ≤ L) :
    1000000*L^2 ≤ H := by
  rw [← log_le_log_iff (by have := W.lp; positivity) W.hp,
    log_mul (by norm_num) (pow_ne_zero 2 W.lp.ne'),log_pow]
  norm_num
  have z : log 1000000 ≤ 54 := by
    rw [show (1000000:ℝ)=10^6 by norm_num,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  linarith [W.wide,W.big]

lemma loss_bounds (W : Window t L H) :
    0 ≤ lossAt t L H ∧ 2*lossAt t L H ≤ H ∧
    lossAt t L H ≤ 1228800*log H + 640000*H^3/t := by
  have hp := W.hp
  have tp := W.tp
  have lp := W.lp
  have lh := W.lh
  have lg := W.big.trans (log_le_log lp lh)
  have p : 0 ≤ 640000*H^3/t := by positivity
  by_cases big : 12*log H ≤ L
  · unfold lossAt
    split_ifs <;> constructor <;> try constructor
    all_goals linarith [W.tall]
  rw [large_loss W big]
  have z := beyond W big
  have h : 1280000*H^2 ≤ t := by
    have w := W.weak
    rw [W.eq] at w
    linarith only [w,sq_nonneg H,mul_le_mul_of_nonneg_left
      (one_le_pow₀ W.pos (n:=2)) (sq_nonneg H)]
  have u : 2*(640000*H^3/t) ≤ H := by
    rw [← mul_div_assoc,div_le_iff₀ tp]
    linarith only [mul_le_mul_of_nonneg_right h hp.le]
  rcases le_total (102400*L) (640000*H^3/t) with l|l
  · rw [max_eq_right l]; exact ⟨p,u,by linarith⟩
  rw [max_eq_left l]
  exact ⟨by positivity,by nlinarith [W.tall],by linarith⟩

/-- One estimate above the triangle-free base. Only large log degrees
need another clique cap, whose rank is selected from the log degree. -/
theorem independence (W : Window t L H) (large : 3*L ≤ 2*H)
    (ns : exp H ≤ N s) (ha : α G s ≤ exp L) (hd : M G s ≤ N s*exp H)
    (hc : Cap G s (exp H*(H/t)))
    (hr : ¬12*log H ≤ L → Links G (rankAt t L H) s
      (exp H*(4*H/t)^(rankAt t L H-1))) :
    (H-lossAt t L H)*(N s/exp H) ≤ α G s := by
  have hp := W.hp
  have tp := W.tp
  have lp := W.lp
  by_cases small : 12*log H ≤ L
  · have big := W.big.trans (log_le_log lp W.lh)
    have ne : H ≠ L := by linarith
    have c : Cap G s (exp (H+log H-L)) := by
      rw [exp_sub,exp_add,exp_log hp,W.eq,mul_div_assoc]; exact hc
    unfold lossAt
    rw [ite_eq_right ne,ite_eq_left small]
    split
    next h =>
      simpa only [zero_add,sub_add_eq_sub_sub] using
        estimate (a:=0) W.one big small large (Or.inr ⟨rfl,h⟩) ha hd c
    next =>
      simpa only [show (2:ℝ)+3=5 by norm_num,sub_add_eq_sub_sub] using
        estimate (a:=2) W.one big small large (Or.inl rfl) ha hd c
  have high : 102400*L ≤ lossAt t L H := by rw [large_loss W small]; exact le_max_left _ _
  have bill : 640000*H^3 ≤ lossAt t L H*t := by
    rw [large_loss W small,← div_le_iff₀ tp]; exact le_max_right _ _
  have low : lossAt t L H ≤ H := by linarith [(loss_bounds W).2.1]
  obtain ⟨K,D,J,eq,S,b,jl,width,room⟩ := choose_rank W high bill
  have r := hr small
  rw [rankAt,ite_eq_right small,← eq] at r
  apply ideal_window W S b jl width room low bill ns ha hd _ r
  intro x hx y hy e
  apply (hc x hx y hy e).trans
  gcongr
  linarith

end Discard.Hit.Adaptive
