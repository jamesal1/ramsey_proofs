module

public import Discard.CrossMarks

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

namespace Info
open Sample

variable {E : Type} [Fintype E] {x y : E → ℝ} {A : V → E → ℝ}
variable {u b D β γ B C d q : ℝ} {k : ℕ} {p : Law s}

namespace Half
variable {w : Finset V} {r : ℕ} {z : ℝ}

structure Window (t : ℕ) (L H : ℝ) : Prop extends Large t L where
  lh : L ≤ H
  room : H^2*L^3*log L ≤ exp (-100)*exp L

namespace Window
variable (W : Window t L H)
include W

lemma tall : 100 ≤ L := by linarith [W.big,W.wide]
lemma hp : 0 < H := W.lp.trans_le W.lh
lemma one : 1 ≤ H := W.pos.trans W.lh
lemma hu : 2*log H ≤ L := by
  have hp := W.hp
  have lp := W.lp
  have ll : 1 ≤ log L := by linarith [W.big]
  have llp : 0 < log L := by linarith
  have b := log_le_log (show 0 < H^2*L^3*log L by positivity) W.room
  rw [log_mul (by positivity) (by linarith),log_mul (by positivity) (by positivity),log_pow,
    log_pow,← exp_add,log_exp] at b
  norm_num at b; linarith [W.big,log_nonneg ll]

omit W in
lemma power_at {J Y : ℝ} (room : H^2*L^3*J ≤ exp (-100)*exp Y) :
    10^12 * exp 10 * (H^2*L^3*J) ≤ exp Y := by
  have a : (10:ℝ) ≤ exp 7 := by
    have e : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    rw [show (7:ℝ)=↑(7:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (10:ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) e _)
  refine le_trans (mul_le_mul_of_nonneg_left room (by positivity)) ?_
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a 12) (exp_pos _).le)
    (by positivity))
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  norm_num; linarith

lemma power : 10^12 * exp 10 * (H^2*L^3*log L) ≤ exp L := power_at W.room

lemma weak : 10^12 * (H^2*L^2) ≤ exp L := by
  have hp := W.hp
  have lp := W.lp
  have b : H^2*L^2 ≤ H^2*L^3*log L :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ W.pos (by decide : 2 ≤ 3))
      (sq_nonneg H)) (le_mul_of_one_le_right (by positivity) (by linarith [W.big]))
  apply le_trans _ W.power
  exact mul_le_mul (le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by norm_num)))
    b (by positivity) (by positivity)

lemma factor : exp (-L) ≤ 4*H/t ∧ 4*H/t ≤ 1 := by
  have p := W.tp
  rw [exp_neg,W.eq,inv_eq_one_div,div_le_div_iff_of_pos_right p,div_le_one p]
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  constructor
  · linarith [W.one]
  rw [← W.eq,← log_le_iff_le_exp (mul_pos (by norm_num) W.hp),
    log_mul (by norm_num) W.hp.ne']
  linarith [W.hu,W.tall]

lemma tail (hh : exp (L/25) ≤ H) : 1 ≤ H-H/(100*L) ∧ H-H/(100*L) ≤ H ∧
    10000*(H-H/(100*L)) ≤
      exp H*(1+1/(10*L))*exp (-(H-H/(100*L)))*(1/(100*L)) := by
  have lp := W.lp
  have hp := W.hp
  have h : H/(100*L) ≤ H/2 := by field_simp; nlinarith [W.tall]
  have z := sub_le_self H (show 0 ≤ H/(100*L) by positivity)
  refine ⟨by linarith [W.lh,W.tall],z,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left z (by norm_num)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (exp_pos H).le
      (le_add_of_nonneg_right (show 0 ≤ 1/(10*L) by positivity))) (exp_pos _).le)
    (by positivity))
  rw [← exp_add,show H+ -(H-H/(100*L))=H/(100*L) by ring,mul_one_div,
    le_div_iff₀ (by positivity),← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) hp.ne',
    log_mul (by norm_num) lp.ne']
  have l := (CliqueMoment.scales W.toLarge hh).2
  rw [show H/(500*L)= H/(100*L)/5 by ring] at l
  linarith [W.big,W.tall,W.hu,W.wide,le_self_pow₀ W.pos (show (4:ℕ) ≠ 0 by decide),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

lemma tiny : 10000*exp (-3*L) ≤ 1/(100*L) ∧
    100000*(H-H/(100*L))*exp (-3*L) ≤ 1/(100*L) := by
  have lp := W.lp
  have hp := W.hp
  have b : 100000*H*exp (-3*L) ≤ 1/(100*L) := by
    rw [le_div_iff₀ (by positivity),← exp_zero]
    rw [mul_right_comm,← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_exp,log_mul (by positivity) (by positivity),log_mul (by norm_num) hp.ne',
      log_mul (by norm_num) lp.ne']
    linarith [W.big,W.hu,W.wide,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100000),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  constructor <;> refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) b
  · linarith [W.one]
  · linarith [show 0 < H/(100*L) by positivity]

lemma edge (hh : exp (L/25) ≤ H) :
    4*(exp H*(4*H/t)) ≤ exp H*(1+1/(10*L)) *
      ((1/(100*L))^2/(10000*(H-H/(100*L)))) := by
  have tp := W.tp
  have hp := W.hp
  have lp := W.lp
  have xp : 0 < H-H/(100*L) := by linarith [(W.tail hh).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (W.tail hh).2.1 (by norm_num))) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (exp_pos H).le (le_add_of_nonneg_right
      (show 0 ≤ 1/(10*L) by positivity))) (by positivity))
  have b := W.weak
  rw [W.eq] at b
  field_simp
  linarith [show 0 ≤ H^2*L^2 by positivity]

end Window

end Half
end Info
end Discard.Hit
