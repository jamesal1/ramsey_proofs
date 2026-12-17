module

public import Discard.HalfBound

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H B Y : ℝ}

namespace Info.Half

/-- A fixed rank suffices whenever the cubic loss is still small.
For a shorter clock we use the original growing rank. -/
lemma choose_rank (W : Window t L H) (high : 102400*L ≤ B)
    (bill : 640000*H^3 ≤ B*t) :
    ∃ K D J : ℝ, K = (if 100*L^3 ≤ B then L else 32) ∧
      RankScale L K D ∧ 100*K^2*L ≤ B ∧ log L ≤ J ∧
      log H-log (B/2) ≤ 20*J ∧ H^2*L^3*J ≤ exp (-100)*exp (L-D) := by
  have lp := W.lp
  have hp := W.hp
  have ll := W.tall
  have bp : 0 < B := lt_of_lt_of_le (by positivity) high
  by_cases big : 100*L^3 ≤ B
  · let J := exp (-100)*exp L/(H^2*L^3)
    have jl : log L ≤ J := (le_div_iff₀ (by positivity)).mpr (by linarith only [W.room])
    have jp : 0 < J := by linarith [W.big]
    refine ⟨L,0,J,(ite_eq_left big).symm,⟨by linarith,le_rfl,le_rfl,by linarith⟩,by linarith,jl,?_,?_⟩
    · have b : H^3 ≤ B * exp L := by rw [W.eq]; linarith [show 0 < H^3 by positivity]
      have z := log_le_log (show 0 < H^3 by positivity) b
      rw [log_pow,log_mul bp.ne' (exp_pos _).ne',log_exp] at z
      have a := log_le_sub_one_of_pos jp
      conv_lhs at a =>
        unfold J
        rw [log_div (by positivity) (by positivity),← exp_add,log_exp,
          log_mul (by positivity) (by positivity),log_pow,log_pow]
      rw [log_div bp.ne' (by norm_num)]
      norm_num at z a
      linarith [W.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    · unfold J; rw [sub_zero]; field_simp; exact le_rfl
  · refine ⟨32,L/4,L,(ite_eq_right big).symm,⟨by norm_num,by linarith,by positivity,by linarith⟩,
      by linarith,by linarith [W.wide],?_,?_⟩
    · linarith [W.hu,log_nonneg (show 1 ≤ B/2 by linarith)]
    have z : H^3 ≤ L^3*exp L := by
      have mul := mul_le_mul_of_nonneg_right (le_of_not_ge big) (exp_pos L).le
      rw [← W.eq] at bill
      linarith [show 0 < H^3 by positivity]
    have u := log_le_log (show 0 < H^3 by positivity) z
    rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_exp] at u
    rw [← exp_add,← log_le_iff_le_exp (by positivity),log_mul (by positivity) lp.ne',
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num at u ⊢
    linarith [W.big,W.wide]

/-- The row pays an additive loss B. The entropy schedule can use the
whole available width, even when the clock runs very close to H. -/
theorem ideal_window {K D J : ℝ} (W : Window t L H) (S : RankScale L K D)
    (high : 100*K^2*L ≤ B) (jl : log L ≤ J) (width : log H-log (B/2) ≤ 20*J)
    (room : H^2*L^3*J ≤ exp (-100)*exp (L-D)) (low : B ≤ H) (bill : 640000*H^3 ≤ B*t)
    (ns : exp H ≤ N s) (ha : α G s ≤ exp L) (hd : M G s ≤ N s*exp H)
    (hc : Cap G s (exp H*(4*H/t)))
    (hr : Links G ⌈K⌉₊ s (exp H*(4*H/t)^(⌈K⌉₊-1))) :
    (H-B)*(N s/exp H) ≤ α G s := by
  have lp := W.lp
  have hp := W.hp
  have tp := W.tp
  have ll := W.tall
  have lowB : 100*L ≤ B := by
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ K by linarith [S.lo]) (n:=2)) lp.le]
  have bp : 0 < B := by linarith
  have b1 : 20 ≤ B := by linarith
  let R := B/(20*H)
  let X := H-B/2
  have rp : 0 < R := by unfold R; positivity
  have r1 : R ≤ 1/20 := by unfold R; field_simp; linarith
  have rl : 1/H ≤ R := by unfold R; field_simp; linarith
  have xl : 1 ≤ X := by unfold X; linarith
  have xp : 0 < X := by linarith
  have xu : X ≤ H := by unfold X; linarith
  have tail : H-X = B/2 := by unfold X; ring
  have avail : 100000*H^2 ≤ exp L := by
    linarith only [W.weak,mul_le_mul_of_nonneg_left (one_le_pow₀ W.pos (n:=2))
      (sq_nonneg H),sq_nonneg H]
  have tiny : 100000*H*exp (-3*L) ≤ R := by
    apply le_trans _ rl
    rw [le_div_iff₀ hp,mul_right_comm,← exp_zero]
    rw [show 100000*H*H = 100000*H^2 by ring]
    exact (mul_le_mul_of_nonneg_right avail (exp_pos _).le).trans
      (by rw [← exp_add,exp_le_exp]; linarith)
  have price : 4 ≤ R*exp L := by
    apply le_trans _ (mul_le_mul_of_nonneg_right rl (exp_pos _).le)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hp]
    linarith [le_self_pow₀ W.one (show (2:ℕ) ≠ 0 by decide)]
  let F := exp H*(1+10*R)
  have fl : exp H ≤ F := le_mul_of_one_le_right (exp_pos H).le
    (le_add_of_nonneg_right (by positivity))
  have slack : exp H ≤ F*(1-4*R) := by
    unfold F
    rw [mul_assoc]
    apply le_mul_of_one_le_right (exp_pos H).le
    nlinarith
  have big : 10000*X ≤ F*exp (-X)*R := by
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right fl (exp_pos _).le)
      rl (by positivity) (mul_nonneg (le_trans (exp_pos _).le fl) (exp_pos _).le))
    rw [← exp_add,← sub_eq_add_neg,tail,mul_one_div,le_div_iff₀ hp]
    apply le_trans _ (avail.trans (exp_le_exp.mpr (show L ≤ B/2 by
      linarith [le_self_pow₀ W.pos (show (3:ℕ) ≠ 0 by decide)])))
    nlinarith
  have edge : 4*(exp H*(4*H/t)) ≤ F*(R/(2000*X)) := by
    refine le_trans ?_ (mul_le_mul fl (div_le_div_of_nonneg_left rp.le
      (by positivity) (mul_le_mul_of_nonneg_left xu (by norm_num))) (by positivity)
      ((exp_pos _).le.trans fl))
    unfold R
    field_simp
    linarith only [bill]
  have main := run_window W S xl (by linarith) jl (by rw [tail]; exact width) room rp
    (by linarith) (le_trans (mul_le_mul_of_nonneg_right
      (by linarith [W.one] : (10000:ℝ) ≤ 100000*H) (exp_pos _).le) tiny)
    (le_trans (mul_le_mul_of_nonneg_right (by linarith : 100000*X ≤ 100000*H)
      (exp_pos _).le) tiny) fl slack big price edge ns ha hd hc hr
  refine le_trans ?_ main
  unfold F
  rw [← div_div,← mul_div_assoc X,le_div_iff₀ (by positivity),mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg ((exp_pos _).le.trans ns) (exp_pos _).le)
  unfold R X
  field_simp
  nlinarith

end Info.Half
end Discard.Hit
