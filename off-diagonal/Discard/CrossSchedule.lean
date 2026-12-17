module

public import Discard.CrossNumbers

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

def cost (H J z : ℝ) := 13/10 + (log H-log (H-z))/(100*J)
def samples (H L z : ℝ) := ⌈(H-z)/(100*L^2)⌉₊

namespace Window
variable (W : Window t L H)
include W

variable {J X R F K : ℝ}

omit W in
lemma cost_size (jp : 0 < J) (left : 0 < H-X)
    (width : log H-log (H-X) ≤ 20*J) (hz : 0 ≤ z) (zx : z ≤ X) :
    13/10 ≤ cost H J z ∧ cost H J z ≤ 3/2 := by
  have p := left
  have u := log_le_log p (sub_le_sub_left zx H)
  unfold cost
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr
      (log_le_log (by linarith) (by linarith))) (by positivity))
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith

lemma hit_rate (jl : log L ≤ J) (room : H^2*L^3*J ≤ exp (-100)*exp (L-D)) :
    4*exp (log H+10-(L-D)) ≤ 1/(12800*H*L) := by
  have hp := W.hp
  have lp := W.lp
  rw [exp_sub,exp_add,exp_log hp,le_div_iff₀ (by positivity)]
  have b := power_at room
  have jp : 0 < J := by linarith [W.big]
  field_simp
  have h : L ≤ L^3 * J := (le_self_pow₀ W.pos (by decide : 3 ≠ 0)).trans
    (le_mul_of_one_le_right (by positivity) (by linarith [W.big]))
  linarith only [b,mul_le_mul_of_nonneg_left h (show 0 ≤ 10^12*exp 10*H^2 by positivity),
    show 0 ≤ exp 10*H^2*L by positivity]

lemma cost_incr (jp : 0 < J) (room : H^2*L^3*J ≤ exp (-100)*exp (L-D))
    (hz : 0 ≤ z) (hd : 0 < d) (zx : z+d < H) :
    8*d*(4*exp (log H+10-(L-D))/(1/(100*L^2)/16) +
      4*exp (log H+10-(L-D))/((samples H L z:ℝ)/(12800*H*L))) ≤
      cost H J (z+d) - cost H J z := by
  have hp := W.hp
  have lp := W.lp
  have pp : 0 < H-(z+d) := by linarith
  have yp : 0 < H-z := by linarith
  have low : (H-z)/(100*L^2) ≤ (samples H L z:ℝ) := Nat.le_ceil _
  have h : d/(H-z) ≤ log (H-z)-log (H-(z+d)) := by
    have t := log_le_sub_one_of_pos (show 0 < (H-(z+d))/(H-z) by positivity)
    rw [log_div pp.ne' yp.ne',show (H-(z+d))/(H-z)-1 = -(d/(H-z)) by field_simp; ring] at t
    linarith
  apply le_trans (b:=d/(H-z)/(100*J))
  · apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_left (by positivity)
        (show 0 < ((H-z)/(100*L^2))/(12800*H*L) by positivity)
        (div_le_div_of_nonneg_right low (by positivity)))) (by positivity))
    rw [exp_sub,exp_add,exp_log hp]
    field_simp
    have b := mul_le_mul_of_nonneg_left
      (show L^2*(H-z) ≤ H*L^3 by nlinarith only [mul_nonneg (sq_nonneg L) hz,
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ W.pos (by decide : 2 ≤ 3)) hp.le])
      (show 0 ≤ exp 10*H*J by positivity)
    linarith only [power_at room,b,show 0 ≤ exp 10 * H^2 * L^3 * J by positivity]
  · unfold cost
    linarith only [div_le_div_of_nonneg_right h (show 0 ≤ 100*J by positivity),
      show (log (H-z)-log (H-(z+d)))/(100*J) =
        (log H-log (H-(z+d)))/(100*J)-(log H-log (H-z))/(100*J) by ring]

lemma atoms (S : RankScale L K D) (a : 50*K^2*L ≤ H-z) (bl : exp (H-2*K*L) ≤ B) :
    exp (10*K*L)^samples H L z ≤
      exp (-(30*K^2*L))*(B*exp (-z)*exp (-3*L)) := by
  have lp := W.lp
  have hp := W.hp
  have pk : 0 < K := by linarith [S.lo]
  have x : 0 < H-z := lt_of_lt_of_le (by positivity) a
  have b := Nat.ceil_lt_add_one (show 0 ≤ (H-z)/(100*L^2) by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at b
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bl (exp_pos _).le) (exp_pos _).le) (exp_pos _).le)
  unfold samples
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  have ck := mul_le_mul_of_nonneg_right S.hi lp.le
  have k₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ (show 1 ≤ K by linarith [S.lo])
    (show (2:ℕ) ≠ 0 by decide)) lp.le
  linarith only [a,b,lp,k₁,mul_le_mul_of_nonneg_left (show K*L ≤ L^2 by linarith)
    (sub_nonneg.mpr (show (1:ℝ) ≤ ⌈(H-z)/(100*L^2)⌉₊ by
      exact_mod_cast (Nat.ceil_pos.mpr (show 0 < (H-z)/(100*L^2) by positivity)))),
    mul_le_mul_of_nonneg_right (show 1 ≤ K by linarith [S.lo]) lp.le]

lemma clique_price (pk : 0 < K) (rp : 0 < R) (fl : exp H ≤ F) (f : 4 ≤ R*exp L)
    (ql : F*exp (-z)*R ≤ q) :
    4*(exp H*(4*H/t)^(⌈K⌉₊-1))*exp (-z) ≤
      q*exp (L + ((⌈K⌉₊:ℝ)-1)*(log H+2-L)) := by
  have lp := W.lp
  have hp := W.hp
  have a : (4:ℝ) ≤ exp 2 := by
    have l := add_one_le_exp (1:ℝ)
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]; nlinarith
  have c : 4*H/t ≤ exp (log H+2-L) := by
    rw [exp_sub,exp_add,exp_log hp,W.eq,mul_comm H]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a hp.le) W.tp.le
  have m := le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    fl (exp_pos (-z)).le) (by positivity : 0 ≤ R)) ql
  rw [exp_add L,show (⌈K⌉₊:ℝ)-1 = ↑(⌈K⌉₊-1:ℕ) by rw [Nat.cast_sub (Nat.ceil_pos.mpr pk),Nat.cast_one],exp_nat_mul]
  have j := mul_le_mul_of_nonneg_right f (mul_pos (exp_pos H) (exp_pos (-z))).le
  have b : 4*(exp H*exp (-z)) ≤ q*exp L := by
    linarith only [j,mul_le_mul_of_nonneg_right m (exp_pos L).le]
  convert mul_le_mul b (pow_le_pow_left₀ ((exp_pos _).le.trans W.factor.1) c (⌈K⌉₊-1))
    (by positivity) (by linarith [exp_pos H,exp_pos (-z),mul_pos (exp_pos H) (exp_pos (-z))]) using 1 <;>
    ring

end Window

end Half
end Info
end Discard.Hit
