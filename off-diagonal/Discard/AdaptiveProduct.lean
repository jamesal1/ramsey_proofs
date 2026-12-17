module

public import Discard.AdaptiveBound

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

variable (A : Large t L) (M₀ : HalfRange (exp (-100)) L m)
include A M₀

/-- Two lower estimates on the log height. The first retains the initial
log factor at small indices. The second earns a full unit per row. -/
lemma lower (im : i ≤ m) :
    ((i:ℝ)+1)*L - i*log (((i:ℝ)+1)*L) ≤ height t L i ∧
    ((i:ℝ)+1)*L - ((i:ℝ)+1)*log (((i:ℝ)+1)*L) + i ≤ height t L i := by
  have lp := A.lp
  induction i with
  | zero => simp [height,log_nonneg A.pos]
  | succ i ih =>
    obtain ⟨b,c⟩ := ih (by omega)
    have W := window A M₀ (show i < m from im)
    obtain ⟨d,e,_⟩ := divisor_ok W
    have z := log_le_log (lt_of_lt_of_le zero_lt_one d)
      (e.trans (sizes A M₀ (show i ≤ m by omega)).2)
    let x := (i:ℝ)+1
    have xp : 0 < x := by unfold x; positivity
    have g : 1 ≤ (x+1)*(log ((x+1)*L)-log (x*L)) := by
      have u := log_le_sub_one_of_pos (show 0 < x*L/((x+1)*L) by positivity)
      rw [log_div (by positivity) (by positivity),
        show x*L/((x+1)*L) - 1 = -(1/(x+1)) by field_simp; ring] at u
      have v : 1 ≤ (x+1)*(1/(x+1)) := by field_simp; exact le_rfl
      exact v.trans (mul_le_mul_of_nonneg_left (by linarith only [u]) (by positivity))
    have a := mul_le_mul_of_nonneg_left (log_le_log (show 0 < x*L by positivity)
      (show x*L ≤ (x+1)*L by linarith)) xp.le
    unfold x at a g
    rw [height,Nat.cast_succ]
    constructor <;> linarith only [a,b,c,z,g]

lemma wins (im : i < m) :
    divisor L i ≤ height t L i - lossAt t L (height t L i) := by
  have lp := A.lp
  have tp := A.tp
  have W := window A M₀ im
  have hp := W.hp
  have ht := W.tall
  have h := (M₀.room A (exp_le_one_iff.mpr (by norm_num))).mono lp.le
    (show i+1 ≤ m from im)
  obtain ⟨g,gu⟩ := A.room_logs (by omega) h
  push_cast at g gu
  obtain ⟨b,c⟩ := lower A M₀ im.le
  have hi := (sizes A M₀ im.le).2
  have u := log_le_log hp hi
  by_cases early : (i:ℝ)+1 ≤ 100*L^2
  · have s1 : saving L (i+1) = 0 := by
      unfold saving; rw [max_eq_right (by push_cast; linarith),mul_zero,zero_div]
    have s0 : saving L i = 0 := by
      unfold saving; rw [max_eq_right (by linarith),mul_zero,zero_div]
    have small : 12*log (height t L i) ≤ L := by
      have k := log_le_log hp (hi.trans (mul_le_mul_of_nonneg_right early lp.le))
      rw [log_mul (by positivity) lp.ne',log_mul (by norm_num) (by positivity),log_pow] at k
      norm_num at k
      linarith [A.wide,A.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
    rw [divisor,s1,s0,sub_zero,exp_zero,mul_one,weight,Nat.cast_succ]
    unfold lossAt
    split_ifs <;> linarith
  have du := (room_divisor A h).2
  unfold weight at du
  push_cast at du
  have p : 102400*L ≤ ((i:ℝ)+1)/8 := by
    nlinarith [A.big,A.wide,show 10000 ≤ L by linarith [A.big,A.wide]]
  have q : 640000*(height t L i)^3/t ≤ ((i:ℝ)+1)/8 := by
    have y := W.weak
    rw [W.eq] at y
    have a : 5120000*(height t L i)^2*L ≤ t := by
      linarith only [y,mul_le_mul_of_nonneg_left
        (le_self_pow₀ A.pos (show (2:ℕ) ≠ 0 by decide)) (sq_nonneg (height t L i)),
        mul_nonneg (sq_nonneg (height t L i)) lp.le]
    rw [div_le_iff₀ tp]
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ (i:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right hi (sq_nonneg (height t L i))]
  have l : lossAt t L (height t L i) ≤ ((i:ℝ)+1)/8 := by
    unfold lossAt
    split_ifs <;> first | exact max_le p q | linarith
  linarith

/-- Domination before rounding, over the entire range of the old product. -/
theorem product (im : i ≤ m) :
    exp (height t L i) ≤ reduced t L i := by
  induction i with
  | zero =>
    rw [height,A.eq,reduced,size,saving,Nat.cast_zero,max_eq_right (by nlinarith)]
    simp
  | succ i ih =>
    have h := (M₀.room A (exp_le_one_iff.mpr (by norm_num))).mono A.lp.le im
    rw [ratio A M₀ (show i < m from im),reduced_step,mul_comm (exp _)]
    apply le_trans (div_le_div_of_nonneg_left (by positivity) (room_divisor A h).1
      (wins A M₀ im))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ih (by omega)) A.tp.le) (room_divisor A h).1.le

/-- The first three divisors recover the sharper five-clique estimate. -/
theorem five (h3 : 3 ≤ m) :
    exp (height t L 3) ≤ (t:ℝ)*((t:ℝ)*((t:ℝ)*t/D₁ L)/D₂ L)/D₃ L := by
  have lp := A.lp
  have tp := A.tp
  have big := A.big
  have wide := A.wide
  have p1 : 1 ≤ D₁ L := by unfold D₁; linarith
  have dp : 0 < D₁ L := by linarith
  have p2 : 1 ≤ D₂ L := by unfold D₂; linarith
  have p3 : 1 ≤ D₃ L := by unfold D₃; linarith
  let U := (t:ℝ)*t/D₁ L
  have v0 : log (3*L) ≤ log L+2 := by
    rw [log_mul (by norm_num) lp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have e1 : exp (height t L 1) = U := by
    rw [ratio A M₀ (show 0 < m by omega),height,A.eq]
    simp [lossAt,U,D₁]
  have d2 : D₂ L ≤ height t L 1-lossAt t L (height t L 1) := by
    have x1 : height t L 1 = L+L-log (D₁ L) := by simp [height,lossAt,D₁]
    have u := log_le_log dp (show D₁ L ≤ L by unfold D₁; linarith)
    have v : log (height t L 1) ≤ log (D₁ L) + 2 := by
      have w : height t L 1 ≤ 3*D₁ L := by
        linarith [log_nonneg p1,show 3*D₁ L ≥ 2*L by unfold D₁; linarith]
      apply le_trans (log_le_log (by linarith : 0 < height t L 1) w)
      rw [log_mul (by norm_num) dp.ne']
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    rw [lossAt,ite_eq_right (show height t L 1 ≠ L by linarith),
      ite_eq_left (by linarith : 12*log (height t L 1) ≤ L),
      ite_eq_left (by linarith : height t L 1 + log (height t L 1) ≤ 2*L+2)]
    unfold D₂
    linarith
  have e2 : exp (height t L 2) ≤ (t:ℝ)*U/D₂ L := by
    rw [ratio A M₀ (show 1 < m by omega),e1,mul_comm U]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) d2
  have d3 : D₃ L ≤ height t L 2-lossAt t L (height t L 2) := by
    have b := (lower A M₀ (show 2 ≤ m by omega)).1
    have hi := (sizes A M₀ (show 2 ≤ m by omega)).2
    norm_num at b hi
    have lg := (log_le_log (by linarith : 0 < height t L 2) hi).trans v0
    rw [lossAt,ite_eq_right (show height t L 2 ≠ L by linarith),
      ite_eq_left (by linarith : 12*log (height t L 2) ≤ L)]
    unfold D₃
    split_ifs <;> linarith
  rw [ratio A M₀ (show 2 < m by omega),mul_comm (exp _)]
  exact (div_le_div_of_nonneg_left (by positivity) (by linarith) d3).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e2 tp.le) (by linarith))

end Discard.Hit.Adaptive
