module

public import Discard.WidePlan

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 1600000

variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j : ℕ} {H L Y : ℝ}

/-- The polynomial range with the logarithmic loss left explicit. -/
def Wide (L : ℝ) (j : ℕ) : Prop := (j:ℝ)^3 * L^4 ≤ exp L

lemma Wide.mono (h : Wide L j) (hi : i ≤ j) : Wide L i :=
  le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hi) 3) (by positivity)) h

/-- The row arithmetic only needs the square range. -/
def RowRoom (L : ℝ) (j : ℕ) : Prop := ((j:ℝ)*L)^2 ≤ exp L

lemma RowRoom.mono (h : RowRoom L j) (lp : 0 ≤ L) (hi : i ≤ j) : RowRoom L i :=
  (pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)*L)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) lp) 2).trans h

lemma Wide.room (h : Wide L j) (lp : 1 ≤ L) : RowRoom L j := by
  rcases Nat.eq_zero_or_pos j with rfl | jp
  · simp [RowRoom, (exp_pos L).le]
  unfold RowRoom
  rw [mul_pow]
  exact le_trans (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast jp : 1 ≤ (j:ℝ))
    (by decide : 2 ≤ 3)) (pow_le_pow_right₀ lp (by decide : 2 ≤ 4))
    (sq_nonneg _) (by positivity)) h

namespace Large
variable (A : Large t L)
include A

lemma wide_logs (hj : 1 ≤ j) (h : Wide L j) :
    5000 ≤ log (j*L) ∧ 3*log (j*L) + log L ≤ L := by
  have jr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have jp : 0 < (j:ℝ) := by linarith
  have lp := A.lp
  have b := log_le_log (show 0 < (j:ℝ)^3 * L^4 by positivity) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp] at b
  norm_num at b
  rw [log_mul jp.ne' lp.ne']
  constructor <;> linarith [log_nonneg jr,A.big]

lemma room_logs (hj : 1 ≤ j) (h : RowRoom L j) :
    5000 ≤ log (j*L) ∧ 2*log (j*L) ≤ L := by
  have jr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have lp := A.lp
  have p := lp.trans_le (le_mul_of_one_le_left lp.le jr)
  have b := log_le_log (pow_pos p 2) h
  rw [log_pow,log_exp] at b
  exact ⟨A.big.trans (log_le_log lp (le_mul_of_one_le_left lp.le jr)),by simpa using b⟩

lemma room_weights (hj : 1 ≤ j) (h : RowRoom L j) :
    1 ≤ weight L j ∧ weight L j ≤ j*L := by
  obtain ⟨l,u⟩ := A.room_logs hj h
  have jr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have jp : 0 < (j:ℝ) := by linarith
  have lp := A.lp
  unfold weight
  refine ⟨?_,by nlinarith⟩
  rcases le_total (j:ℝ) 6 with r|r
  · have c : log (j*L) ≤ log L+5 := by
      rw [log_mul jp.ne' lp.ne']; linarith [log_le_sub_one_of_pos jp]
    nlinarith [A.big,A.wide]
  · nlinarith [A.big,mul_le_mul_of_nonneg_left u jp.le]

/-- The logarithmic savings from retaining distinct row sizes.
The shift by one makes the lower bound advance uniformly from row zero. -/
lemma room_sizes (h : RowRoom L j) :
    0 < size t L j ∧
    ((j:ℝ)+1)*L - ((j:ℝ)+1)*log (((j:ℝ)+1)*L) + (j:ℝ) ≤ log (size t L j) ∧
    log (size t L j) ≤ ((j:ℝ)+1)*L := by
  induction j with
  | zero =>
    rw [size,← A.eq,log_exp]; simp [exp_pos,show 0 ≤ log L by linarith [A.big]]
  | succ i ih =>
    obtain ⟨ip,lb,ub⟩ := ih (h.mono A.lp.le (by omega))
    obtain ⟨wl,wu⟩ := A.room_weights (by omega) h
    have wp : 0 < weight L (i+1) := by linarith
    have tp := A.tp
    have lp := A.lp
    have s := log_le_log wp wu
    have low := log_nonneg wl
    rw [size]
    refine ⟨by positivity,?_⟩
    rw [log_div (by positivity) wp.ne',log_mul tp.ne' ip.ne',
      show log t=L by rw [← A.eq,log_exp]]
    have g : 1 ≤ ((i:ℝ)+1+1) *
        (log (((i:ℝ)+1+1)*L) - log (((i:ℝ)+1)*L)) := by
      let x := (i:ℝ)+1
      have xp : 0 < x := by unfold x; positivity
      have z := log_le_sub_one_of_pos (show 0 < (x*L)/((x+1)*L) by positivity)
      rw [log_div (by positivity) (by positivity),
        show x*L/((x+1)*L) - 1 = -(1/(x+1)) by field_simp; ring] at z
      have v : 1 ≤ (x+1)*(1/(x+1)) := by field_simp; exact le_rfl
      exact v.trans (mul_le_mul_of_nonneg_left (by linarith only [z]) (by positivity))
    push_cast at s ⊢
    constructor <;> linarith only [g,s,lb,ub,low]

lemma wide_weights (hj : 1 ≤ j) (h : Wide L j) :
    1 ≤ weight L j ∧ weight L j ≤ j*L :=
  A.room_weights hj (h.room A.pos)

lemma wide_sizes (h : Wide L j) :
    0 < size t L j ∧
    ((j:ℝ)+1)*L - ((j:ℝ)+1)*log (((j:ℝ)+1)*L) + (j:ℝ) ≤ log (size t L j) ∧
    log (size t L j) ≤ ((j:ℝ)+1)*L :=
  A.room_sizes (h.room A.pos)

/-- Beyond the old range the row index is large enough to absorb L². -/
lemma large_index (h : ¬ InRange L j) : 100*L^2 ≤ (j:ℝ) := by
  by_contra! hlt
  have lp := A.lp
  apply h
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le 20).trans
  rw [← log_le_iff_le_exp (by positivity),log_pow,
    log_mul (by norm_num) (by positivity),log_pow]
  norm_num
  linarith [A.wide,A.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

end Large

end Discard.Hit
