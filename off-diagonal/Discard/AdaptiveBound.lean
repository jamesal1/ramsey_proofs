module

public import Discard.AdaptiveRows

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

/-- Logarithmic error through row j with the final row fixed at m. -/
def error (t : ℕ) (L : ℝ) (m j : ℕ) :=
  9830400*log (((m:ℝ)+1)*L)/L * log ((j:ℝ)+1) +
  j*(1280000*((m:ℝ)*L)^2/t)

lemma log_gap {a x : ℝ} (ha : 1 ≤ a) (ax : a ≤ x) :
    log x-log a ≤ x-a := by
  have ap : 0 < a := by linarith
  have xp := ap.trans_le ax
  have h := log_le_sub_one_of_pos (div_pos xp ap)
  rw [log_div xp.ne' ap.ne'] at h
  apply h.trans
  rw [sub_le_iff_le_add,div_le_iff₀ ap]
  nlinarith

lemma relative_cost (W : Window t L H) :
    log H-log (H-lossAt t L H) ≤ 2*lossAt t L H/H := by
  have hp := W.hp
  have tp := W.tp
  obtain ⟨n,le,_⟩ := loss_bounds W
  have dp : 0 < H-lossAt t L H := by linarith
  have h := log_le_sub_one_of_pos (div_pos hp dp)
  rw [log_div hp.ne' dp.ne'] at h
  apply h.trans
  rw [sub_le_iff_le_add,div_le_iff₀ dp]
  field_simp
  nlinarith

lemma cost (W : Window t L H) :
    log H-log (H-lossAt t L H) ≤ 2457600*log H/H+1280000*H^2/t := by
  have hp := W.hp
  have tp := W.tp
  have up := (loss_bounds W).2.2
  apply (relative_cost W).trans
  field_simp at up ⊢
  linarith only [up]

lemma log_step (x : ℝ) (xp : 1 ≤ x) :
    1/x ≤ 2*(log (x+1)-log x) := by
  have p : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div p.ne' (by positivity)] at h
  apply le_trans (b:=2*(1-x/(x+1)))
  · field_simp
    linarith
  linarith

variable (A : Large t L) (M₀ : HalfRange (exp (-100)) L m)
include A M₀

lemma price_step (jm : j < m) :
    let H := height t L j
    log H-log (H-lossAt t L H) ≤ error t L m (j+1) - error t L m j := by
  intro H
  have W := window A M₀ jm
  have hp : 0 < H := W.hp
  have lp := A.lp
  have tp := A.tp
  have jr : (j:ℝ)+1 ≤ m := by exact_mod_cast jm
  obtain ⟨lo,hi⟩ := sizes A M₀ jm.le
  have lower : ((j:ℝ)+1)*L/2 ≤ H := by unfold H; linarith
  have upper : H ≤ m*L := hi.trans (mul_le_mul_of_nonneg_right jr lp.le)
  have lg := log_le_log hp (upper.trans (show (m:ℝ)*L ≤ (m+1)*L by linarith))
  have gm := (log_nonneg W.one).trans lg
  have part : 2457600*log H/H ≤ 9830400*log (((m:ℝ)+1)*L)/L *
      (log ((j:ℝ)+1+1)-log ((j:ℝ)+1)) := by
    apply le_trans (b:=2457600*log (((m:ℝ)+1)*L)/(((j:ℝ)+1)*L/2))
    · apply le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left lg (by norm_num : (0:ℝ) ≤ 2457600)) hp.le)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) lower
    have b := mul_le_mul_of_nonneg_left (log_step ((j:ℝ)+1) (by simp))
      (show 0 ≤ 4915200*log (((m:ℝ)+1)*L)/L by positivity)
    convert b using 1 <;> field_simp <;> ring
  have second := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le upper 2)
      (by norm_num : (0:ℝ) ≤ 1280000)) tp.le
  apply (cost W).trans
  unfold error
  rw [Nat.cast_succ]
  change 2457600*log H/H + 1280000*H^2/t ≤ _
  linarith only [part,second]

theorem compare (jm : j ≤ m) :
    L ≤ ideal L j ∧ ideal L j ≤ height t L j ∧
    height t L j ≤ ideal L j + error t L m j := by
  induction j with
  | zero => simp [ideal,height,error]
  | succ j ih =>
    obtain ⟨l,u,v⟩ := ih (by omega)
    have W := window A M₀ (show j < m from jm)
    have ip := A.lp.trans_le l
    have lg := log_le_log ip u
    have d := divisor_ok W
    have p := log_le_log (show 0 < height t L j-lossAt t L (height t L j) by linarith [d.1]) d.2.1
    have r := price_step A M₀ (show j < m from jm)
    dsimp only at r
    rw [ideal,height]
    refine ⟨by linarith [W.hu,A.lp],?_,by linarith⟩
    linarith [log_gap (A.pos.trans l) u]

/-- A loss below the constant allowance can be absorbed in it.
Only a larger loss needs a new contribution to the error. -/
theorem capped (jm : j ≤ m) :
    height t L j ≤ ideal L j + pad (102400*L) (1280000*((m:ℝ)*L)^2/t) j := by
  have lp := A.lp
  have tp := A.tp
  have pos : 0 ≤ 1280000*((m:ℝ)*L)^2/t := by positivity
  induction j with
  | zero => simp [ideal,height,pad,lp.le]
  | succ j ih =>
    have W := window A M₀ (show j < m from jm)
    have hp := W.hp
    have u := ih (by omega)
    obtain ⟨lo,hi,_⟩ := compare A M₀ (show j ≤ m by omega)
    have d := (divisor_ok W).1
    have ip := lp.trans_le lo
    unfold pad at u ⊢
    rw [height,ideal,Nat.cast_succ]
    by_cases small : lossAt t L (height t L j) ≤ 102400*L
    · rcases le_total (ideal L j) (height t L j-lossAt t L (height t L j)) with a|a
      · linarith only [u,log_le_log ip a,pos]
      · linarith only [log_gap d a,small,pos,mul_nonneg (Nat.cast_nonneg j) pos]
    have big : ¬12*log (height t L j) ≤ L := by
      intro h
      unfold lossAt at small
      split_ifs at small <;> linarith [A.big,A.wide]
    have e := large_loss W big
    rw [e] at small
    rw [max_eq_right (by exact le_of_lt (lt_of_not_ge fun z =>
      small (max_le le_rfl z)))] at e
    have p := relative_cost W
    have jr : (j:ℝ)+1 ≤ m := by exact_mod_cast jm
    have upper := (sizes A M₀ (show j ≤ m by omega)).2.trans
      (mul_le_mul_of_nonneg_right jr lp.le)
    have v : 2*lossAt t L (height t L j)/height t L j ≤ 1280000*((m:ℝ)*L)^2/t := by
      rw [e,show 2*(640000*(height t L j)^3/t)/height t L j =
        1280000*(height t L j)^2/t by field_simp; ring]
      gcongr
    linarith only [u,log_le_log ip hi,p,v]

end Discard.Hit.Adaptive

namespace Discard
open Hit

/-- One recurrence, from the triangle-free base to the full half range. -/
theorem ramsey_adaptive {t m : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (m:ℝ)^2*(log t)^5*log (log t) ≤ exp (-100)*t) :
    let L := log (t:ℝ)
    let x := Hit.Adaptive.height t L m
    let n := ⌈exp x⌉₊
    Forces (m+2) t n ∧ ramsey (m+2) t ≤ n ∧
    ideal L m ≤ x ∧ x ≤ ideal L m + min (Hit.Adaptive.error t L m m)
      (pad (102400*L) (1280000*((m:ℝ)*L)^2/t) m) := by
  have A := big_input ht
  have h : HalfRange (exp (-100)) (log t) m := by unfold HalfRange; rw [A.eq]; exact hm
  have B : Bound (m+2) t (exp (Adaptive.height t (log t) m)) := by
    intro V G s
    exact Adaptive.transfer A h le_rfl G s
  obtain ⟨_,lo,hi⟩ := Adaptive.compare A h le_rfl
  refine ⟨B.force.1,B.force.2,lo,?_⟩
  exact sub_le_iff_le_add'.mp (le_min (sub_le_iff_le_add'.mpr hi)
    (sub_le_iff_le_add'.mpr (Adaptive.capped A h le_rfl)))

end Discard
