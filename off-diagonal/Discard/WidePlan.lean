module

public import Discard.HitProduct

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 1600000

variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j : ℕ} {H L Y : ℝ}

/-- Large rows use a reserve of order 1/L even when H greatly exceeds L.
The terminal allowance L² pays for ceil L hits on the entire moving interval. -/
def widePlan (A : Large t L) (large : 10*L^2 ≤ H)
    (range : 3*log H + log L ≤ L+5) : Plan := by
  have big := A.big
  have wide := A.wide
  have lp := A.lp
  have l1 : 1 ≤ 10*L := by linarith
  have hh : 10*L + 1/(10*L) ≤ H := by
    nlinarith [div_le_self (by norm_num : (0:ℝ) ≤ 1) l1,A.pos]
  have hp : 0 < H := by linarith [one_div_pos.mpr (by positivity : 0 < 10*L)]
  have low : log L ≤ log H := log_le_log lp (by nlinarith [A.pos])
  have gup : log (10*L+1/(10*L)) ≤ log L + 12 := by
    rw [log_le_iff_le_exp (by positivity),exp_add,exp_log lp]
    nlinarith [add_one_le_exp (12:ℝ),div_le_self (by norm_num : (0:ℝ) ≤ 1) l1]
  have hbig := big.trans low
  have b : (⌈L⌉₊:ℝ) ≤ 2*L := by linarith [(Nat.ceil_lt_add_one lp.le).le,A.pos]
  have jp : 0 < (⌈L⌉₊:ℝ) := lp.trans_le (Nat.le_ceil _)
  have jl : log (⌈L⌉₊:ℝ) ≤ log L+1 := by
    apply (log_le_log jp b).trans
    rw [log_mul (by norm_num) lp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have floor : (⌈L⌉₊:ℝ)*(log H+log (⌈L⌉₊:ℝ)+18)+L ≤ L+L^2+80 := by
    have c : log H+log (⌈L⌉₊:ℝ)+18 ≤ L/2 := by linarith
    linarith [mul_le_mul_of_nonneg_left c jp.le,mul_le_mul_of_nonneg_right b lp.le]
  refine {
    H := H, h := log H, L := L, A := L, ap := lp.le, D := L, u := L^2
    g := log (10*L+1/(10*L))
    hits := ⌈L⌉₊
    power := ⌈exp (log H+6)⌉₊
    big := hbig
    scale := exp_log hp
    span := by simpa [exp_log hp] using large_exp hbig
    small := by linarith
    dl := le_rfl
    ds := by linarith
    gp := log_nonneg (by linarith [one_div_pos.mpr (by positivity : 0 < 10*L)])
    gh := log_le_log (by positivity) hh
    jp := Nat.ceil_pos.mpr lp
    high := by nlinarith [A.pos]
    lo := sq_nonneg _
    hi := large
    floor := Or.inl (by linarith)
    edge := Or.inr ⟨?_,floor⟩
    rlo := Nat.le_ceil _
    rhi := ?_ }
  · have c : 2 ≤ L-3*log H-log (10*L+1/(10*L))/2-140 := by linarith
    exact le_trans (by linarith : L+20 ≤ L*2)
      (mul_le_mul (Nat.le_ceil L) c (by norm_num) (by positivity))
  · apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    have a := exp_inc (a:=log H+6) (b:=log H+7)
    linarith [one_le_exp_iff.mpr (by linarith : 0 ≤ log H+6)]

/-- Higher-row independence estimate in logarithmic coordinates. -/
theorem wide_estimate (A : Large t L) (large : 10*L^2 ≤ Y)
    (range : 3*log Y + log L ≤ L)
    (ha : α G s ≤ exp L) (hd : M G s ≤ N s*exp Y)
    (hc : Cap G s (exp (Y+log Y-L))) :
    (Y-Y/(10*L)-2*L^2)*(N s/exp Y) ≤ α G s := by
  have big := A.big
  have wide := A.wide
  have lp := A.lp
  have Y1 : 10*L ≤ Y := by nlinarith [A.pos]
  have yp : 0 < Y := by linarith
  have l1 : 1 ≤ 10*L := by linarith
  let d := 1/(10*L)
  have dp : 0 < d := by unfold d; positivity
  have ds : d ≤ 1 := div_le_self zero_le_one l1
  let H := Y+d
  have he : Y ≤ H := by unfold H; linarith
  have hp := yp.trans_le he
  have lo := log_le_log yp he
  have up : log H ≤ log Y+1 := by
    rw [log_le_iff_le_exp hp,exp_add,exp_log yp]
    unfold H; nlinarith [add_one_le_exp (1:ℝ)]
  let P := widePlan (H:=H) A (large.trans he) (by linarith)
  have ns : 0 ≤ N s := by unfold N; positivity
  rcases ns.eq_or_lt with hz|n
  · rw [← hz,zero_div,mul_zero]; exact apos _ _
  have frame : Frame G s P := by
    refine ⟨n,?_,fun _ => ha,?_,?_⟩
    · apply (order n (by linarith) (by linarith) hd ha).trans
      change _ ≤ exp (2*H)
      rw [exp_le_exp]
      unfold H d; linarith [one_div_le_one_div_of_le (by positivity) Y1]
    · intro i h j k e
      apply (hc i h j k e).trans
      change _ ≤ exp (H+log H-L)
      rw [exp_le_exp]; linarith
    · apply hd.trans
      change N s * exp Y ≤ N s * exp (Y+d) * (1-exp (-log (10*L+d)-2))
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ n.le
      have pad := padding l1
      rw [exp_add,mul_assoc] at pad
      rw [exp_add,mul_assoc]
      exact le_mul_of_one_le_right (exp_pos _).le
        (le_of_mul_le_mul_left (by simpa only [mul_one] using pad) (exp_pos (10*L)))
  apply le_trans _ (run frame)
  change _ ≤ (H-L^2-3*log H-1000)*(N s/exp H)
  have b : Y-Y/(10*L)-2*L^2 ≤ (H-L^2-3*log H-1000)*exp (-d) := by
    have hl := log_le_log lp (by linarith : L ≤ Y)
    have e : 0 ≤ H-L^2-3*log H-1000 := by nlinarith
    have f : H-L^2-3*log H-1000 ≤ Y := by unfold H; nlinarith
    rw [show Y/(10*L)=Y*d by unfold d; ring]
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-d)) e,
      mul_le_mul_of_nonneg_right f dp.le,
      show Y-2*L^2 ≤ H-L^2-3*log H-1000 by nlinarith]
  apply (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ N s/exp Y)).trans
  unfold H
  rw [exp_add,exp_neg]
  exact le_of_eq (by ring)

end Discard.Hit
