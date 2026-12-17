module

public import Discard.CrossingMove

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

def ent (x : ℝ) := -x*log x
def gap (x y : ℝ) := ent x - (1+log x)*(y-x) - ent y
def clip (x y : ℝ) := 1-min (y/x) 2
def tail (x y : ℝ) := max (y/x-2) 0

variable {x y a h β : ℝ}

lemma hellinger (xp : 0 < x) (yp : 0 < y) :
    (√x-√y)^2 ≤ gap x y := by
  have z := log_le_sub_one_of_pos (show 0 < √x/√y by positivity)
  rw [log_div (by positivity) (by positivity),log_sqrt xp.le,log_sqrt yp.le] at z
  have t := mul_le_mul_of_nonneg_right z yp.le
  rw [sub_mul (√x/√y),show √x/√y*y = √x*√y by
    conv_lhs => rhs; rw [← sq_sqrt yp.le]
    field_simp] at t
  unfold gap ent
  linarith only [t,sq_sqrt xp.le,sq_sqrt yp.le]

lemma nn (xp : 0 < x) (yp : 0 < y) : 0 ≤ gap x y :=
  (sq_nonneg _).trans (hellinger xp yp)

lemma quad (xp : 0 < x) (yp : 0 < y) (le : y ≤ 2*x) :
    (x-y)^2 ≤ 8*x*gap x y := by
  have u : (√x+√y)^2 ≤ 8*x := by
    linarith [sq_nonneg (√x-√y),sq_sqrt xp.le,sq_sqrt yp.le]
  have b : x-y = (√x+√y)*(√x-√y) := by linarith [sq_sqrt xp.le,sq_sqrt yp.le]
  rw [b,mul_pow]
  exact mul_le_mul u (hellinger xp yp) (sq_nonneg _) (by positivity)

lemma score (xp : 0 < x) (yp : 0 < y) :
    x*clip x y^2 + x*tail x y ≤ 16*gap x y := by
  unfold clip tail
  rcases le_total (y/x) 2 with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero,
      show 1-y/x = (x-y)/x by field_simp,div_pow,
      show x*((x-y)^2/x^2) = (x-y)^2/x by field_simp,div_le_iff₀ xp]
    nlinarith only [quad xp yp ((div_le_iff₀ xp).mp h),mul_nonneg xp.le (nn xp yp)]
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),mul_sub x (y/x),mul_div_cancel₀ _ xp.ne']
  have u := (le_div_iff₀ xp).mp h
  have b : √x ≤ 3/4*√y := by
    nlinarith [sqrt_nonneg x,sqrt_nonneg y,sq_sqrt xp.le,sq_sqrt yp.le]
  have q := pow_le_pow_left₀ (show 0 ≤ √y/4 by positivity)
    (show √y/4 ≤ √y-√x by linarith) 2
  linarith only [q,sq_sqrt yp.le,hellinger xp yp,xp]

lemma clip_eq (xp : 0 < x) (y : ℝ) : x*clip x y = x-y+x*tail x y := by
  unfold clip tail
  rcases le_total (y/x) 2 with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]; field_simp; ring
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; field_simp; ring

def page (β x : ℝ) := x+β*ent x

lemma page_lo (bp : 0 ≤ β) (xp : 0 < x) (xu : x ≤ 1) : x ≤ page β x := by
  unfold page ent
  exact le_add_of_nonneg_right (mul_nonneg bp (mul_nonneg_of_nonpos_of_nonpos
    (by linarith) (log_nonpos xp.le xu)))

lemma page_hi (xp : 0 < x) (bound : -β*log x ≤ 1/10) : page β x ≤ 11/10*x := by
  unfold page ent
  linarith only [mul_le_mul_of_nonneg_right bound xp.le]

/-- The hit variable need not be independent of the updated posterior. -/
lemma page_step (xp : 0 < x) (yp : 0 < y) (xu : x ≤ 1)
    (bp : 0 ≤ β) (bu : β ≤ 1/10) (bound : -β*log x ≤ 1/10)
    (hp : 0 ≤ h) (hu : h ≤ 1) :
    (1-h)*page β y + β/8 * x * (max (1-y/x) 0)^2 ≤
    (1-h)*page β x + (1-β*(1+log x))*(y-x) + 2*h*x*max (1-y/x) 0 := by
  have g := nn xp yp
  have e : page β y = page β x + (1-β*(1+log x))*(y-x) - β*gap x y := by
    unfold gap page; ring
  have hl : 0 ≤ 1-β*(1+log x) := by
    nlinarith [log_nonpos xp.le xu]
  have hr : 1-β*(1+log x) ≤ 11/10 := by linarith
  rw [e]
  rcases le_total x y with le|le
  · rw [max_eq_right (sub_nonpos.mpr ((le_div_iff₀ xp).mpr (by linarith)))]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) bp) g,
      mul_nonneg (mul_nonneg hp hl) (sub_nonneg.mpr le)]
  · have z : 1-y/x = (x-y)/x := by field_simp
    rw [z,max_eq_left (div_nonneg (sub_nonneg.mpr le) xp.le)]
    have r : x*((x-y)/x)^2 ≤ 8*gap x y := by
      rw [div_pow,show x*((x-y)^2/x^2) = (x-y)^2/x by field_simp,div_le_iff₀ xp]
      linarith only [quad xp yp (by linarith)]
    have w : x*((x-y)/x)^2 ≤ x-y := by
      rw [div_pow,show x*((x-y)^2/x^2) = (x-y)^2/x by field_simp,div_le_iff₀ xp]
      nlinarith
    rw [mul_assoc (2*h) x, mul_div_cancel₀ _ xp.ne']
    linarith only [mul_le_mul_of_nonneg_left r (mul_nonneg (sub_nonneg.mpr hu) bp),
      mul_le_mul_of_nonneg_left w (mul_nonneg hp bp),
      mul_le_mul_of_nonneg_right hr (mul_nonneg hp (sub_nonneg.mpr le)),
      mul_le_mul_of_nonneg_right bu (mul_nonneg hp (sub_nonneg.mpr le)),
      mul_nonneg hp (sub_nonneg.mpr le)]

end Info
end Discard.Hit
