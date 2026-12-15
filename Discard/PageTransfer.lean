module

public import Discard.CrossEntropy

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

variable {E : Type} [Fintype E] {x y : E → ℝ} {a : E → ℝ}
variable {u b D : ℝ} {k : ℕ}

def wt (a x : E → ℝ) := ∑ e, a e*x e
def draw (a x : E → ℝ) (e : E) := (wt a x)⁻¹*(a e*x e)
def scoreFn (x y : E → ℝ) := fun e => clip (x e) (y e)
def posLoss (a x y : E → ℝ) := max (1-wt a y/wt a x) 0
def over (a x y : E → ℝ) := ∑ e, draw a x e * tail (x e) (y e)
def energy (a x y : E → ℝ) := ∑ e, a e * gap (x e) (y e)

lemma draw_sum (p : 0 < wt a x) : ∑ e, draw a x e = 1 := by
  unfold draw; rw [← mul_sum]; exact inv_mul_cancel₀ p.ne'

lemma draw_mean (xp : ∀ e, 0 < x e) (p : 0 < wt a x) :
    ∑ e, draw a x e * scoreFn x y e = 1-wt a y/wt a x + over a x y := by
  have h (e : E) : draw a x e * scoreFn x y e =
      draw a x e - (wt a x)⁻¹*(a e*y e) + draw a x e * tail (x e) (y e) := by
    unfold scoreFn draw
    linarith only [congrArg (fun q => (wt a x)⁻¹*a e*q) (clip_eq (xp e) (y e))]
  simp only [h,sum_add_distrib,sum_sub_distrib,draw_sum p,← mul_sum]
  rw [inv_mul_eq_div]; rfl

lemma cost (xp : ∀ e, 0 < x e) (yp : ∀ e, 0 < y e)
    (an : ∀ e, 0 ≤ a e) (p : 0 < wt a x)
    (hk : 0 < k) (dp : 0 < D) (ud : u ≤ D/k) :
    wt a x * (u*over a x y +
      D*((∑ e, draw a x e * (scoreFn x y e)^2)/k)) ≤
      16*(D/k)*energy a x y := by
  unfold over energy
  rw [show D*((∑ e, draw a x e * (scoreFn x y e)^2)/k) =
       D/k*(∑ e, draw a x e * (scoreFn x y e)^2) by ring]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have tn : 0 ≤ tail (x e) (y e) := le_max_right _ _
  have f := an e
  have q := xp e
  have eq : wt a x * draw a x e = a e*x e := by unfold draw; field_simp
  have z := mul_le_mul_of_nonneg_left (score q (yp e))
    (show 0 ≤ a e * (D/k) by positivity)
  have r := mul_le_mul_of_nonneg_right ud (show 0 ≤ a e*x e*tail (x e) (y e) by positivity)
  simp only [mul_add]
  rw [mul_left_comm (wt a x) u,mul_left_comm (wt a x) (D/_),
    ← mul_assoc (wt a x),eq,← mul_assoc (wt a x),eq]
  unfold scoreFn
  linarith only [z,r]

variable {A : V → E → ℝ} {h : V → ℝ}
def weights (A : V → E → ℝ) (x : E → ℝ) := fun v => wt (A v) x
def draws (A : V → E → ℝ) (x : E → ℝ) := fun v => draw (A v) x

lemma transfer_page (xp : ∀ e, 0 < x e) (yp : ∀ e, 0 < y e)
    (an : ∀ v ∈ s, ∀ e, 0 ≤ A v e) (p : ∀ v ∈ s, 0 < wt (A v) x)
    (hn : ∀ v ∈ s, 0 ≤ h v)
    (hk : 0 < k) (up : 0 ≤ u) (bp : 0 < b) (dp : 0 < D) (ud : u ≤ D/k) :
    (∑ v ∈ s, wt (A v) x*h v*posLoss (A v) x y) ≤
    (∑ v ∈ s, ((u/b+u/D)*(wt (A v) x*h v) +
      b*wt (A v) x*posLoss (A v) x y^2 + 16*(D/k)*energy (A v) x y)) +
      rare s (weights A x) (draws A x) k h u := by
  have pn (v) (hv : v ∈ s) (e : E) : 0 ≤ draw (A v) x e :=
    mul_nonneg (inv_nonneg.mpr (p v hv).le) (mul_nonneg (an v hv e) (xp e).le)
  have z (v) (hv : v ∈ s) : 0 ≤ over (A v) x y :=
    sum_nonneg fun e _ => mul_nonneg (pn v hv e) (le_max_right _ _)
  have sc (e : E) : scoreFn x y e ≤ 1 := sub_le_self _ (le_min (div_nonneg (yp e).le (xp e).le)
    (by norm_num))
  have t := transfer (w:=weights A x) (P:=draws A x)
    (y:=fun v => posLoss (A v) x y) (z:=fun v => over (A v) x y)
    (fun v hv => (p v hv).le) pn (fun v hv => draw_sum (p v hv))
    hn z sc bp dp up hk (fun v hv => by
      unfold draws; rw [draw_mean xp (p v hv)]
      exact add_le_add (le_max_left _ _) le_rfl)
  refine le_trans ?_ (le_trans t (add_le_add ?_ le_rfl))
  · refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (p v hv).le (hn v hv))
    unfold draws posLoss; rw [draw_mean xp (p v hv)]
    exact max_le_max (le_add_of_nonneg_right (z v hv)) le_rfl
  · refine sum_le_sum fun v hv => ?_
    unfold weights draws
    linarith only [cost xp yp (an v hv) (p v hv) hk dp ud]

end Info
end Discard.Hit
