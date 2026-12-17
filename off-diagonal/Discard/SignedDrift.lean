module

public import Discard.SignedTransfer

/-! A centered one-move entropy estimate. Positive label and page weights
use the same smoothing convention as Discard.CrossMarks. -/
@[expose] public section
noncomputable section
open Finset Real Discard.Hit Discard.Hit.Sample Discard.Hit.Info
open scoped Classical

namespace Discard.CenteredHits
set_option maxHeartbeats 2600000
variable {V E : Type} [Fintype E] {s : Finset V} {k : ℕ}
variable {q u β D B : ℝ} {x y : E → ℝ} {A : V → E → ℝ} {h : V → ℝ}

def derivative (β x : ℝ) := 1-β*(1+log x)
def weightsAt (A : V → E → ℝ) (β : ℝ) (x : E → ℝ) (v : V) :=
  derivative β (wt (A v) x) * wt (A v) x

lemma deriv_bound {x : ℝ} (xp : 0 < x) (xu : x ≤ 1) (bp : 0 < β)
    (bu : β ≤ 1/10) (bound : -β*log x ≤ 1/10) :
    0 ≤ derivative β x ∧ derivative β x ≤ 2 := by
  unfold derivative
  constructor <;> nlinarith [log_nonpos xp.le xu]

lemma clip_bound {x y : ℝ} (xp : 0 < x) (yp : 0 < y) :
    |clip x y| ≤ 1 := by
  unfold clip
  have r : 0 ≤ min (y/x) 2 := by positivity
  exact abs_le.mpr ⟨by linarith [min_le_right (y/x) 2],by linarith⟩

lemma clip_tangent {x y f z : ℝ} (xp : 0 < x) (yp : 0 < y)
    (bp : 0 < β) (dn : 0 ≤ derivative β x) (du : derivative β x ≤ 2)
    (fn : 0 ≤ f) (fu : f ≤ 1) (zn : 0 ≤ z) :
    (1-f)*Info.page β y +
      derivative β x*x*((1-f)*(β/32*|clip x y|^2)) ≤
    (1-f)*Info.page β x + (1-q)*(derivative β x*(y-x)) +
      derivative β x*x*(f-q)*(1-y/x+z) + derivative β x*x*(q*z) := by
  have id : Info.page β y = Info.page β x + derivative β x*(y-x) - β*gap x y := by
    unfold Info.page derivative gap
    ring
  have lo := score xp yp
  have tr : 0 ≤ tail x y := le_max_right _ _
  have g : derivative β x*x*|clip x y|^2 ≤ 32*gap x y := by
    rw [sq_abs]
    linarith only [lo,mul_nonneg xp.le tr,mul_le_mul_of_nonneg_right du
      (show 0 ≤ x*clip x y^2 by positivity)]
  have r : x*(1-y/x) = x-y := by field_simp
  rw [id]
  linarith only [mul_le_mul_of_nonneg_left g
      (mul_nonneg (sub_nonneg.mpr fu) bp.le),
    mul_nonneg (mul_nonneg (mul_nonneg dn xp.le) fn) zn,
    congrArg (fun a => derivative β x*(f-q)*a) r]

lemma clipped_mean {a : E → ℝ} (xp : ∀ e, 0 < x e) (yp : ∀ e, 0 < y e)
    (an : ∀ e, 0 ≤ a e) (p : 0 < wt a x) :
    |∑ e, draw a x e*scoreFn x y e| ≤ 1 ∧
    |∑ e, draw a x e*scoreFn x y e| ≤ |clip (wt a x) (wt a y)| + over a x y := by
  have pn (e : E) : 0 ≤ draw a x e := mul_nonneg (inv_nonneg.mpr p.le) (mul_nonneg (an e) (xp e).le)
  have a₁ : |∑ e, draw a x e*scoreFn x y e| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun e _ => ?_) (draw_sum p).le)
    rw [abs_mul,abs_of_nonneg (pn e)]
    exact mul_le_of_le_one_right (pn e) (clip_bound (xp e) (yp e))
  have zn : 0 ≤ over a x y := sum_nonneg fun e _ => mul_nonneg (pn e) (le_max_right _ _)
  refine ⟨a₁,?_⟩
  unfold clip
  rcases le_total (wt a y/wt a x) 2 with l|g
  · rw [min_eq_left l,draw_mean xp p]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg zn])
  rw [min_eq_right g]
  exact a₁.trans (by norm_num; linarith)

theorem signed_move {w : Finset V} (sub : w ⊆ s)
    (hn : ∀ v ∈ s, 0 ≤ h v) (hu : ∀ v ∈ s, h v ≤ 1) (hz : ∀ v ∈ w, h v = 0)
    (xp : ∀ e, 0 < x e) (yp : ∀ e, 0 < y e) (xu : Info.mass x ≤ 1) (yu : Info.mass y ≤ 1)
    (an : ∀ v ∈ s, ∀ e, 0 ≤ A v e) (au : ∀ v ∈ s, ∀ e, A v e ≤ 1)
    (cap : ∀ e, ∑ v ∈ s, A v e ≤ 2*B)
    (xw : ∀ v ∈ s, 0 < wt (A v) x) (yw : ∀ v ∈ s, 0 < wt (A v) y)
    (bound : ∀ v ∈ s, -β*log (wt (A v) x) ≤ 1/10)
    (bp : 0 < β) (bu : β ≤ 1/10) (hk : 0 < k)
    (qn : 0 ≤ q) (qu : q ≤ u) (dp : 0 < D) (qd : q ≤ D) (ud : u+q ≤ D/k) :
    bookSum A β w y ≤ bookSum A β s x -
      (∑ v ∈ s, Info.page β (wt (A v) x)*h v) + (1-q)*Info.slope A s β x y +
      (∑ v ∈ s, weightsAt A β x v*fee q u (β/32) D (h v)) +
      64*(D/k)*B*(∑ e, gap (x e) (y e)) +
      2*rare s (weightsAt A β x) (draws A x) k h u := by
  have dn (v) (hv : v ∈ s) :=
    deriv_bound (xw v hv) (bounded _ (au v hv) xp xu) bp bu (bound v hv)
  have pp (v) (hv : v ∈ s) (e : E) : 0 ≤ draw (A v) x e :=
    mul_nonneg (inv_nonneg.mpr (xw v hv).le) (mul_nonneg (an v hv e) (xp e).le)
  have zn (v) (hv : v ∈ s) : 0 ≤ over (A v) x y :=
    sum_nonneg fun e _ => mul_nonneg (pp v hv e) (le_max_right _ _)
  have wn (v) (hv : v ∈ s) : 0 ≤ weightsAt A β x v :=
    mul_nonneg (dn v hv).1 (xw v hv).le
  have live : bookSum A β w y ≤ ∑ v ∈ s, (1-h v)*Info.page β (wt (A v) y) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun v hv _ =>
      mul_nonneg (sub_nonneg.mpr (hu v hv)) ((yw v hv).le.trans
        (page_lo bp.le (yw v hv) (bounded _ (au v hv) yp yu)))))
    exact le_of_eq (sum_congr rfl fun v hv => by rw [hz v hv,sub_zero,one_mul])
  let Y := fun v => |clip (wt (A v) x) (wt (A v) y)|
  let G := scoreFn x y
  let m := fun v => ∑ e, draw (A v) x e*G e
  have sm := signed_transfer (P:=draws A x) (g:=G) (y:=Y)
    wn pp (fun v hv => draw_sum (xw v hv)) hn hu zn
    (fun e => (le_abs_self _).trans (clip_bound (xp e) (yp e))) qn qu
    (by positivity : 0 < β/32) dp qd hk
    (fun v hv => (clipped_mean xp yp (an v hv) (xw v hv)).1)
    (fun v hv => (clipped_mean xp yp (an v hv) (xw v hv)).2)
  have row (v) (hv : v ∈ s) :
      (1-h v)*Info.page β (wt (A v) y) - weightsAt A β x v*(h v-q)*m v +
        weightsAt A β x v * (fee q u (β/32) D (h v) + (1-h v)*(β/32*Y v^2) +
          u*over (A v) x y + D*((∑ e, draws A x v e*G e^2)/k)) ≤
      Info.page β (wt (A v) x) - Info.page β (wt (A v) x)*h v +
      (1-q)*(derivative β (wt (A v) x)*(wt (A v) y-wt (A v) x)) +
      weightsAt A β x v * fee q u (β/32) D (h v) + 32*(D/k)*energy (A v) x y := by
    have tg := clip_tangent (q:=q) (xw v hv) (yw v hv) bp
      (dn v hv).1 (dn v hv).2 (hn v hv) (hu v hv) (zn v hv)
    have pay := cost xp yp (an v hv) (xw v hv) hk dp ud
    have pos : 0 ≤ wt (A v) x * ((u+q)*over (A v) x y +
        D*((∑ e, draw (A v) x e*scoreFn x y e^2)/k)) := by
      have sum := sum_nonneg (s:=univ) fun e _ =>
        mul_nonneg (pp v hv e) (sq_nonneg (scoreFn x y e))
      have := zn v hv
      have := qn.trans qu
      exact mul_nonneg (xw v hv).le (by positivity)
    unfold m G draws Y weightsAt
    rw [draw_mean xp (xw v hv)]
    linarith only [tg,pay,mul_le_mul_of_nonneg_right (dn v hv).2 pos]
  have t := sum_le_sum row
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at t
  have en : ∑ v ∈ s, energy (A v) x y ≤ 2*B*∑ e, gap (x e) (y e) :=
    Info.total (x:=fun e => gap (x e) (y e)) cap (fun e => Info.nn (xp e) (yp e))
  unfold bookSum Info.slope
  unfold m at t
  unfold draws at t sm ⊢
  unfold derivative at t
  unfold bookSum at live
  linarith only [live,sm,t,mul_le_mul_of_nonneg_left en (by positivity : 0 ≤ D/k)]

end Discard.CenteredHits
