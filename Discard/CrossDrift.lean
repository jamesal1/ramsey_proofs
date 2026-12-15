module

public import Discard.PageTransfer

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

def mass (x : E → ℝ) := ∑ e, x e
def bookSum (A : V → E → ℝ) (β : ℝ) (s : Finset V) (x : E → ℝ) :=
  ∑ v ∈ s, page β (wt (A v) x)
def entropy (x : E → ℝ) := ∑ e, ent (x e)
def risk (A : V → E → ℝ) (β γ B C : ℝ) (s : Finset V) (x : E → ℝ) :=
  bookSum A β s x / B + γ*entropy x - C*mass x

lemma total (cap : ∀ e, ∑ v ∈ s, A v e ≤ B) (xp : ∀ e, 0 ≤ x e) :
    ∑ v ∈ s, wt (A v) x ≤ B*mass x := by
  unfold wt mass; rw [sum_comm,mul_sum]
  exact sum_le_sum fun e _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (cap e) (xp e)

lemma bounded (a : E → ℝ) (au : ∀ e, a e ≤ 1) (xp : ∀ e, 0 < x e) (xu : mass x ≤ 1) :
    wt a x ≤ 1 :=
  le_trans (sum_le_sum fun e _ => mul_le_of_le_one_left (xp e).le (au e)) xu

def slope (A : V → E → ℝ) (s : Finset V) (β : ℝ) (x y : E → ℝ) :=
  ∑ v ∈ s, (1-β*(1+log (wt (A v) x)))*(wt (A v) y-wt (A v) x)

lemma move {w : Finset V} {h : V → ℝ} (sub : w ⊆ s)
    (hn : ∀ v ∈ s, 0 ≤ h v) (hu : ∀ v ∈ s, h v ≤ 1) (hz : ∀ v ∈ w, h v = 0)
    (xp : ∀ e, 0 < x e) (yp : ∀ e, 0 < y e) (xu : mass x ≤ 1) (yu : mass y ≤ 1)
    (an : ∀ v ∈ s, ∀ e, 0 ≤ A v e) (au : ∀ v ∈ s, ∀ e, A v e ≤ 1)
    (cap : ∀ e, ∑ v ∈ s, A v e ≤ 2*B)
    (xw : ∀ v ∈ s, 0 < wt (A v) x) (yw : ∀ v ∈ s, 0 < wt (A v) y)
    (bound : ∀ v ∈ s, -β*log (wt (A v) x) ≤ 1/10)
    (bp : 0 < β) (bu : β ≤ 1/10) (hk : 0 < k) (up : 0 ≤ u)
    (dp : 0 < D) (ud : u ≤ D/k) :
    bookSum A β w y ≤ bookSum A β s x - (∑ v ∈ s, page β (wt (A v) x)*h v)
      + slope A s β x y + 2*(u/(β/16)+u/D)*(∑ v ∈ s, wt (A v) x*h v)
      + 64*(D/k)*B*(∑ e, gap (x e) (y e)) +
      2*rare s (weights A x) (draws A x) k h u := by
  have live : bookSum A β w y ≤ ∑ v ∈ s, (1-h v)*page β (wt (A v) y) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun v hv _ =>
      mul_nonneg (sub_nonneg.mpr (hu v hv)) ((yw v hv).le.trans
        (page_lo bp.le (yw v hv) (bounded _ (au v hv) yp yu)))))
    exact le_of_eq (sum_congr rfl fun v hv => by rw [hz v hv,sub_zero,one_mul])
  have a := sum_le_sum (s:=s) fun v hv =>
    page_step (xw v hv) (yw v hv) (bounded _ (au v hv) xp xu) bp.le bu
      (bound v hv) (hn v hv) (hu v hv)
  have m := transfer_page xp yp an xw hn hk up (by positivity : 0 < β/16) dp ud
  have en : ∑ v ∈ s, energy (A v) x y ≤ 2*B*∑ e, gap (x e) (y e) :=
    total (x:=fun e => gap (x e) (y e)) cap (fun e => nn (xp e) (yp e))
  simp only [sum_add_distrib,← mul_sum] at m
  simp only [sum_add_distrib] at a
  have eq : ∑ v ∈ s, (1-h v)*page β (wt (A v) x) =
      bookSum A β s x - ∑ v ∈ s, page β (wt (A v) x)*h v := by
    rw [bookSum,← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
  rw [eq] at a
  simp only [slope,posLoss, mul_assoc (β/8), mul_assoc (β/16),mul_assoc (2:ℝ),← mul_sum] at a m ⊢
  simp_rw [mul_comm (h _) (wt _ _)] at a
  linarith only [a,m,live,mul_le_mul_of_nonneg_left en (show 0 ≤ D/k by positivity)]

lemma Eadd (p : Law s) (f g : Finset V → ℝ) :
    p.E (fun w => f w + g w) = p.E f + p.E g := map_add p.E f g
lemma Esub (p : Law s) (f g : Finset V → ℝ) :
    p.E (fun w => f w - g w) = p.E f - p.E g := map_sub p.E f g
lemma Emul (p : Law s) (a : ℝ) (f : Finset V → ℝ) :
    p.E (fun w => a * f w) = a * p.E f := map_smul p.E a f
lemma Econst (pn : p.E unit = 1) (a : ℝ) :
    p.E (fun _ => a) = a := by
  rw [show (fun _ : Finset V => a) = a • unit by ext; simp [unit],map_smul,pn,smul_eq_mul,mul_one]

lemma Eslope {Y : Finset V → E → ℝ} (pn : p.E unit = 1)
    (mean : ∀ e, p.E (fun w => Y w e) = x e) :
    p.E (fun w => slope A s β x (Y w)) = 0 := by
  unfold slope
  rw [expect_sum p s (fun v w => (1-β*(1+log (wt (A v) x)))*(wt (A v) (Y w)-wt (A v) x))]
  refine sum_eq_zero fun v _ => ?_
  rw [Emul,Esub,Econst pn]
  have a : p.E (fun w => wt (A v) (Y w)) = wt (A v) x := by
    unfold wt
    rw [expect_sum p univ (fun e w => A v e * Y w e)]
    exact sum_congr rfl fun e _ => by rw [Emul,mean]
  rw [a,sub_self,mul_zero]

lemma Egap {Y : Finset V → E → ℝ} (pn : p.E unit = 1)
    (mean : ∀ e, p.E (fun w => Y w e) = x e) :
    p.E (fun w => ∑ e, gap (x e) (Y w e)) = entropy x - p.E (fun w => entropy (Y w)) := by
  unfold entropy
  rw [expect_sum p univ (fun e w => gap (x e) (Y w e)),
    expect_sum p univ (fun e w => ent (Y w e)),← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold gap; rw [Esub,Esub,Econst pn,Emul,Esub,mean,Econst pn,sub_self,mul_zero,sub_zero]

end Info
end Discard.Hit
