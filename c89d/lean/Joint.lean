module
public import Witness
public import Mathlib.Logic.Equiv.Sum

/- An orbit lemma for the simultaneous report average. The outer
labels and sentinel flags are fixed throughout this calculation. -/
@[expose] public noncomputable section
open scoped Classical
namespace Comparison.Joint
open Finset
variable {I A B : Type} [Fintype I]

def hist (f : I → A) (a : A) := Fintype.card {x // f x = a}

theorem match_rows {f g : I → A} (h : hist f = hist g) :
    ∃ p : Equiv.Perm I, ∀ i, g (p i) = f i := by
  let e (a : A) : {x // f x = a} ≃ {x // g x = a} :=
    Fintype.equivOfCardEq (congrFun h a)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),fun i => ?_⟩
  exact (e (f i) ⟨i,rfl⟩).property

theorem hist_perm (f : I → A) (p : Equiv.Perm I) :
    hist (f ∘ p) = hist f := by
  funext a
  exact Fintype.card_congr (Equiv.subtypeEquiv p (fun _ => Iff.rfl))

variable [DecidableEq I] [DecidableEq A] [DecidableEq B]
abbrev Fix (y : I → A) := {p : Equiv.Perm I // ∀ i, y (p i) = y i}
def rows (y : I → A) (z : I → B) (x : I) := (y x,z x)
def orbit (y : I → A) (z : I → B) :=
  Finset.univ.image (fun p : Fix y => z ∘ p.val)

theorem orbit_iff {y : I → A} {z w : I → B} :
    w ∈ orbit y z ↔ hist (rows y w) = hist (rows y z) := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    have e : rows y (z ∘ p.val) = rows y z ∘ p.val := by
      funext i; simp [rows,p.property i]
    rw [e,hist_perm]
  · intro h
    obtain ⟨p,hp⟩ := match_rows h
    refine Finset.mem_image.mpr ⟨⟨p,fun i => congrArg Prod.fst (hp i)⟩,Finset.mem_univ _,?_⟩
    funext i
    exact congrArg Prod.snd (hp i)

def leftMul {y : I → A} (p : Fix y) : Fix y ≃ Fix y where
  toFun q := ⟨p.val * q.val,fun i => (p.property _).trans (q.property i)⟩
  invFun q := ⟨p.val⁻¹ * q.val,fun i => by
    change y (p.val.symm (q.val i)) = _
    rw [← p.property (p.val.symm (q.val i)),Equiv.apply_symm_apply,q.property]⟩
  left_inv q := by apply Subtype.ext; simp
  right_inv q := by apply Subtype.ext; simp

theorem whole (y : I → A) (z : I → B) (f : (I → B) → ℝ) :
    ((orbit y z).card : ℝ) * ∑ p : Fix y, f (z ∘ p.val) =
    (Fintype.card (Fix y) : ℝ) * ∑ w ∈ orbit y z, f w := by
  have eq (w) (hw : w ∈ orbit y z) :
      (∑ p : Fix y, f (w ∘ p.val)) = ∑ p : Fix y, f (z ∘ p.val) := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hw
    exact Equiv.sum_comp (leftMul q) (fun p : Fix y => f (z ∘ p.val))
  have move (p : Fix y) :
      (∑ w ∈ orbit y z, f (w ∘ p.val)) = ∑ w ∈ orbit y z, f w := by
    have bij : ∀ (q : Fix y) w, w ∈ orbit y z → w ∘ q.val ∈ orbit y z := by
      intro q w hw
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr ⟨leftMul t q,Finset.mem_univ _,rfl⟩
    let q : Fix y := ⟨p.val.symm,fun i => by
      rw [← p.property (p.val.symm i),Equiv.apply_symm_apply]⟩
    refine Finset.sum_bij' (fun w _ => w ∘ p.val) (fun w _ => w ∘ q.val)
      (bij p) (bij q) ?_ ?_ (fun _ _ => rfl)
    · intro w _; funext i; simp [q]
    · intro w _; funext i; simp [q]
  calc
    _ = ∑ w ∈ orbit y z, ∑ p : Fix y, f (w ∘ p.val) := by
      rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul]
    _ = _ := by rw [Finset.sum_comm]; simp [move]

-- The first column is the two prefix bits. The second contains both
-- extension bits, so an intersection cannot be lost to independent swaps.
def pair (u v : I → Bool) := fun i => (u i,v i)
theorem average (y z w r : I → Bool) (f : (I → Bool × Bool) → ℝ) :
    ((orbit (pair y z) (pair w r)).card : ℝ) *
      ∑ p : Fix (pair y z), f (pair (w ∘ p.val) (r ∘ p.val)) =
    (Fintype.card (Fix (pair y z)) : ℝ) *
      ∑ u ∈ orbit (pair y z) (pair w r), f u :=
  whole (pair y z) (pair w r) f

#print axioms average
end Comparison.Joint
