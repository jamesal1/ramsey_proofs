module
public import JointAverage
public import PairMoments
meta import Enum11
meta import FastScore

/- Match the list representation used by the evaluator with the
two independently ordered sides of a marked host. -/
@[expose] public section
namespace Comparison.Relabel
open Flags Support Marks Align Normalize Record Enum11 Numeric

abbrev U := Fin 4
structure Scene where
  mask : U → M
  edge : U → U → Fin 2

def Scene.reindex (F : Scene) (p : Small) (q : Outer) : Scene :=
  ⟨fun i => act p (F.mask (q i)), fun i j => F.edge (q i) (q j)⟩

structure Shows (a : Host) (b : Bool) (F : Scene) : Prop where
  front : Front a b
  sym : Catalogue.Symmetric a
  cross : ∀ i u, a (front7 i) (back4 u) = b ↔ bits (F.mask u) i = false
  outside : ∀ u v, u ≠ v → (a (back4 u) (back4 v) = b ↔ (F.edge u v).val = 1)

def inside (s : Selection) (i : I) := s.1[i.val]?.getD 0
def out (s : Selection) (u : U) := s.2[u.val]?.getD 0

theorem indexing : ∀ s ∈ selections,
    s.1 = List.ofFn (inside s) ∧ s.2 = List.ofFn (out s) ∧
    (∀ i, inside s i < 11 ∧ label (inside s i) ∈ subset s) ∧
    (∀ u, out s u < 11 ∧ label (out s u) ∉ subset s) ∧
    Function.Injective (label ∘ inside s) ∧ Function.Injective (label ∘ out s) := by
  native_decide

def flagBit (b : Bool) : Fin 2 := if b then 1 else 0

def scene (g : ℕ) (s : Selection) : Scene :=
  ⟨fun u => encode (fun i => !(Seven.edgeBit g (inside s i) (out s u))),
    fun u v => flagBit (Seven.edgeBit g (out s u) (out s v))⟩

def Encodes (d : Numeric.Mark) (F : Scene) : Prop :=
  (∀ u, d.miss[u.val]?.getD 0 = (F.mask u).val) ∧
  (∀ u v, link d u.val v.val = (F.edge u v).val)

theorem encodes (g : ℕ) (s : ↥selections) :
    Encodes (marking g s.val.1 s.val.2) (scene g s.val) := by
  obtain ⟨h,t,_⟩ := indexing _ s.property
  rw [h,t]
  constructor
  · have eq (x : ℕ) :
        (((List.ofFn (inside s.val)).zipIdx.map fun (v,j) =>
          if Seven.edgeBit g v x then 0 else 2^j).sum) =
        pack (fun i => !(Seven.edgeBit g (inside s.val i) x)) := by
      have flip (a : Bool) (n : ℕ) : (if !a then n else 0) = if a then 0 else n := by cases a <;> rfl
      simp only [pack,List.ofFn_succ,List.ofFn_zero,List.zipIdx_cons,List.zipIdx_nil,
        List.map_cons,List.map_nil, flip]
      rfl
    intro u
    unfold marking
    simp only [eq]
    fin_cases u <;> rfl
  · have eq (x : Bool) : (if x then 1 else 0 : ℕ) = (flagBit x).val := by cases x <;> rfl
    intro u v
    unfold marking
    simp only [eq]
    fin_cases u <;> fin_cases v <;> rfl

noncomputable section
variable (s : ↥selections)

def piL : Small := Equiv.ofBijective
    (fun i => (leftSide (Bridge.markOf s)).symm
      ⟨label (inside s.val i), ((indexing _ s.property).2.2.1 i).2⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j h
      exact (indexing _ s.property).2.2.2.2.1 (congrArg Subtype.val
        ((leftSide (Bridge.markOf s)).symm.injective h))))

def piR : Outer := Equiv.ofBijective
    (fun i => (rightSide (Bridge.markOf s)).symm
      ⟨label (out s.val i), ((indexing _ s.property).2.2.2.1 i).2⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j h
      exact (indexing _ s.property).2.2.2.2.2 (congrArg Subtype.val
        ((rightSide (Bridge.markOf s)).symm.injective h))))

def place (p : Small) (q : Outer) :=
  arrangement (Bridge.markOf s) (piL s * p) (piR s * q)

theorem left_label (p : Small) (q : Outer) (i : I) :
    place s p q (front7 i) = label (inside s.val (p i)) := by
  simp [place,on_left,piL]

theorem right_label (p : Small) (q : Outer) (i : U) :
    place s p q (back4 i) = label (out s.val (q i)) := by
  simp [place,on_right,piR]

theorem shows_host (j : ℕ) (b : Bool) (h : complete (raw j) s.val.1)
    (p : Small) (q : Outer) :
    Shows (pull (host j b) (place s p q)) b ((scene (raw j) s.val).reindex p q) := by
  obtain ⟨_,_,hl,hr,_,inj⟩ := indexing _ s.property
  refine ⟨front_mark j b s h _ _,?_,?_,?_⟩
  · intro i k
    cases b <;> simp [pull,host,Cover89.erase,tint,Catalogue.inv,Extend.graph,
      min_comm,max_comm,bne_comm,eq_comm]
  · intro i u
    have ne : inside s.val (p i) ≠ out s.val (q u) := by
      intro e
      exact (hr (q u)).2 (e ▸ (hl (p i)).2)
    rw [pull,left_label,right_label,translate j b (hl _).1 (hr _).1 ne]
    simp [Scene.reindex,scene]
  · intro u v ne
    have nd : out s.val (q u) ≠ out s.val (q v) :=
      fun e => ne (q.injective (inj (congrArg label e)))
    rw [pull,right_label,right_label,translate j b (hr _).1 (hr _).1 nd]
    simp only [Scene.reindex,scene,flagBit]
    cases Seven.edgeBit (raw j) (out s.val (q u)) (out s.val (q v)) <;> decide

theorem orders_eq (f : Host → ℝ) (a : Host) :
    ordersAt f a (Bridge.markOf s) = ∑ p : Small, ∑ q : Outer, f (pull a (place s p q)) := by
  unfold ordersAt
  rw [← Equiv.sum_comp (Equiv.mulLeft (piL s))]
  apply Finset.sum_congr rfl
  intro p _
  exact (Equiv.sum_comp (Equiv.mulLeft (piR s)) (fun q =>
    f (pull a (arrangement (Bridge.markOf s) (piL s*p) q)))).symm

end
end Comparison.Relabel
