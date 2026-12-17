module
public import Scene

/- Recover the two flags and the disjoint pair flags, including
the link to each of the two prefix outsiders. -/
@[expose] public noncomputable section
namespace Comparison.Relabel
open Flags Support Marks Align Normalize Numeric Witness

def Scene.links (F : Scene) (u : U) : Fin 4 :=
  ⟨(F.edge 0 u).val + 2*(F.edge 1 u).val,by omega⟩

def Scene.report (F : Scene) (u : U) : Report :=
  ⟨(F.mask 0).val,(F.mask 1).val,(F.mask u).val,(F.edge 0 1).val,(F.links u).val⟩

def Scene.pair (F : Scene) (u v : U) : Feature :=
  ⟨0,splitId (hits (F.mask u).val) (hits (F.mask v).val)
    (overlap (F.mask u) (F.mask v)) (F.edge u v).val,1⟩

def readMiss (a : Host) (u : U) :=
  ((List.finRange 7).map fun i =>
    if a (front7 i) (back4 u) = a (front7 0) (front7 1) then 0 else 2^i.val).sum

def readLink (a : Host) (u v : U) :=
  if a (back4 u) (back4 v) = a (front7 0) (front7 1) then 1 else 0

variable {a : Host} {b : Bool} {F : Scene} (h : Shows a b F)
include h

theorem read_miss (u : U) : readMiss a u = (F.mask u).val := by
  unfold readMiss
  rw [h.front 0 1 (by decide),← (coding.2 (F.mask u)).1,pack,List.ofFn_eq_map]
  congr 2
  funext i
  simp only [h.cross]
  cases bits (F.mask u) i <;> simp

theorem read_link {u v : U} (ne : u ≠ v) : readLink a u v = (F.edge u v).val := by
  simp only [readLink,h.front 0 1 (by decide),h.outside u v ne]
  split <;> omega

theorem reportL : read (sideL single a) = F.report 2 := by
  change (⟨readMiss a 0,readMiss a 1,readMiss a 2,readLink a 0 1,
    readLink a 0 2 + 2*readLink a 1 2⟩ : Report) = _
  rw [read_miss h,read_miss h,read_miss h,read_link h (by decide),
    read_link h (by decide),read_link h (by decide)]
  rfl

theorem pairL : splitPair (sideL paired a) = F.pair 0 1 := by
  change (⟨0,splitId (hits (readMiss a 0)) (hits (readMiss a 1))
    (Numeric.count (readMiss a 0 &&& readMiss a 1)) (readLink a 0 1),1⟩ : Feature) = _
  rw [read_miss h,read_miss h,read_link h (by decide)]
  rfl

theorem reportR : read (sideR single a) = F.report 3 := by
  change (⟨readMiss a 0,readMiss a 1,readMiss a 3,readLink a 0 1,
    readLink a 0 3 + 2*readLink a 1 3⟩ : Report) = _
  rw [read_miss h,read_miss h,read_miss h,read_link h (by decide),
    read_link h (by decide),read_link h (by decide)]
  rfl

theorem pairR : splitPair (sideR paired a) = F.pair 2 3 := by
  change (⟨0,splitId (hits (readMiss a 2)) (hits (readMiss a 3))
    (Numeric.count (readMiss a 2 &&& readMiss a 3)) (readLink a 2 3),1⟩ : Feature) = _
  rw [read_miss h,read_miss h,read_link h (by decide)]
  rfl

omit h
def centers (F : Scene) :=
  ∑ i : I, dot (table 0) (centered i (F.report 2)) (centered i (F.report 3))

def jointTerms (F : Scene) :=
  dot (table 4) (shared false (F.report 2)) (shared false (F.report 3)) +
  dot (table 4) (shared true (F.report 2)) (shared true (F.report 3))

def fixedTerms (F : Scene) :=
  dot (table 0) (scalar (F.report 2)) (scalar (F.report 3)) + centers F +
  dot (table 1) (pivot (F.report 2)) (pivot (F.report 3)) +
  dot (table 2) (two (F.report 2)) (two (F.report 3)) +
  dot (table 3) (fine (F.report 2)) (fine (F.report 3)) +
  dot (table 5) (F.pair 0 1) (F.pair 2 3)

include h in
theorem read_matrix : matrixTerms a = fixedTerms F + jointTerms F := by
  unfold matrixTerms
  rw [reportL h,reportR h,pairL h,pairR h]
  simp only [fixedTerms,jointTerms,centers,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  simp only [← add_assoc]
  have aux (x y z w : ℝ) : x+y+z+w = x+w+y+z := by ring
  exact aux _ _ _ _

end Comparison.Relabel
