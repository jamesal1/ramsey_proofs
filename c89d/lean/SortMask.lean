module
public import MaskAction
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.FinRange
meta import MaskAction
meta import FastScore
meta import FastJoint

@[expose] public section
namespace Comparison.Relabel
open Numeric Marks Witness

def pos (y z : M) (i : I) : I :=
  ⟨((sharedOrder y.val z.val)[i.val]?.getD 0)%7,by omega⟩

def block (y z : M) (e : ℕ) :=
  jointIndex[prefixCode (hits y.val) (hits z.val) (overlap y z) e]?.getD 1024

theorem sorted : ∀ y z : M,
    Function.Injective (pos y z) ∧
    sharedOrder y.val z.val = List.ofFn (fun i => (pos y z i).val) ∧
    prefixMasks (hits y.val) (hits z.val) (overlap y z) =
      (Direct.move (pos y z) y.val,Direct.move (pos y z) z.val) ∧
    ∀ e : Fin 2, block y z e.val < 20 →
      ((hits y.val,hits z.val,overlap y z,e.val),block y z e.val) ∈ Direct.blocks := by
  native_decide

noncomputable def sortBy (y z : M) : Small :=
  Equiv.ofBijective (pos y z) (Finite.injective_iff_bijective.mp (sorted y z).1)

theorem sorted_prefix (y z : M) :
    prefixMasks (hits y.val) (hits z.val) (overlap y z) =
      ((act (sortBy y z) y).val,(act (sortBy y z) z).val) := by
  rw [← move_act,← move_act]
  exact (sorted y z).2.2.1

theorem list_move (p : Small) (w : M) :
    (((List.ofFn fun i => (p i).val).zipIdx.map fun (i,j) =>
      digit w.val i * 2^j).sum) = (act p w).val := by
  rw [← move_act,Direct.move,ite_eq_right (by simp; omega)]
  rfl

theorem rank_sort (y z w : M) :
    rank y.val z.val w.val = masks.idxOf (sent (act (sortBy y z) w).val) := by
  have h : sharedOrder y.val z.val = List.ofFn (fun i => (sortBy y z i).val) :=
    (sorted y z).2.1
  simp only [rank,h,list_move]

theorem sent_digit (p : Small) (x : M) (i : I) :
    digit (sent (act p x).val) i.val = digit (sent x.val) (p i).val := by
  have e : (act p x).val = 127 ↔ x.val = 127 := by
    rw [← (sent_table _).1,count_act,(sent_table x).1]
  have hz : ∀ j : I, digit 128 j.val = 0 := by decide
  simp only [sent,count_act,bne_iff_ne,ne_eq,e,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rw [hz,hz]
  · exact digit_act _ _ _

theorem sent_same (p : Small) (x : M) :
    sent (act p x).val = 128 ↔ sent x.val = 128 := by
  have h : x.val ≠ 128 := by omega
  have h' : (act p x).val ≠ 128 := by omega
  have e : (act p x).val = 127 ↔ x.val = 127 := by
    rw [← (sent_table _).1,count_act,(sent_table x).1]
  simp only [sent,count_act,bne_iff_ne,ne_eq,e,Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp [h,h']

theorem sort_eq (x y : List ℕ) (h : x.Perm y) : x.mergeSort = y.mergeSort := by
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) x)
    (List.pairwise_mergeSort' (· ≤ ·) y)
    ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))

def column (y z w r : M) (i : ℕ) :=
  digit y.val i + 2*digit z.val i + 4*digit (sent w.val) i + 8*digit (sent r.val) i

theorem column_eq (p : Small) (y z w r : M) :
    ((List.range 7).map (column (act p y) (act p z) (act p w) (act p r))).mergeSort =
    ((List.range 7).map (column y z w r)).mergeSort := by
  apply sort_eq
  have e : List.range 7 = (List.finRange 7).map Fin.val := by decide
  rw [e,List.map_map,List.map_map,← List.ofFn_eq_map,← List.ofFn_eq_map]
  have h : column (act p y) (act p z) (act p w) (act p r) ∘ Fin.val =
      (column y z w r ∘ Fin.val) ∘ (p : I → I) := by
    funext i
    simp only [Function.comp_apply,column,digit_act,sent_digit]
  rw [h]
  exact p.ofFn_comp_perm _

theorem key_eq (p : Small) (b : ℕ) (y z w r : M) (l m : ℕ) :
    orbit b (act p y).val (act p z).val (sent (act p w).val) (sent (act p r).val) l m =
    orbit b y.val z.val (sent w.val) (sent r.val) l m := by
  have h := column_eq p y z w r
  unfold column at h
  simp only [orbit,h,beq_iff_eq,sent_same]

end Comparison.Relabel
