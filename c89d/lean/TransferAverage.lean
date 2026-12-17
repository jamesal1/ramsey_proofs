module
public import Transfer

@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

open Numeric Finset

theorem single_average (f : I → ℝ) :
    ∑ p : Small, f (p 0) = 720 * ∑ i, f i := by
  have h := PairMoments.pair_average (fun i _ => f i)
  simp [PairMoments.distinctSum,card_erase_of_mem,← Finset.mul_sum] at h
  rw [h]; ring

theorem range_sum (f : ℕ → ℤ) :
    ((List.range 7).map f).sum = ∑ i : I, f i.val := by
  rw [show List.range 7 = [0,1,2,3,4,5,6] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.sum_univ_succ,
    Finset.univ_eq_empty,Finset.sum_empty]
  rfl

theorem get_transition (i j : ℕ) :
    (scores.transitions[i]?.getD #[])[j]?.getD 0 = (Local89.row i)[j]?.getD 0 := by
  change ((((Data89.rows.map List.toArray).toArray)[i]?.getD #[])[j]?.getD 0) = _
  simp only [Local89.row, List.getElem?_toArray, List.getElem?_map]
  cases Data89.rows[i]? <;> simp

theorem transition_eq (F : Scene) :
    F.transition = (∑ i, F.atRoot i) * (Z/(7*10^12)) := by
  unfold Scene.transition Numeric.trans
  rw [range_sum,first_link]
  refine congrArg (fun x : ℤ => x * (Z/(7*10^12))) ?_
  apply Finset.sum_congr rfl
  intro i _
  simp only [get_transition,Scene.atRoot,Scene.fee,pay,slot,Sampling.idx,beq_iff_eq,
    D,PairMoments.bit]
  rfl

theorem atRoot_eq (F : Scene) (p : Small) (q : Outer) :
    (F.reindex p q).atRoot 0 = (F.select q).atRoot (p 0) := by
  simp only [Scene.atRoot,Scene.fee,select_mask,select_edge,Scene.reindex,D_act,hits_act]

def transferValue (a : Host) :=
  evaluate Support.transfer (pull a p_transfer) +
  evaluate Support.transfer (pull (inv a) p_transfer)

theorem transfer_sum (F : Scene) (A : Small → Host) (b : Bool) (q : Outer)
    (h : ∀ p, Shows (A p) b (F.reindex p q)) :
    (Z : ℝ) * (∑ p, transferValue (A p)) = 5040 * ((F.select q).transition : ℝ) := by
  simp only [transferValue,transfer_both (h _),atRoot_eq,transition_eq,Int.cast_mul,
    Int.cast_sum]
  rw [single_average (fun i => ((F.select q).atRoot i : ℝ) / 10^12)]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  norm_num [Z]; ring

end Comparison.Relabel
