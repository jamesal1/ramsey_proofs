module
public import Reading
meta import SortMask
meta import FastScore

@[expose] public noncomputable section
namespace Comparison.Relabel
open Numeric Marks Witness Normalize Finset

theorem ordered_block : ∀ y z : M, ∀ e : Fin 2,
    block y z e.val < 20 → hits y.val ≤ hits z.val := by native_decide

theorem rank_lab (p : Small) (y z w : M) :
    rank (act p y).val (act p z).val (act p w).val =
      masks.idxOf (sent (act (lab y z p) w).val) := by
  rw [rank_sort,lab,act_mul]

theorem overlap_count (p : Small) (y z : M) :
    Numeric.count ((act p y).val &&& (act p z).val) = overlap y z :=
  overlap_act p y z

def jointOne (y z w r : M) (e : Fin 2) (l m : U) (p : Small) :=
  if block y z e.val < 20 then (weight y z : ℝ) *
    (directEntry (block y z e.val) w r l m (lab y z p) : ℝ) / 10^24 else 0

theorem joint_one (F : Scene) (p : Small) :
    jointTerms (F.reindex p 1) = jointOne (F.mask 0) (F.mask 1) (F.mask 2) (F.mask 3)
      (F.edge 0 1) (F.links 2) (F.links 3) p := by
  simp only [jointTerms,Scene.report,Scene.reindex,Scene.links,Equiv.Perm.one_apply,
    shared,overlap_count,hits_act,rank_lab,lookup]
  have aux (j k b : ℕ) (x : ℝ) (h : b < 20 → j ≤ k) :
      (if b < 20 ∧ (True ∨ j < k) then (1:ℝ) else 0) *
        (if b < 20 ∧ (True ∨ j < k) then 1 else 0) * x / 10^24 +
      (if b < 20 ∧ (true = false ∨ j < k) then (1:ℝ) else 0) *
        (if b < 20 ∧ (true = false ∨ j < k) then 1 else 0) * x / 10^24 =
      if b < 20 then (↑(if j == k then 1 else 2 : ℤ) : ℝ) * x / 10^24 else 0 := by
    by_cases hb : b < 20
    · rcases (h hb).eq_or_lt with he|he
      · simp [hb,he]
      · simp [hb,he,he.ne]; ring
    · simp [hb]
  exact aux _ _ _ (directEntry (block (F.mask 0) (F.mask 1) (F.edge 0 1).val)
    (F.mask 2) (F.mask 3) (F.links 2) (F.links 3) (lab (F.mask 0) (F.mask 1) p) : ℝ) (ordered_block (F.mask 0) (F.mask 1) (F.edge 0 1))

theorem joint_sum (y z w r : M) (e : Fin 2) (l m : U) :
    (Z : ℝ) * (∑ p, jointOne y z w r e l m p) =
      5040 * (query y z w r e l m : ℝ) := by
  by_cases hb : block y z e.val < 20
  · have h := congrArg (Int.cast : ℤ → ℝ) (joint_average y z w r e l m hb)
    have eq : (↑(Z / 10^24 : ℤ) : ℝ) = (Z : ℝ)/10^24 := by norm_num [Z]
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_sum,eq] at h
    simp only [jointOne,ite_eq_left hb,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
    rw [h]
    ring
  · have zero : query y z w r e l m = 0 := by
      unfold query jointPay
      exact ite_eq_left (le_of_not_gt hb)
    simp [jointOne,hb,zero]

def Scene.select (F : Scene) (q : Outer) := F.reindex 1 q
def Scene.jointValue (F : Scene) :=
  query (F.mask 0) (F.mask 1) (F.mask 2) (F.mask 3)
    (F.edge 0 1) (F.links 2) (F.links 3)

theorem joint_order (F : Scene) :
    (Z : ℝ) * (∑ p : Small, jointTerms (F.reindex p 1)) =
      5040 * (F.jointValue : ℝ) := by
  simp only [joint_one]
  exact joint_sum _ _ _ _ _ _ _

end Comparison.Relabel
