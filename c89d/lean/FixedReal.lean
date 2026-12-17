module
public import JointReal

/- The centered rows share a column, so their sum is the
cross moment of the two hit vectors. The other rows are invariant. -/
@[expose] public noncomputable section
namespace Comparison.Relabel
open Numeric Marks Witness Normalize Finset

theorem fine_act (p : Small) (x y z : M) :
    fineId (act p x).val (act p y).val (act p z).val = fineId x.val y.val z.val := by
  simp only [fineId,count_act,overlap_count,overlap]

theorem center_bit (x : ℕ) (i : I) : 1-(digit x i.val : ℝ) = PairMoments.hit x i := by
  have h : digit x i.val ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  simp [PairMoments.hit,PairMoments.bit,Nat.cast_sub h]

theorem center_eq (F : Scene) :
    centers F =
      ((common (F.mask 2) (F.mask 3) : ℝ) -
        (hits (F.mask 2).val : ℝ)*(hits (F.mask 3).val : ℝ)/7) *
      (matrix 0 1 (hits (F.mask 2).val) (hits (F.mask 3).val) : ℝ) / 10^24 := by
  simp only [centers,Scene.report,centered,lookup,center_bit,div_eq_mul_inv,
    ← Finset.sum_mul,hits]
  simp only [← div_eq_mul_inv,PairMoments.centered_masks (F.mask 2).isLt (F.mask 3).isLt,common]

def singleValue (j k h n e f : ℕ) :=
  (matrix 0 0 k h + matrix 1 j (2*k+e) (2*h+f)) * (Z/10^24) +
    matrix 0 1 k h * (7*(n:ℤ) - (k:ℤ)*h) * (Z/(7*10^24))

def Scene.solo (F : Scene) :=
  singleValue (hits (F.mask 0).val) (hits (F.mask 2).val) (hits (F.mask 3).val)
    (common (F.mask 2) (F.mask 3)) ((F.links 2).val%2) ((F.links 3).val%2)

def Scene.multi (F : Scene) :=
  let j := hits (F.mask 0).val
  let k := hits (F.mask 1).val
  let h := hits (F.mask 2).val
  let t := hits (F.mask 3).val
  let u := overlap (F.mask 0) (F.mask 1)
  let e := (F.edge 0 1).val
  let l := (F.links 2).val
  let m := (F.links 3).val
  let pair := matrix 2 (16*j+2*k+e) (4*basic h+l) (4*basic t+m)
  let fine := if j = 5 ∧ k = 5 then
      matrix 3 (2*u+e) (4*fineId (F.mask 0).val (F.mask 1).val (F.mask 2).val+l)
        (4*fineId (F.mask 0).val (F.mask 1).val (F.mask 3).val+m) else 0
  let split := matrix 5 0 (splitId j k u e)
    (splitId h t (overlap (F.mask 2) (F.mask 3)) (F.edge 2 3).val)
  (pair+fine+split)*(Z/10^24)

theorem fixed_arith (a b c d e f : ℤ) (n k h : ℕ) (P : Prop) [Decidable P] :
    (Z : ℝ) * (1*1*a / 10^24 + ((n:ℝ)-(k:ℝ)*h/7)*b / 10^24 +
      1*1*c / 10^24 + 1*1*d / 10^24 +
      (if P then (1:ℝ) else 0)*(if P then 1 else 0)*e / 10^24 + 1*1*f / 10^24) =
      (↑(((a+c)*(Z/10^24) + b*(7*(n:ℤ)-(k:ℤ)*h)*(Z/(7*10^24))) +
        (d+(if P then e else 0)+f)*(Z/10^24) : ℤ) : ℝ) := by
  by_cases hp : P <;> norm_num [hp,Z] <;> ring

theorem fixed_order (F : Scene) (p : Small) :
    (Z : ℝ) * fixedTerms (F.reindex p 1) = (↑(F.solo + F.multi) : ℝ) := by
  simp only [fixedTerms,center_eq,Scene.pair,Scene.report,Scene.reindex,Scene.links,
    Equiv.Perm.one_apply,scalar,pivot,two,fine,lookup,hits_act,overlap_count,
    overlap_act,common_act,fine_act,Scene.solo,Scene.multi,singleValue]
  exact fixed_arith _ _ _ _ _ _ _ _ _ _

theorem all_matrix (F : Scene) :
    (Z : ℝ) * (∑ p : Small, (fixedTerms (F.reindex p 1) + jointTerms (F.reindex p 1))) =
      5040 * (↑(F.solo + F.multi + F.jointValue) : ℝ) := by
  rw [sum_add_distrib,mul_add,joint_order,Finset.mul_sum]
  simp only [fixed_order,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    Int.cast_add]
  norm_num [Nat.factorial,mul_add]

end Comparison.Relabel
