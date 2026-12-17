module
public import FixedReal
meta import Gram89
meta import FastScore

@[expose] public noncomputable section
namespace Comparison.Relabel
open Numeric Marks Witness Normalize Finset

def order4 (q : U → U) := ((q 0).val,(q 1).val,(q 2).val,(q 3).val)

theorem enumeration : orders.Perm ((Gram.orders 4).map order4) := by
  native_decide

theorem enumerate4 (f : (ℕ × ℕ × ℕ × ℕ) → ℤ) :
    (orders.map f).sum = ∑ q : Outer, f (order4 q) := by
  rw [(enumeration.map f).sum_eq,List.map_map,Gram.orders_eq]
  rfl

theorem select_mask (F : Scene) (q : Outer) (u : U) :
    (F.select q).mask u = F.mask (q u) := act_one _

theorem select_edge (F : Scene) (q : Outer) (u v : U) :
    (F.select q).edge u v = F.edge (q u) (q v) := rfl

theorem reindex_eq (F : Scene) (p : Small) (q : Outer) :
    F.reindex p q = (F.select q).reindex p 1 := by
  simp [Scene.reindex,Scene.select]

theorem first_link (F : Scene) (u : U) : (F.links u).val%2 = (F.edge 0 u).val := by
  unfold Scene.links; simp only; omega

def Scene.singles (F : Scene) :=
  singleValue (hits (F.mask 0).val) (hits (F.mask 1).val) (hits (F.mask 2).val)
    (common (F.mask 1) (F.mask 2)) (F.edge 0 1).val ((F.links 2).val%2)

def rotate : Outer := Equiv.ofBijective ![0,3,1,2]
  (Finite.injective_iff_bijective.mp (by decide))

theorem solo_sum (F : Scene) :
    ∑ q : Outer, (F.select q).solo = ∑ q : Outer, (F.select q).singles := by
  rw [← Equiv.sum_comp (Equiv.mulRight rotate) (fun q => (F.select q).solo)]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Scene.solo,Scene.singles,select_mask,first_link,select_edge]
  rfl

def Scene.square (F : Scene) :=
  squares scores (F.mask 0).val (F.mask 1).val (F.mask 2).val (F.mask 3).val
    (hits (F.mask 0).val) (hits (F.mask 1).val) (hits (F.mask 2).val)
    (F.edge 0 1).val (F.links 2).val (F.links 3).val (F.edge 2 3).val

theorem square_eq (F : Scene) :
    F.square = F.singles + F.multi + F.jointValue := by
  have d0 : scores.singles = matrix 0 := rfl
  have d1 : scores.pivot = matrix 1 := rfl
  have d2 : scores.two = matrix 2 := rfl
  have d3 : scores.fine = matrix 3 := rfl
  have d5 : scores.split = matrix 5 := rfl
  simp only [Scene.square,squares,Scene.singles,Scene.multi,Scene.jointValue,query,
    singleValue,d0,d1,d2,d3,d5,Bool.and_eq_true,beq_iff_eq,hits,common,overlap]
  have aux (a b c d e f g h : ℤ) :
      (a+b+c+d+e)*f+g+h = ((a+b)*f+g)+(c+d+e)*f+h := by ring
  exact aux _ _ _ _ _ _ _ _

variable (F : Scene) (A : Small → Outer → Support.Host) (b : Bool)
    (ha : ∀ p q, Shows (A p q) b (F.reindex p q))
include ha in
theorem matrix_sum :
    (Z : ℝ) * (∑ p, ∑ q, matrixTerms (A p q)) =
      5040 * (↑(∑ q : Outer, (F.select q).square) : ℝ) := by
  have step (q : Outer) : (Z : ℝ) * (∑ p, matrixTerms (A p q)) =
      5040 * (↑((F.select q).solo + (F.select q).multi + (F.select q).jointValue) : ℝ) := by
    rw [← all_matrix]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    exact read_matrix (reindex_eq F p q ▸ ha p q : Shows _ b ((F.select q).reindex p 1))
  rw [Finset.sum_comm,Finset.mul_sum]
  simp only [step,← Finset.mul_sum,← Int.cast_sum,square_eq,sum_add_distrib,solo_sum]

def Scene.transition (F : Scene) :=
  trans scores (F.mask 0).val (F.mask 1).val (F.mask 2).val (hits (F.mask 0).val)
    (F.edge 0 1).val (F.links 2).val

def Scene.cost (F : Scene) :=
  Numeric.cost (F.mask 0).val (F.mask 1).val (hits (F.mask 0).val) (hits (F.mask 1).val)
    (F.edge 0 1).val (F.links 2).val

theorem value_eq {d : Numeric.Mark} (hd : Encodes d F) :
    value scores d =
      (∑ q : Outer, ((F.select q).transition - (F.select q).cost)) -
      (∑ q : Outer, (F.select q).square) - 24*Numeric.root scores d := by
  rw [value,enumerate4,← sum_sub_distrib]
  refine congrArg (fun x => x - 24 * Numeric.root scores d) ?_
  apply Finset.sum_congr rfl
  intro q _
  simp only [payoff,order4,hd.1,hd.2,Scene.transition,Scene.cost,Scene.square,
    Scene.links,select_mask,select_edge,hits]

end Comparison.Relabel
