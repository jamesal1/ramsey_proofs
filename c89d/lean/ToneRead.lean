module
public import TrackPoint

@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

abbrev B := Fin 2
def H (x : M) := PairMoments.hit x.val
def D (x : M) (i : I) : B :=
  ⟨PairMoments.bit x.val i,by unfold PairMoments.bit; omega⟩

@[simp] theorem D_act (p : Small) (x : M) (i : I) : D (act p x) i = D x (p i) := by
  apply Fin.ext; simp [D,PairMoments.bit,digit_act]

@[simp] theorem H_act (p : Small) (x : M) (i : I) : H (act p x) i = H x (p i) :=
  congrArg (fun t : B => (t.val : ℝ)) (D_act p x i)

theorem D_one (x : M) (i : I) : (D x i).val = 1 ↔ bits x i = false := by
  simp only [D,PairMoments.bit,(coding.2 x).2.1]
  cases bits x i <;> decide

theorem D_sum (x : M) :
    ∑ i : Fin 6, (D x i.succ).val = Witness.hits x.val - (D x 0).val := by
  have h := PairMoments.bit_table.1 x
  rw [Fin.sum_univ_succ] at h
  change PairMoments.bit x.val 0 + _ = Witness.hits x.val at h
  rw [← h]
  exact (Nat.add_sub_cancel_left _ _).symm

theorem tone_bit (a : Host) (b : Bool) (x y : Vertex) (d : B)
    (e : a x y = b ↔ d.val = 1) : tone b (bit a) x y = (d.val : ℝ) := by
  fin_cases d <;> cases b <;> cases h : a x y <;> simp [tone,bit,opp,h] at e ⊢

variable {a : Host} {b : Bool} {F : Scene} (h : Shows a b F)
include h

theorem flipped : Shows (inv a) (!b) F := by
  constructor
  · intro i j ne; simp [inv,h.front i j ne]
  · intro i j; simp only [inv,h.sym i j]
  · intro i u; simp [inv,h.cross]
  · intro u v ne; simp [inv,h.outside u v ne]

theorem cross_tone (i : I) (u : U) :
    tone b (bit a) (front7 i) (back4 u) = H (F.mask u) i :=
  tone_bit _ _ _ _ (D (F.mask u) i) ((h.cross i u).trans (D_one _ _).symm)

theorem rev_tone (u : U) (i : I) :
    tone b (bit a) (back4 u) (front7 i) = H (F.mask u) i := by
  apply tone_bit _ _ _ _ (D (F.mask u) i)
  rw [h.sym,h.cross,D_one]

theorem link_tone {u v : U} (ne : u ≠ v) :
    tone b (bit a) (back4 u) (back4 v) = ((F.edge u v).val : ℝ) :=
  tone_bit _ _ _ _ _ (h.outside u v ne)

theorem gate_tone :
    crossEdge a 0 0 = if b then H (F.mask 0) 0 else 1-H (F.mask 0) 0 := by
  rw [← cross_tone h]
  cases b <;> simp [crossEdge,tone,opp]

end Comparison.Relabel
