module
public import Enum11
public import Integer11

/- The finite comparison connecting the two proofs. The multiplier
7! accounts for the orders of the clique. The 24 outsider orders are
already summed by Numeric.value. -/
@[expose] public noncomputable section
open scoped Classical
namespace Comparison.Bridge
open Numeric Enum11 Marks Record Flags

def markOf (x : ↥selections) : Marks.Mark :=
  ⟨subset x.val, image_eq ▸ (Finset.mem_image_of_mem subset x.property :
    subset x.val ∈ selections.image subset)⟩

def correspondence : ↥selections ≃ Marks.Mark :=
  Equiv.ofBijective markOf (by
    constructor
    · intro x y he
      exact Subtype.ext (inj x.property y.property (congrArg Subtype.val he))
    · rintro ⟨s,h⟩
      rw [← image_eq] at h
      obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h
      exact ⟨⟨v,hv⟩,Subtype.ext e⟩)

def unitScore (g : ℕ) (s : Selection) :=
  420000000000000000000000000 * value scores (marking g s.1 s.2) -
    424661131694219687992019 * 24 * Z

theorem amount_eq (g : ℕ) : amount scores g =
    ∑ s : ↥selections, if complete g s.val.1 then unitScore g s.val else 0 := by
  unfold amount
  rw [← List.sum_toFinset _ table_ok.1]
  change (∑ s ∈ selections, if complete g s.1 then unitScore g s else 0) = _
  rw [← Finset.sum_attach]
  rfl

def scale : ℝ := 420000000000000000000000000 * (Z:ℝ)

/-- Identity on just one marked graph. It requires an explicit list of
square rows with the same joint labelling and normalization as the table. -/
def Identity (l : List (Row Vertex)) : Prop :=
  ∀ j < codes.size, ∀ c : Bool, ∀ x : ↥selections, complete (raw j) x.val.1 →
    scale * ordersAt (residual l) (host j c) (markOf x) =
      5040 * (unitScore (raw j) x.val : ℝ)

theorem sum_identity {l : List (Row Vertex)} (h : Identity l) (j : ℕ) (hj : j < codes.size)
    (c : Bool) :
    scale * (∑ s ∈ marks (host j c), ordersAt (residual l) (host j c) s) =
      5040 * (amount scores (raw j) : ℝ) := by
  rw [marks,Finset.sum_filter,← correspondence.sum_comp
    (fun s => if Catalogue.monoSet (host j c) s.val then ordersAt (residual l) (host j c) s else 0),
    amount_eq,Int.cast_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change scale * (if Catalogue.monoSet (host j c) (subset x.val) then
    ordersAt (residual l) (host j c) (markOf x) else 0) = _
  rw [← matches_mark j hj c x.property]
  by_cases he : complete (raw j) x.val.1 = true
  · rw [ite_eq_left he,ite_eq_left he]
    exact h j hj c x he
  · rw [ite_eq_right he,ite_eq_right he,Int.cast_zero,mul_zero,mul_zero]

theorem verified (l : List (Row Vertex)) (hl : Supported (sos l)) (h : Identity l) :
    Check11 := by
  refine ⟨l,hl,?_⟩
  intro j hj c
  have hpos : 0 < scale := by norm_num [scale,Z]
  apply nonneg_of_mul_nonneg_right _ hpos
  rw [sum_identity h j hj c]
  exact mul_nonneg (by norm_num) (Int.cast_nonneg (nonnegative j hj))

theorem lower_bound (l : List (Row Vertex)) (hl : Supported (sos l)) (h : Identity l) :
    2231/100000000000 ≤ Catalogue.c7 :=
  Record.bound (verified l hl h)

#print axioms lower_bound
end Comparison.Bridge
