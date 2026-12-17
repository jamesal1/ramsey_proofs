module
public import CostAverage

/- The evaluator sums the four outsider positions, and averages only
the seven clique positions. This identity is per mark. Nonnegativity
is used later, after summing over marks on a given host. -/
@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

open Numeric Finset

theorem charge_sum (F : Scene) (d : Numeric.Mark) (e : Encodes d F)
    (A : Small → Outer → Host) (b : Bool) (h : ∀ p q, Shows (A p q) b (F.reindex p q)) :
    (Z : ℝ) * (∑ p, ∑ q, charge (A p q)) = 5040 * (value scores d : ℝ) := by
  have tr : (Z : ℝ) * (∑ p, ∑ q, transferValue (A p q)) =
      5040 * (↑(∑ q : Outer, (F.select q).transition) : ℝ) := by
    rw [sum_comm,Finset.mul_sum,Int.cast_sum,Finset.mul_sum]
    exact sum_congr rfl (fun q _ => transfer_sum F (fun p => A p q) b q (fun p => h p q))
  have rt : (Z : ℝ) * (∑ p, ∑ q, evaluate (anchored RootData.correction) (A p q)) =
      24 * (5040 * (Numeric.root scores d : ℝ)) := by
    rw [sum_comm,Finset.mul_sum]
    have r (q : Outer) := root_sum F d e (fun p => A p q) b q (fun p => h p q)
    have card : Fintype.card Outer = 24 := by norm_num [Fintype.card_perm,Nat.factorial]
    simp only [r,sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_ofNat]
  simp only [charge,aligned_eq (h _ _),sum_sub_distrib,mul_sub,tr,point_sum,rt,
    matrix_sum F A b h,value_eq F e,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

end Comparison.Relabel

namespace Comparison.Normalize
open Marks Enum11 Relabel Record Flags

theorem compression : Compression := by
  intro j _ b s complete
  rw [orders_eq s]
  exact charge_sum (scene (raw j) s.val) _ (encodes (raw j) s)
    (fun p q => pull (host j b) (place s p q)) b (shows_host s j b complete)

theorem k7 : 2231 / 100000000000 ≤ Catalogue.c7 :=
  bound compression

theorem k7_limit :
    ∃ C : ℝ, Filter.Tendsto Catalogue.minimum Filter.atTop (nhds C) ∧
      2231 / 100000000000 ≤ C :=
  ⟨Catalogue.c7, Catalogue.limit, k7⟩

#print axioms compression
#print axioms k7
#print axioms k7_limit
end Comparison.Normalize
