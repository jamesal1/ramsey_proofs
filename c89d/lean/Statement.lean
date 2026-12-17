module
public import Compression

/- Statement in terms of unordered seven-sets. Diagonal entries of
the symmetric Boolean matrix are immaterial since i and j differ. -/
@[expose] public noncomputable section
namespace RamseySeven
open Filter

def graphMinimum (n : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ colour : Fin n → Fin n → Bool,
    (∀ i j, colour i j = colour j i) ∧ d =
      (((Finset.univ : Finset (Fin n)).powersetCard 7).filter
        (fun S => ∃ t : Bool, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → colour i j = t)).card /
        (n.choose 7 : ℝ)}

open Comparison.Catalogue in
theorem graphMinimum_eq : graphMinimum = minimum := by
  funext n
  unfold graphMinimum minimum Comparison.Catalogue.Symmetric density Comparison.Catalogue.sets monoSet
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro colour
  apply and_congr_right
  intro _
  refine iff_of_eq (congrArg (fun s : Finset (Finset (Fin n)) =>
    d = (s.card : ℝ) / (n.choose 7 : ℝ)) ?_)
  ext S
  simp only [Finset.mem_filter]

theorem lower_bound :
    ∃ c : ℝ, Tendsto graphMinimum atTop (nhds c) ∧ (2231 : ℝ) / 100000000000 ≤ c := by
  rw [graphMinimum_eq]
  exact Comparison.Normalize.k7_limit

#print axioms lower_bound
end RamseySeven
