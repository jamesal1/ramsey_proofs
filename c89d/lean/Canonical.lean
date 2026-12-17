module
public import DirectJoint

/- Remove the optimized vector representation and recover an equality
over the full stabilizer of the two canonical miss masks. -/
@[expose] public section
namespace Comparison.Numeric.Direct
open Gram

def stabilizer (y z : ℕ) :=
  Finset.univ.filter (fun p : Equiv.Perm (Fin 7) => legal p y z)

theorem sum_filter (y z : ℕ) (ps : List Order) (f : Order → ℤ) :
    ((ps.filter (fun p => legal p y z)).map f).sum =
      (ps.map (fun p => if legal p y z then f p else 0)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h : legal p y z <;> simp [h,ih]

theorem sum_stabilizer (y z : ℕ) (f : Order → ℤ) :
    (((Gram.orders 7).filter (fun p => legal p y z)).map f).sum =
      ∑ p ∈ stabilizer y z, f p := by
  rw [sum_filter,Gram.orders_eq,stabilizer,Finset.sum_filter]

theorem count (y z : ℕ) :
    ((actions (Gram.orders 7) y z).length : ℤ) = ↑(stabilizer y z).card := by
  have h := sum_stabilizer y z (fun _ => 1)
  simpa [actions] using h

def col (p : Order) (u : Fin 31) (l : Fin 4) :=
  4 * masks.idxOf (move p (mask u)) + l.val

theorem entry_sum (g : Mat) (b y z : ℕ) (i r : Fin 31) (l m : Fin 4) :
    total g b (actions (Gram.orders 7) y z) i r l m =
      ∑ p ∈ stabilizer y z, g b (col p i l) (col p r m) := by
  rw [total,actions,List.map_map,sum_stabilizer]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [col,cols,Vector.get]

theorem canonical {j k u e b : ℕ} (hb : ((j,k,u,e),b) ∈ blocks)
    (i r : Fin 31) (l m : Fin 4) :
    let y := (prefixMasks j k u).1
    let z := (prefixMasks j k u).2
    let S := stabilizer y z
    0 < S.card ∧ (S.card : ℤ) *
      jointPay scores.shared y z (mask i) (mask r) j k u e l.val m.val =
        (if j == k then (1:ℤ) else 2) * (Z/10^24) *
          ∑ p ∈ S, (matrix 4) b (col p i l) (col p r m) := by
  have ht := List.all_eq_true.mp replayed _ hb
  change checkPrefix (matrix 4) (joint (matrix 4)) (Gram.orders 7) (j,k,u,e) b = true at ht
  simp only [checkPrefix] at ht
  have h := of_decide_eq_true ht
  dsimp only
  constructor
  · have hn := h.1
    exact_mod_cast (show (0:ℤ) < ↑(stabilizer (prefixMasks j k u).1 (prefixMasks j k u).2).card by
      rw [← count]; exact_mod_cast hn)
  · rw [← count,← entry_sum]
    exact h.2 i r l m

#print axioms canonical
end Comparison.Numeric.Direct
