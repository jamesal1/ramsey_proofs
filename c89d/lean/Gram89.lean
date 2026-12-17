module
public import Orbit
public import Fast89

/- Compute a block diagonal Gram matrix directly from integer rows.
   Memoization has a pointwise proof and needs no trusted input data. -/
@[expose] public section
namespace Comparison.Gram
open Flags
variable {α : Type} {n : ℕ}

namespace Table

theorem kernel_eq (d : Table) (u v : ℕ) : d.kernel u v =
    ∑ i : d.Index, d.component i (d.idx u) * d.component i (d.idx v) := by
  rw [Fintype.sum_prod_type]
  simp only [kernel,prepare,products,Vector.get,List.sum_ofFn,component]
  rw [Finset.sum_eq_single (d.block (d.idx u))]
  · by_cases e : d.block (d.idx u) = d.block (d.idx v)
    · simp [e]; rfl
    · simp [e]
  · intro b _ ne; simp [ne]
  · simp

end Table

variable {I : Type} {t m : ℕ}
structure Layout (I : Type) (t m : ℕ) where
  order : (Fin t ⊕ Fin m ⊕ Fin m) ≃ I
  key : Graph (Fin t ⊕ Fin m) → ℕ

def pickL (l : Layout I t m) (a : Graph I) :=
  l.key (pull (pull a l.order) left)
def pickR (l : Layout I t m) (a : Graph I) :=
  l.key (pull (pull a l.order) right)

noncomputable def row (d : Table) (l : Layout I t m) (D : ℝ) (i : d.Index) : Row I :=
  ⟨t,m,l.order,fun a => d.component i (d.idx (l.key a)) / D⟩

noncomputable def rows (d : Table) (l : Layout I t m) (D : ℝ) :=
  (Finset.univ.toList.map (row d l D))

theorem sos_eq (d : Table) (l : Layout I t m) (D : ℝ) (a : Graph I) :
    sos (rows d l D) a = (d.kernel (pickL l a) (pickR l a) : ℝ) / D^2 := by
  simp only [rows,sos,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset,
    Table.kernel_eq,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [row,Row.value,product,pickL,pickR,Int.cast_mul]
  rw [div_mul_div_comm, ← sq D, div_eq_mul_inv]
  rfl

theorem sos_append (l l' : List (Row I)) (a : Graph I) :
    sos (l ++ l') a = sos l a + sos l' a := by simp [sos]

-- Build the permutation list by adjoining the image of zero. Cache
-- each resulting map so repeated edge queries cost one array lookup.
def orders : (n : ℕ) → List (Fin n → Fin n)
  | 0 => [id]
  | n+1 =>
    (List.ofFn fun i : Fin (n+1) =>
      (orders n).map (fun f => (Fin.cases i
        (fun j => Equiv.swap 0 i (f j).succ)))).flatten

theorem orders_eq {M : Type} [AddCommMonoid M] (n : ℕ) (f : (Fin n → Fin n) → M) :
    ((orders n).map f).sum = ∑ σ : Equiv.Perm (Fin n), f σ := by
  induction n with
  | zero =>
    rw [orders,List.map_singleton,List.sum_singleton,Fintype.sum_unique]
    congr 1
  | succ n ih =>
    rw [orders,List.map_flatten,List.sum_flatten]
    simp only [List.map_map,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm
      (fun σ : Equiv.Perm (Fin (n+1)) => f σ),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    funext j
    cases j using Fin.cases <;> simp
end Comparison.Gram
