module
public import Eight89
public import FastCover
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.BinaryRec

/- Start with a specified red clique. An untrusted witness is sufficient
for each one-vertex extension. The map need not preserve the old mark. -/
@[expose] public section
namespace Comparison.Extend
open Flags
variable {n j : ℕ}

theorem bits (v : Fin n → Bool) : ∃ m < 2^n, ∀ u, m.testBit u.val = v u := by
  induction n with
  | zero => exact ⟨0,by decide,fun u => u.elim0⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih (v ∘ Fin.succ)
    refine ⟨Nat.bit (v 0) k,?_,?_⟩
    · rw [pow_succ]
      cases v 0 <;> simp [Nat.bit] <;> omega
    · intro u
      cases u using Fin.cases with
      | zero => exact Nat.testBit_bit_zero _ _
      | succ i => exact (Nat.testBit_bit_succ _ _ _).trans (h i)

def tail7 (j : ℕ) (i : Fin 7) : Fin (7+j) := ⟨i.val+j,by omega⟩
def Covers (j : ℕ) (R : Array ℕ) : Prop :=
  ∀ a : G (7+j), Cover89.Simple a → Catalogue.full a (tail7 j) →
    ∃ i < R.size, ∃ σ : Equiv.Perm (Fin (7+j)),
      a = pull (graph (7+j) (R[i]?.getD 0)) σ

theorem start : Covers 0 #[2097151] := by
  have eq : ∀ i l : Fin 7, graph 7 2097151 i l = decide (i ≠ l) := by decide
  intro a ha hf
  refine ⟨0,by decide,Equiv.refl _,?_⟩
  change a = graph 7 2097151
  funext i l
  rw [eq]
  by_cases ne : i = l
  · simp [ne,ha.2]
  · rw [decide_eq_true ne]
    exact hf i l ne

theorem step {src dest hints : Array ℕ} (prior : Covers j src)
    (ok : check (7+j) src dest hints) : Covers (j+1) dest := by
  let n := 7+j
  intro a ha hf
  have hsub : Cover89.Simple (pull a Fin.succ) := ⟨fun i k => ha.1 _ _, fun i => ha.2 _⟩
  obtain ⟨i,hi,σ,hσ⟩ := prior _ hsub (fun u w ne => hf u w ne)
  let g := graph n (src[i]?.getD 0)
  let v (j : Fin n) := a 0 (σ.symm j).succ
  let τ : Equiv.Perm (Fin (n+1)) := Equiv.Perm.decomposeFin.symm (0,σ)
  have e : a = pull (addVertex g v) τ := by
    funext j l
    cases j using Fin.cases <;> cases l using Fin.cases
    · simp [τ,pull,addVertex,ha.2]
    · simp [τ,pull,addVertex,v]
    · rw [ha.1]; simp [τ,pull,addVertex,v]
    · rename_i j l
      have eq := congrFun (congrFun hσ j) l
      simpa [τ,pull,addVertex,g] using eq

  obtain ⟨m,hm,hv⟩ := bits v
  let k := hints[i*2^n+m]?.getD 0
  let π := perm (n := n) k
  rw [check,Eight.batch_eq] at ok
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
    m (List.mem_range.mpr hm)
  have good : (k >>> 44) < dest.size ∧ ∀ j l, (π j = π l → j = l) ∧
      addVertex g v j l = graph (n+1) (dest[k >>> 44]?.getD 0) (π j) (π l) := by
    have he : (fun u : Fin n => m.testBit u.val) = v := funext hv
    unfold entryOK at h
    dsimp only at h
    rw [he] at h
    exact of_decide_eq_true h
  have bij : Function.Bijective π :=
    (Fintype.bijective_iff_injective_and_card π).mpr ⟨fun j l => (good.2 j l).1,rfl⟩
  refine ⟨k >>> 44,good.1,τ.trans (Equiv.ofBijective π bij),?_⟩
  rw [e]
  funext j l
  exact (good.2 (τ j) (τ l)).2


end Comparison.Extend
