module
public import Flags
public import Mathlib.GroupTheory.Perm.Fin
meta import Flags
meta import Mathlib.GroupTheory.Perm.Fin

/- A vertex-extension cover. The file contains proposed representatives
   and a target index and permutation for each one-vertex extension.
   Neither uniqueness nor canonicality is required for soundness. -/
@[expose] public section
namespace Comparison.Cover89
open Flags

abbrev G (n : ℕ) := Graph (Fin n)
variable {n : ℕ}
def graph (n g : ℕ) : G n := fun i j =>
  let a := min i.val j.val
  let b := max i.val j.val
  i != j && g.testBit (b*(b-1)/2+a)

def addVertex (g : G n) (v : Fin n → Bool) : G (n+1) :=
  Fin.cases (Fin.cases false v) (fun i => Fin.cases (v i) (g i))

def adr (v : Fin n → Bool) : ℕ := ∑ i, if v i then 2^i.val else 0

def perm (k : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((k >>> (3*i.val)) % 8) % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

def entryOK (g : G n) (v : Fin n → Bool) (dest : Array ℕ) (k : ℕ) : Bool :=
  let j := k >>> 24
  let σ := perm (n := n) k
  let a := addVertex g v
  let b := graph (n+1) (dest[j]?.getD 0)
  decide (j < dest.size ∧ ∀ i l, (σ i = σ l → i = l) ∧ a i l = b (σ i) (σ l))

def testStep (n : ℕ) (src dest hints : Array ℕ) : Bool :=
  (List.range src.size).all (fun i =>
    decide (∀ v : Fin n → Bool, entryOK (graph n (src[i]?.getD 0)) v dest
      (hints[i*2^n+adr v]?.getD 0) = true))

def Simple (a : G n) : Prop := Catalogue.Symmetric a ∧ ∀ i, a i i = false

def Covers (n : ℕ) (R : Array ℕ) : Prop :=
  ∀ a : G n, Simple a → ∃ i < R.size, ∃ σ : Equiv.Perm (Fin n),
    a = pull (graph n (R[i]?.getD 0)) σ

theorem zero : Covers 0 #[0] := by
  intro a _
  refine ⟨0, by decide, Equiv.refl _, ?_⟩
  funext i
  exact Fin.elim0 i

theorem next {src dest hints : Array ℕ} (prior : Covers n src)
    (ok : testStep n src dest hints) : Covers (n+1) dest := by
  intro a ha
  have hsub : Simple (pull a Fin.succ) := ⟨fun i j => ha.1 _ _,fun i => ha.2 _⟩
  obtain ⟨i,hi,σ,hσ⟩ := prior _ hsub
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
  let k := hints[i*2^n+adr v]?.getD 0
  let π := perm (n := n) k
  have h := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi)) v
  have good : (k >>> 24) < dest.size ∧ ∀ j l, (π j = π l → j = l) ∧
      addVertex g v j l = graph (n+1) (dest[k >>> 24]?.getD 0) (π j) (π l) :=
    of_decide_eq_true h
  have bij : Function.Bijective π :=
    (Fintype.bijective_iff_injective_and_card π).mpr ⟨fun j l => (good.2 j l).1,rfl⟩
  refine ⟨k >>> 24,good.1,τ.trans (Equiv.ofBijective π bij),?_⟩
  rw [e]
  funext j l
  exact (good.2 (τ j) (τ l)).2

def file := (include_str "cover.txt").splitOn "\n"
def line (i : ℕ) := (((file[i]?.getD "").trimAscii.toString.splitOn " ").map
  (fun w => w.toNat?.getD 0)).toArray
def reps : ℕ → Array ℕ
  | 0 => #[0]
  | m+1 => line (2*m)
def hints (n : ℕ) := line (2*n+1)

theorem early : (List.range 7).all (fun n => testStep n (reps n) (reps (n+1)) (hints n)) := by
  native_decide

theorem covered (n : ℕ) (hn : n ≤ 7) : Covers n (reps n) := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    exact next (ih (by omega)) (List.all_eq_true.mp early n (List.mem_range.mpr hn))

theorem seven : Covers 7 (reps 7) := covered 7 le_rfl

theorem eight : Covers 8 (reps 8) :=
  next (hints := hints 7) seven (by native_decide)

theorem sizes : (reps 7).size = 1044 ∧ (reps 8).size = 12346 := by native_decide

#print axioms eight
end Comparison.Cover89
