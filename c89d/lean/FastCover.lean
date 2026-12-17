module
public import FastEight

@[expose] public section
namespace Comparison.Extend
open Seven Eight

abbrev G := H
@[inline] def graph (n g : Nat) : G n := fun i j =>
  let a := min i.val j.val
  let b := max i.val j.val
  i != j && g.testBit (b*(b-1)/2+a)

@[inline] def addVertex (g : G n) (v : Fin n → Bool) : G (n+1) :=
  Fin.cases (Fin.cases false v) (fun i => Fin.cases (v i) (g i))


variable {n : Nat}
def perm (k : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((k >>> (4*i.val)) % 16) % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

def entryOK (g : G n) (mask : Nat) (dest : Array Nat) (k : Nat) : Bool :=
  let j := k >>> 44
  let σ := perm (n := n) k
  let a := addVertex g (fun i => mask.testBit i.val)
  let b := graph (n+1) (dest[j]?.getD 0)
  decide (j < dest.size ∧ ∀ i l, (σ i = σ l → i = l) ∧ a i l = b (σ i) (σ l))

def check (n : Nat) (src dest hints : Array Nat) : Bool :=
  batch (fun i => (List.range (2^n)).all fun mask =>
    entryOK (graph n (src[i]?.getD 0)) mask dest
      (hints[i*2^n+mask]?.getD 0)) 5 (List.range src.size)

def readRows (s : String) : Array (Array Nat) :=
  ((s.trimAscii.toString.splitOn "\n").map fun line =>
    ((line.trimAscii.toString.splitOn " ").map fun x => x.toNat?.getD 0).toArray).toArray

end Comparison.Extend
