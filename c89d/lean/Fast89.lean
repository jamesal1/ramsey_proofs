module

/- Pure Lean integer computation, compiled by Lake for native evaluation.
   Gram89 and Seven89 prove the semantics of these functions. -/
@[expose] public section
namespace Comparison.Gram
structure Lookup where
  fn : Nat → Nat → Int

structure Table where
  blocks : Nat
  width : Nat
  height : Nat
  flags : Array Nat
  factors : Array Int

namespace Table
abbrev B (d : Table) := Fin (d.blocks+1)
abbrev C (d : Table) := Fin (d.width+1)
abbrev R (d : Table) := Fin d.height
abbrev Index (d : Table) := d.B × d.R

def vec (d : Table) (b : d.B) (i : d.C) (r : d.R) : Int :=
  d.factors[((b.val*(d.width+1)+i.val)*d.height+r.val)]?.getD 0

def block (d : Table) (v : Nat) : d.B :=
  ⟨(v/(d.width+1)) % (d.blocks+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def col (d : Table) (v : Nat) : d.C :=
  ⟨v % (d.width+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def idx (d : Table) (code : Nat) := d.flags[code]?.getD 0

def component (d : Table) (i : d.Index) (v : Nat) : Int :=
  if i.1 = d.block v then d.vec i.1 (d.col v) i.2 else 0

def products (d : Table) :
    Vector (Vector (Vector Int (d.width+1)) (d.width+1)) (d.blocks+1) :=
  Vector.ofFn (fun b => Vector.ofFn (fun i => Vector.ofFn (fun j =>
    (List.ofFn (fun k : d.R => d.vec b i k * d.vec b j k)).sum)))

@[noinline] def prepare (d : Table) : Lookup :=
  let cache := d.products
  ⟨fun u v =>
    let a := d.idx u
    let b := d.idx v
    if d.block a = d.block b then
      ((cache.get (d.block a)).get (d.col a)).get (d.col b) else 0⟩

def kernel (d : Table) := d.prepare.fn


end Table
end Comparison.Gram
namespace Comparison.Seven
open Comparison.Gram

structure Data where
  a : Table
  b : Table
  c : Table

def decode (s : String) : Data :=
  let l := s.splitOn "\n"
  let words (i : Nat) := (l[i]?.getD "").splitOn " "
  let part (i : Nat) : Table :=
    let ns := (words i).map (fun x => x.toNat?.getD 0)
    ⟨ns[0]?.getD 0,ns[1]?.getD 0,ns[2]?.getD 0,
    ((words (i+1)).map (fun x => x.toNat?.getD 0)).toArray,
    ((words (i+2)).map (fun x => x.toInt?.getD 0)).toArray⟩
  ⟨part 0,part 3,part 6⟩

def data₁ := decode (include_str "seven1.txt")
def data₂ := decode (include_str "seven2.txt")


abbrev H (n : Nat) := Fin n → Fin n → Bool
def ready (k r : Nat) (a : H (k+r)) (z : Bool) : Bool :=
  decide (∀ i j : Fin k, i ≠ j → a (Fin.castAdd r i) (Fin.castAdd r j) = z)
@[inline] def key1L (a : H 7) : Nat :=
  (if a 0 1 then 1 else 0) +
  (if a 0 2 then 2 else 0) +
  (if a 1 2 then 4 else 0) +
  (if a 0 3 then 8 else 0) +
  (if a 1 3 then 16 else 0) +
  (if a 2 3 then 32 else 0)
@[inline] def key1R (a : H 7) : Nat :=
  (if a 0 4 then 1 else 0) +
  (if a 0 5 then 2 else 0) +
  (if a 4 5 then 4 else 0) +
  (if a 0 6 then 8 else 0) +
  (if a 4 6 then 16 else 0) +
  (if a 5 6 then 32 else 0)
@[inline] def key3L (a : H 7) : Nat :=
  (if a 0 1 then 1 else 0) +
  (if a 0 2 then 2 else 0) +
  (if a 1 2 then 4 else 0) +
  (if a 0 3 then 8 else 0) +
  (if a 1 3 then 16 else 0) +
  (if a 2 3 then 32 else 0) +
  (if a 0 4 then 64 else 0) +
  (if a 1 4 then 128 else 0) +
  (if a 2 4 then 256 else 0) +
  (if a 3 4 then 512 else 0)
@[inline] def key3R (a : H 7) : Nat :=
  (if a 0 1 then 1 else 0) +
  (if a 0 2 then 2 else 0) +
  (if a 1 2 then 4 else 0) +
  (if a 0 5 then 8 else 0) +
  (if a 1 5 then 16 else 0) +
  (if a 2 5 then 32 else 0) +
  (if a 0 6 then 64 else 0) +
  (if a 1 6 then 128 else 0) +
  (if a 2 6 then 256 else 0) +
  (if a 5 6 then 512 else 0)
@[inline] def key5L (a : H 7) : Nat :=
  (if a 0 1 then 1 else 0) +
  (if a 0 2 then 2 else 0) +
  (if a 1 2 then 4 else 0) +
  (if a 0 3 then 8 else 0) +
  (if a 1 3 then 16 else 0) +
  (if a 2 3 then 32 else 0) +
  (if a 0 4 then 64 else 0) +
  (if a 1 4 then 128 else 0) +
  (if a 2 4 then 256 else 0) +
  (if a 3 4 then 512 else 0) +
  (if a 0 5 then 1024 else 0) +
  (if a 1 5 then 2048 else 0) +
  (if a 2 5 then 4096 else 0) +
  (if a 3 5 then 8192 else 0) +
  (if a 4 5 then 16384 else 0)
@[inline] def key5R (a : H 7) : Nat :=
  (if a 0 1 then 1 else 0) +
  (if a 0 2 then 2 else 0) +
  (if a 1 2 then 4 else 0) +
  (if a 0 3 then 8 else 0) +
  (if a 1 3 then 16 else 0) +
  (if a 2 3 then 32 else 0) +
  (if a 0 4 then 64 else 0) +
  (if a 1 4 then 128 else 0) +
  (if a 2 4 then 256 else 0) +
  (if a 3 4 then 512 else 0) +
  (if a 0 6 then 1024 else 0) +
  (if a 1 6 then 2048 else 0) +
  (if a 2 6 then 4096 else 0) +
  (if a 3 6 then 8192 else 0) +
  (if a 4 6 then 16384 else 0)

@[inline] def edgeBit (g i j : Nat) : Bool :=
  let a := min i j
  let b := max i j
  i != j && g.testBit (b*(b-1)/2+a)

@[inline] def value (A B C : Lookup) (m t : Int) (a : H 7) : Int :=
  10^16 * ((if ready 5 2 a true then 1 else 0) +
    m * (if ready 7 0 a false then 1 else 0)) - 10^4*t -
    A.fn (key1L a) (key1R a) - B.fn (key3L a) (key3R a) - C.fn (key5L a) (key5R a)

def check7 (d : Data) (m t : Int) (ps : List (Vector (Fin 7) 7)) (hosts : List Nat) : Bool :=
  let A := d.a.prepare
  let B := d.b.prepare
  let C := d.c.prepare
  hosts.all fun g =>
    0 ≤ (ps.map (fun σ => value A B C m t
          (fun i j => edgeBit g (σ.get i).val (σ.get j).val))).sum

end Comparison.Seven
