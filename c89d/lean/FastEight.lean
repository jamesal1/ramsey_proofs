module
public import Fast89

@[expose] public section
namespace Comparison.Eight
open Comparison.Gram Comparison.Seven

structure Data where
  a : Table
  b : Table
  c : Table
  d : Table

def decode (s : String) : Data :=
  let l := s.splitOn "\n"
  let words (i : Nat) := (l[i]?.getD "").splitOn " "
  let part (i : Nat) : Table :=
    let ns := (words i).map (fun x => x.toNat?.getD 0)
    ⟨ns[0]?.getD 0,ns[1]?.getD 0,ns[2]?.getD 0,
    ((words (i+1)).map (fun x => x.toNat?.getD 0)).toArray,
    ((words (i+2)).map (fun x => x.toInt?.getD 0)).toArray⟩
  ⟨part 0,part 3,part 6,part 9⟩

def data := decode (include_str "eight.txt")

@[inline] def key0L (a : H 8) : Nat :=
  (if a 0 1 then 1 else 0) +
  (if a 0 2 then 2 else 0) +
  (if a 1 2 then 4 else 0) +
  (if a 0 3 then 8 else 0) +
  (if a 1 3 then 16 else 0) +
  (if a 2 3 then 32 else 0)
@[inline] def key0R (a : H 8) : Nat :=
  (if a 4 5 then 1 else 0) +
  (if a 4 6 then 2 else 0) +
  (if a 5 6 then 4 else 0) +
  (if a 4 7 then 8 else 0) +
  (if a 5 7 then 16 else 0) +
  (if a 6 7 then 32 else 0)
@[inline] def key2L (a : H 8) : Nat :=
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
@[inline] def key2R (a : H 8) : Nat :=
  (if a 0 1 then 1 else 0) +
  (if a 0 5 then 2 else 0) +
  (if a 1 5 then 4 else 0) +
  (if a 0 6 then 8 else 0) +
  (if a 1 6 then 16 else 0) +
  (if a 5 6 then 32 else 0) +
  (if a 0 7 then 64 else 0) +
  (if a 1 7 then 128 else 0) +
  (if a 5 7 then 256 else 0) +
  (if a 6 7 then 512 else 0)
@[inline] def key4L (a : H 8) : Nat :=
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
@[inline] def key4R (a : H 8) : Nat :=
  (if a 0 1 then 1 else 0) +
  (if a 0 2 then 2 else 0) +
  (if a 1 2 then 4 else 0) +
  (if a 0 3 then 8 else 0) +
  (if a 1 3 then 16 else 0) +
  (if a 2 3 then 32 else 0) +
  (if a 0 6 then 64 else 0) +
  (if a 1 6 then 128 else 0) +
  (if a 2 6 then 256 else 0) +
  (if a 3 6 then 512 else 0) +
  (if a 0 7 then 1024 else 0) +
  (if a 1 7 then 2048 else 0) +
  (if a 2 7 then 4096 else 0) +
  (if a 3 7 then 8192 else 0) +
  (if a 6 7 then 16384 else 0)
@[inline] def key6L (a : H 8) : Nat :=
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
  (if a 4 5 then 16384 else 0) +
  (if a 0 6 then 32768 else 0) +
  (if a 1 6 then 65536 else 0) +
  (if a 2 6 then 131072 else 0) +
  (if a 3 6 then 262144 else 0) +
  (if a 4 6 then 524288 else 0) +
  (if a 5 6 then 1048576 else 0)
@[inline] def key6R (a : H 8) : Nat :=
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
  (if a 4 5 then 16384 else 0) +
  (if a 0 7 then 32768 else 0) +
  (if a 1 7 then 65536 else 0) +
  (if a 2 7 then 131072 else 0) +
  (if a 3 7 then 262144 else 0) +
  (if a 4 7 then 524288 else 0) +
  (if a 5 7 then 1048576 else 0)

@[inline] def cost (A B C D : Lookup) (a : H 8) : Int :=
  10^24 * (if ready 6 2 a true then 1 else 0) -
    A.fn (key0L a) (key0R a) - B.fn (key2L a) (key2R a) -
    C.fn (key4L a) (key4R a) - D.fn (key6L a) (key6R a)

def grid (g : Nat) : Vector (Vector Bool 8) 8 :=
  Vector.ofFn fun i => Vector.ofFn fun j => edgeBit g i.val j.val

@[noinline] def join (l r : Task Bool) := l.get && r.get

def batch (p : Nat → Bool) : Nat → List Nat → Bool
  | 0, xs => xs.all p
  | n+1, xs =>
    let k := xs.length / 2
    let l := Task.spawn fun _ => batch p n (xs.take k)
    let r := Task.spawn fun _ => batch p n (xs.drop k)
    join l r

def check8 (d : Data) (ps : List (Vector (Fin 8) 8)) (hosts : List Nat) : Bool :=
  let A := d.a.prepare
  let B := d.b.prepare
  let C := d.c.prepare
  let D := d.d.prepare
  batch (fun g =>
    let e := grid g
    0 ≤ (ps.map (fun σ =>
      let a := fun i j => (e.get (σ.get i)).get (σ.get j)
      cost A B C D a + cost A B C D (fun i j => !(a i j)) -
        8280981029 * 4000000000)).sum) 5 hosts

end Comparison.Eight
