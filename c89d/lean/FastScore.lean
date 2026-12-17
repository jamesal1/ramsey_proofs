module
public import FastCover
public import Std.Data.HashMap

/- Exact evaluation of the compressed eleven-position certificate. -/
@[expose] public section
namespace Comparison.Numeric
open Gram

structure Mat where
  width : Nat
  lookup : Lookup

def Mat.fn (A : Mat) (b u v : Nat) : Int :=
  A.lookup.fn (b*A.width+u) (b*A.width+v)

instance : CoeFun Mat (fun _ => Nat → Nat → Nat → Int) := ⟨Mat.fn⟩

def matrices := (include_str "squares11.txt").splitOn "\n" |>.toArray

def table (i : Nat) : Table :=
  let metaLine := ((matrices[2*i]?.getD "").splitOn " ").map (fun x => x.toNat?.getD 0)
  let B := metaLine[0]?.getD 0
  let D := metaLine[1]?.getD 0
  let H := metaLine[2]?.getD 0
  let factors := (((matrices[2*i+1]?.getD "").trimAscii.toString.splitOn " ").map
    (fun x => x.toInt?.getD 0)).toArray
  ⟨B-1,D-1,H,Array.range (B*D),factors⟩

@[noinline] def matrix (i : Nat) : Mat :=
  let d := table i
  let g := d.prepare
  ⟨d.width+1,g⟩

def size (a : Nat) := ((List.range 7).filter (fun j => a.testBit j)).length
def sizes := ((List.range 128).map size).toArray
@[inline] def count (a : Nat) := sizes[a]?.getD 0
@[inline] def digit (a j : Nat) := (a >>> j) % 2

-- Generate split and joint prefix indices in lexicographic order.
abbrev Prefix := Nat × Nat × Nat × Nat
def types (pool : List Nat) : List Prefix :=
  pool.flatMap fun j => pool.flatMap fun k => (List.range 8).flatMap fun u =>
    if j ≤ k && k+u ≤ 7 && 7 ≤ j+k+u then [(j,k,u,0),(j,k,u,1)] else []

def prefixCode (j k u e : Nat) := ((j*8+k)*8+u)*2+e

def indexOf (pool : List Nat) : Array Nat :=
  (types pool).zipIdx.foldl (fun arr ⟨⟨j,k,u,e⟩,i⟩ =>
    arr.setIfInBounds (prefixCode j k u e) i) (Array.replicate 1024 1024)

def pairIndex := indexOf (List.range 8)
def jointIndex := indexOf [0,5,6]

def masks := ((List.range 128).filter fun v =>
    [0,1,2,7].contains (size v)) ++ [128]

def prefixMasks (j k u : Nat) : Nat × Nat :=
  (2^(7-j)-1,2^u-1 + (2^(7-k-u)-1)*2^(7-j))

-- Four simultaneous membership bits use a common order for both reports.
def orbit (b y z w r l m : Nat) : Nat :=
  let cols := (List.range 7).map fun i =>
    digit y i + 2*digit z i + 4*digit w i + 8*digit r i
  let sent := (if w == 128 then 1 else 0) + (if r == 128 then 2 else 0)
  cols.mergeSort |>.foldl (fun v n => v*16+n) (((4*b+sent)*4+l)*4+m)

abbrev Orbits := Std.HashMap Nat (Int × Nat)
def joint (g : Mat) : Orbits := Id.run do
  let mut cache : Orbits := {}
  for ((j,k,u,_),b) in (types [0,5,6]).zipIdx do
    let (y,z) := prefixMasks j k u
    for (w,v) in masks.zipIdx do
      for (r,t) in masks.zipIdx do
        for l in [0:4] do
          for m in [0:4] do
            let key := orbit b y z w r l m
            let (a,n) := cache.getD key (0,0)
            cache := cache.insert key (a + g b (4*v+l) (4*t+m),n+1)
  return cache

structure Cache where
  singles : Mat
  pivot : Mat
  two : Mat
  fine : Mat
  shared : Orbits
  split : Mat
  transitions : Array (Array Int)
  roots : Array Int

@[noinline] def prepare (rows : List (List Int)) (roots : Array Int) : Cache :=
  ⟨matrix 0,matrix 1,matrix 2,matrix 3,joint (matrix 4),matrix 5,(rows.map List.toArray).toArray,roots⟩

-- All ordinary terms are in units of 1/Z. The margin is compared
-- by cross multiplication after summing over all orders and marks.
def Z : Int := 42 * 9 * 4 * 1000 * 10^24 * 10000 * 5040

@[inline] def sent (a : Nat) := if count a > 2 && a != 127 then 128 else a

def jointPay (g : Orbits) (y z w r j k u e l m : Nat) : Int :=
  let b := jointIndex[prefixCode j k u e]?.getD 1024
  if b ≥ 20 then 0 else
    let (v,n) := g.getD (orbit b y z (sent w) (sent r) l m) (0,0)
    v * (if j == k then 1 else 2) * (Z / 10^24) / n

@[inline] def basic (j : Nat) := if j < 2 then j else max 2 (j-2)
@[inline] def fineId (y z v : Nat) :=
  if count v == 2 then 1+3*count (y &&& v)+count (z &&& v) else 0
@[inline] def splitId (j k u e : Nat) :=
  pairIndex[prefixCode (min j k) (max j k) u e]?.getD 0

-- The masks here encode misses. l and m record the two links from
-- the prefix to each report. The split uses the yz | wr pairing.
def squares (d : Cache) (y z w r j k h e l m wr : Nat) : Int :=
  let u := count (y &&& z)
  let N := count ((127-z) &&& (127-w))
  let scalar := d.singles 0 k h
  let centred := d.singles 1 k h * (7*(N:Int) - (k:Int)*h)
  let pivot := d.pivot j (2*k+e) (2*h+l%2)
  let pair := d.two (16*j+2*k+e) (4*basic h+l) (4*basic (7-count r)+m)
  let fine := if j == 5 && k == 5 then
      d.fine (2*u+e) (4*fineId y z w+l) (4*fineId y z r+m) else 0
  let split := d.split 0 (splitId j k u e) (splitId h (7-count r) (count (w &&& r)) wr)
  (scalar+pivot+pair+fine+split)*(Z/10^24) + centred*(Z/(7*10^24)) +
    jointPay d.shared y z w r j k u e l m

def trans (d : Cache) (y z w j e l : Nat) : Int :=
  ((List.range 7).map fun x =>
    let i := 1 - digit y x
    let u := j-i
    let b := if i == 1 then (if u == 6 then 13 else 2*u+2)
             else (if u == 0 then 0 else 2*u-1)
    let a := 1-digit z x + 2*e
    let c := 1-digit w x + 2*(l%2)
    let t := (if a == 0 then 0 else if a == 1 then 3 else if a == 2 then 5 else 6) + c
    if a ≤ c then (d.transitions[b]?.getD #[])[t]?.getD 0 else 0).sum * (Z/(7*10^12))

-- Sum the two identical affine factors on ordered distinct clique
-- members by subtracting the diagonal from the unrestricted product.
def affine (j k n : Int) :=
  7*(40000*n-11200*(j+k)+21952) -
  100*j*(200*n-56*j) - 100*k*(200*n-56*k) + 10000*n*n -
  (10000*n-5600*(j+k)+21952)

def cost (y z j k e l : Nat) : Int :=
  let v := if j ≥ 2 then j*(7-j) else 0
  let red := (6*(j:Int)-v) * (Z/42)
  let blue := if j == 0 then
      9*(Z/4) - (if e == 0 && k > 0 then
        (7-(k:Int))*(30-25*(1-((l%2:Int))))*(Z/28) else 0)
    else 0
  let n := count ((127-y) &&& (127-z))
  let term := 3984334688014 * affine j k n * (Z/(42*10000*10^12))
  let charge := if j == 0 && k == 0 && e == 0 then
      (if l == 0 then 2985647161331 else 3013409216036) * (Z/10^12)
    else 0
  273248658486 * ((red+blue)/10^12) + 2231*((term+charge)/1000)

structure Mark where
  miss : Array Nat
  edge : Array Nat

def orders : List (Nat × Nat × Nat × Nat) :=
  (List.range 4).flatMap fun i => (List.range 4).flatMap fun j =>
    (List.range 4).flatMap fun k =>
      if i != j && j != k && i != k then [(i,j,k,6-i-j-k)] else []

@[inline] def link (a : Mark) (x y : Nat) := a.edge[x*4+y]?.getD 0

def payoff (d : Cache) (a : Mark) (p : Nat × Nat × Nat × Nat) : Int :=
  let (i,b,c,f) := p
  let y := a.miss[i]?.getD 0
  let z := a.miss[b]?.getD 0
  let w := a.miss[c]?.getD 0
  let r := a.miss[f]?.getD 0
  let j := 7-count y
  let k := 7-count z
  let h := 7-count w
  let e := link a i b
  let l := link a i c + 2*link a b c
  let m := link a i f + 2*link a b f
  trans d y z w j e l - cost y z j k e l -
    squares d y z w r j k h e l m (link a c f)

def root (d : Cache) (a : Mark) : Int :=
  ((List.range 7).map fun x =>
    let hit := fun i => 1-digit (a.miss[i]?.getD 0) x
    let code := hit 0 + 2*hit 1 + 4*link a 0 1 + 8*hit 2 +
      16*link a 0 2 + 32*link a 1 2 + 64*hit 3 + 128*link a 0 3 +
      256*link a 1 3 + 512*link a 2 3
    d.roots[code]?.getD 0).sum * (Z/(7*20000000000000))

def value (d : Cache) (a : Mark) :=
  (orders.map (payoff d a)).sum - 24*root d a

def choose : Nat → List Nat → List (List Nat)
  | 0,_ => [[]]
  | _+1,[] => []
  | n+1,x::xs => (choose n xs).map (x :: ·) ++ choose (n+1) xs

def splits := (choose 7 (List.range 11)).map fun q =>
  (q, (List.range 11).filter (fun x => !(q.contains x)))

def complete (g : Nat) : List Nat → Bool
  | [] => true
  | i::l => l.all (Seven.edgeBit g i) && complete g l

def marking (g : Nat) (q t : List Nat) : Mark :=
  ⟨(t.map (fun x => (q.zipIdx.map fun (v,j) =>
      if Seven.edgeBit g v x then 0 else 2^j).sum)).toArray,
    (t.flatMap fun i => t.map (fun j => if Seven.edgeBit g i j then 1 else 0)).toArray⟩

def amount (d : Cache) (g : Nat) : Int :=
  (splits.map fun (q,t) =>
    if complete g q then
      420000000000000000000000000 * value d (marking g q t) -
        424661131694219687992019 * 24 * Z
    else 0).sum

def verify (rows : List (List Int)) (roots : Array Int) (hosts : Array Nat) : Bool :=
  let d := prepare rows roots
  Eight.batch (fun i => 0 ≤ amount d (hosts[i]?.getD 0)) 5 (List.range hosts.size)

end Comparison.Numeric
