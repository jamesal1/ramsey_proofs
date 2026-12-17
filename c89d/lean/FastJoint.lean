module
public import FastScore

/- Replay each matrix entry by the actual permutation average, independent
of the histogram algorithm used in the main integer checker. -/
@[expose] public section
namespace Comparison.Numeric.Direct

abbrev Order := Fin 7 → Fin 7
def move (p : Order) (v : Nat) : Nat :=
  if v == 128 then 128 else
    (List.ofFn fun i : Fin 7 => digit v (p i).val * 2^i.val).sum

def legal (p : Order) (y z : Nat) : Bool :=
  move p y == y && move p z == z

def mask (i : Fin 31) := masks[i.val]?.getD 128

def cols (p : Order) : Vector Nat 31 :=
  Vector.ofFn fun i => 4 * masks.idxOf (move p (mask i))

def actions (ps : List Order) (y z : Nat) :=
  (ps.filter (fun p => legal p y z)).map cols

def total (g : Mat) (b : Nat) (vs : List (Vector Nat 31))
    (u v : Fin 31) (l m : Fin 4) : Int :=
  (vs.map (fun a => g b (a.get u + l.val) (a.get v + m.val))).sum

def checkPrefix (g : Mat) (o : Orbits) (ps : List Order)
    (p : Prefix) (b : Nat) : Bool :=
  let (j,k,u,e) := p
  let (y,z) := prefixMasks j k u
  let vs := actions ps y z
  let d := (if j == k then (1:Int) else 2) * (Z / 10^24)
  decide (0 < vs.length ∧ ∀ i r : Fin 31, ∀ l m : Fin 4,
    vs.length * jointPay o y z (mask i) (mask r) j k u e l.val m.val =
      d * total g b vs i r l m)

def blocks := (types [0,5,6]).zipIdx
def replay (ps : List Order) : Bool :=
  let g := matrix 4
  let o := joint g
  blocks.all fun p => checkPrefix g o ps p.1 p.2

end Comparison.Numeric.Direct
