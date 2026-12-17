module
public import Data89
meta import Data89
@[expose] public section
namespace Comparison.Local89
open Orthant Forms Data89

def cost := rat 2231 1000
def budget := rat (49 * 424661131694219687992019) (100 * 420000000000000000000000000)
theorem ev_cost (x : V → ℝ) : ev x cost = c := by
  rw [cost,ev_rat _ _ (by decide)]; norm_num [c]
theorem ev_budget (x : V → ℝ) : ev x budget = 49/100*margin := by
  rw [budget,ev_rat _ _ (by decide)]; norm_num [margin]

-- Cell zero has no hits. For 1..12 the odd index has i = 0.
-- Cell 13 has seven hits, so the marked member must be hit.
def hit (n : ℕ) : Bool := n != 0 && (n%2 == 0 || n == 13)
def row (n : ℕ) := rows[n]?.getD []
def trans (r : List ℤ) : Form :=
  let z := plus simplex
  let b (k : ℕ) (a b : V) := prod (coeff r k) (prod (coord a) (coord b))
  z (z (z (b 0 0 0) (b 1 0 1)) (z (b 2 0 2) (b 3 0 3)))
    (z (z (b 4 1 1) (b 5 1 2)) (z (z (b 6 1 3) (b 7 2 2)) (z (b 8 2 3) (b 9 3 3))))

noncomputable def U (r : List ℤ) (x : V → ℝ) : ℝ :=
  co r 0*x 0*x 0 + co r 1*x 0*x 1 + co r 2*x 0*x 2 + co r 3*x 0*x 3 +
  co r 4*x 1*x 1 + co r 5*x 1*x 2 + co r 6*x 1*x 3 + co r 7*x 2*x 2 +
  co r 8*x 2*x 3 + co r 9*x 3*x 3

theorem ev_trans {x : V → ℝ} (h : Valid simplex x) (r : List ℤ) :
    ev x (trans r) = U r x := by
  simp only [trans,ev_plus h,ev_prod,coord,ev_atom,ev_coeff,U]
  ring

def localForm (n : ℕ) :=
  let z := plus simplex
  let (a,b,d,e) : V × V × V × V := if hit n then (1,3,2,3) else (0,2,0,1)
  let X := z (coord a) (coord b)
  let Y := z (coord d) (coord e)
  let penalty := if n = 0 then quart simplex weight Y (coord 1)
    else if n = 2 then quart simplex weight X (coord 1) else rat 0 1
  z budget (z (z (quart simplex moment0 X (coord (if hit n then 1 else 2)))
    (quart simplex moment1 Y (coord (if hit n then 2 else 1))))
    (z (neg (prod cost penalty)) (neg (trans (row n)))))

def localTest (n : ℕ) : Bool := verify (plans[n]?.getD "") (localForm n)
theorem cells : (List.range 14).all localTest = true := by native_decide

noncomputable def G (n : ℕ) (x : V → ℝ) : ℝ :=
  let X := if hit n then x 1 + x 3 else x 0 + x 2
  let Y := if hit n then x 2 + x 3 else x 0 + x 1
  Q moment0 X (if hit n then x 1 else x 2) +
    Q moment1 Y (if hit n then x 2 else x 1) -
    c * (if n = 0 then Q weight Y (x 1) else if n = 2 then Q weight X (x 1) else 0) -
    U (row n) x

set_option maxHeartbeats 800000 in
theorem local_eq {x : V → ℝ} (h : Valid simplex x) (n : ℕ) :
    ev x (localForm n) = 49/100*margin + G n x := by
  have z : ev x (rat 0 1) = 0 := by rw [ev_rat _ _ (by decide)]; norm_num
  by_cases a : hit n = true <;>
    simp only [localForm, G, a, Bool.false_eq_true, ite_true, ite_false,
      ev_plus h,ev_budget,ev_quart h,ev_neg,ev_prod,ev_cost,ev_trans h,coord,
      ev_atom,apply_ite (ev x), z, sub_eq_add_neg,add_assoc]

theorem local_bound (n : ℕ) (hn : n < 14) (x : V → ℝ)
    (hx : ∀ i, 0 ≤ x i) (one : x 0+x 1+(x 2+x 3)=1) :
    -(49/100)*margin ≤ G n x := by
  have a := List.all_eq_true.mp cells n (List.mem_range.mpr hn)
  unfold localTest at a
  have b := verified a hx
  rw [local_eq (simplex_valid one)] at b
  linarith only [b]

#print axioms local_bound
end Comparison.Local89
