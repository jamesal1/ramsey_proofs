module
public import Tests
@[expose] public noncomputable section
namespace Comparison.Tests
open Sampling Box89 Local89 Forms Data89 Orthant
variable {X I : Type} [Fintype X] (W : Rel X) {p : X → ℝ}

abbrev One := Option Empty
abbrev Two := Option One
def s : Two := some none
def t : Two := none
def empty : Empty → X := Empty.elim
def pair (a b : X) : Two → X := extend (extend empty a) b

def oneEdge (f : Test Two 9) : Test Empty 11 :=
  fresh (fresh (gate (fun a => a s t) f))

theorem run_edge (f : Test Two 9) :
    run W p empty (oneEdge f) = edge W p (fun a b => run W p (pair a b) f) := by
  simp only [oneEdge,run_fresh,run_gate,edge,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change p a * (p b * (W a b * run W p (pair a b) f)) = _
  ring

-- The nested contribution has degree at most ten, so one slot is free.
def redTest (q : Rule I) : Test I 7 :=
  summation q (plus (times (massTest (next q true)) (clique true 5 (next q true)))
    (clique true 6 (next q false)))
def lossTest (q : Rule I) : Test I 8 :=
  summation q (plus (times (massTest (next q true)) (clique false 6 (next q false)))
    (linear (-1) (clique false 7 (next q true))))
def tangentTest (q : Rule I) : Test I 1 :=
  plus (const I 1 (30/9)) (linear (-25/9) (massTest q))
def cascadeTest (q : Rule I) : Test I 9 :=
  plus (pad 2 (redTest q)) (linear L (plus (pad 2 (clique false 7 q))
    (linear (-1) (times (tangentTest q) (lossTest q)))))
def nestTest : Test Empty 11 :=
  pad 1 (fresh (cascadeTest (restrict (unit One) none true)))

theorem run_red (hp : Law p) (x : I → X) (q : Rule I) :
    run W p x (redTest q) = redRaw W (wt W p x q) := by
  simp only [redTest, run_sum, run_plus, run_times, run_mass W _ hp, run_clique W _ hp,
    wt_next, tone, ite_true, Bool.false_eq_true, ite_false, redRaw, degree]

theorem run_loss (hp : Law p) (x : I → X) (q : Rule I) :
    run W p x (lossTest q) = lost W (wt W p x q) := by
  simp only [lossTest, run_sum, run_plus, run_times, run_linear, run_mass W _ hp, run_clique W _ hp,
    wt_next, tone, ite_true, Bool.false_eq_true, ite_false, lost, degree,neg_one_mul,sub_eq_add_neg]

theorem run_tangent (hp : Law p) (x : I → X) (q : Rule I) :
    run W p x (tangentTest q) = tangent (mass (wt W p x q)) := by
  rw [tangentTest,run_plus,run_const W x hp,run_linear,run_mass W x hp,tangent]
  ring

theorem run_nest (hp : Law p) : run W p empty nestTest = nestedUpper W p := by
  simp only [nestTest,run_pad W _ hp,run_fresh,cascadeTest,run_plus,run_linear,
    run_red W hp,run_clique W _ hp,run_times,run_tangent W hp,run_loss W hp,wt_restrict,
    wt_unit,tone,ite_true,Bool.false_eq_true,ite_false,neg_one_mul,nestedUpper,cascade,sub_eq_add_neg]
  rfl

def pinS := restrict (unit Two) s true
def pinBoth := restrict pinS t true
def pinCross := restrict pinS t false
def aff : Test Two 1 :=
  plus (plus (massTest pinS) (massTest pinCross)) (const Two 1 (-56/100))
def pTest : Test Two 2 := linear (3984334688014/10^12) (times aff aff)
def betaTest : Test Two 1 := plus (const Two 1 (3013409216036/10^12))
  (linear (-27762054705/10^12) (massTest pinBoth))
def commonTest : Test Empty 11 := oneEdge
  (plus (pad 2 (times pTest (clique true 5 pinBoth)))
    (pad 1 (times betaTest (clique false 7 pinBoth))))

theorem run_common (hp : Law p) :
    run W p empty commonTest = edge W p (commonCharge W p) := by
  rw [commonTest,run_edge]
  congr 1
  funext a b
  simp only [run_plus,run_pad W _ hp,run_times,run_clique W _ hp,pTest,aff,betaTest,
    run_linear,run_const W _ hp,run_mass W _ hp,pinS,pinBoth,pinCross,wt_restrict,
    wt_unit,tone,ite_true,Bool.false_eq_true,ite_false,commonCharge,P,beta,degree,mixed,
    both,cross,show pair a b s = a from rfl,show pair a b t = b from rfl]
  ring

-- The four possible reports of a fresh outsider. The two edge bits
-- are hits relative to the clique colour i.
def report (i : Bool) (j : V) : Test Two 1 :=
  massTest (restrict (restrict (unit Two) s (if j = 1 ∨ j = 3 then i else !i))
    t (if j = 2 ∨ j = 3 then i else !i))

theorem run_report (hp : Law p) (a b : X) (i : Bool) (j : V) :
    run W p (pair a b) (report i j) = reports (tone i W) p a b j := by
  have e : pin (opp W) (pin W p b) a = pin W (pin (opp W) p a) b := pins_comm _ _ _ _ _
  rw [report,run_mass W _ hp,wt_restrict,wt_restrict,wt_unit]
  change mass (pin _ (pin _ p a) b) = _
  cases i <;> fin_cases j <;>
    norm_num [tone,reports,common,mixed,both,cross,e,pins_comm W (opp W) p b a]

def uTest (i : Bool) (r : List ℤ) : Test Two 2 :=
  let z (k : ℕ) (a b : V) := linear (co r k) (times (report i a) (report i b))
  plus (plus (plus (z 0 0 0) (z 1 0 1)) (plus (z 2 0 2) (z 3 0 3)))
    (plus (plus (z 4 1 1) (z 5 1 2)) (plus (plus (z 6 1 3) (z 7 2 2)) (plus (z 8 2 3) (z 9 3 3))))

theorem run_u (hp : Law p) (a b : X) (i : Bool) (k : ℕ) :
    run W p (pair a b) (uTest i (row (idx i k))) = transPay W p a b i k := by
  simp only [uTest,run_plus,run_linear,run_times,run_report W hp,transPay,U,tone]
  ring

def tTest (i : Bool) : Test Two 8 :=
  track i 6 (restrict (unit Two) s i) t (fun k => uTest i (row (idx i k)))
def transferTest := oneEdge (pad 1 (plus (tTest true) (tTest false)))

theorem run_transfer (hp : Law p) : run W p empty transferTest = Tsum W p := by
  rw [transferTest,run_edge,Tsum]
  congr 1
  funext a b
  simp only [run_pad W _ hp,run_plus,tTest,run_track,wt_restrict,wt_unit,run_u W hp,tone,
    ite_true,Bool.false_eq_true,ite_false,transition,show pair a b s = a from rfl,
    show pair a b t = b from rfl]

def oneColor : Test Empty 11 :=
  plus (plus transferTest (linear (-κ) nestTest)) (linear (-c) commonTest)

theorem run_oneColor (hp : Law p) : run W p empty oneColor = upperPay W p := by
  rw [oneColor,run_plus,run_plus,run_transfer W hp,run_linear,run_linear,run_nest W hp,
    run_common W hp,upperPay]
  ring
end Comparison.Tests
