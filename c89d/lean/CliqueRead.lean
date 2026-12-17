module
public import Outsiders

/- Pointwise products in the last five, six or seven clique positions.
Each previous position contributes exactly one edge to the next pin. -/
@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

def group5 (a : Host) (i : Bool) (q : I → ℝ) :=
  (q 2) * (
  (q 3 * tone i (bit a) (front7 2) (front7 3)) * (
  (q 4 * tone i (bit a) (front7 2) (front7 4) * tone i (bit a) (front7 3) (front7 4)) * (
  (q 5 * tone i (bit a) (front7 2) (front7 5) * tone i (bit a) (front7 3) (front7 5) * tone i (bit a) (front7 4) (front7 5)) * (
  (q 6 * tone i (bit a) (front7 2) (front7 6) * tone i (bit a) (front7 3) (front7 6) * tone i (bit a) (front7 4) (front7 6) * tone i (bit a) (front7 5) (front7 6)) * (1)))))

def group6 (a : Host) (i : Bool) (q : I → ℝ) :=
  (q 1) * (
  (q 2 * tone i (bit a) (front7 1) (front7 2)) * (
  (q 3 * tone i (bit a) (front7 1) (front7 3) * tone i (bit a) (front7 2) (front7 3)) * (
  (q 4 * tone i (bit a) (front7 1) (front7 4) * tone i (bit a) (front7 2) (front7 4) * tone i (bit a) (front7 3) (front7 4)) * (
  (q 5 * tone i (bit a) (front7 1) (front7 5) * tone i (bit a) (front7 2) (front7 5) * tone i (bit a) (front7 3) (front7 5) * tone i (bit a) (front7 4) (front7 5)) * (
  (q 6 * tone i (bit a) (front7 1) (front7 6) * tone i (bit a) (front7 2) (front7 6) * tone i (bit a) (front7 3) (front7 6) * tone i (bit a) (front7 4) (front7 6) * tone i (bit a) (front7 5) (front7 6)) * (1))))))

def group7 (a : Host) (i : Bool) (q : I → ℝ) :=
  (q 0) * (
  (q 1 * tone i (bit a) (front7 0) (front7 1)) * (
  (q 2 * tone i (bit a) (front7 0) (front7 2) * tone i (bit a) (front7 1) (front7 2)) * (
  (q 3 * tone i (bit a) (front7 0) (front7 3) * tone i (bit a) (front7 1) (front7 3) * tone i (bit a) (front7 2) (front7 3)) * (
  (q 4 * tone i (bit a) (front7 0) (front7 4) * tone i (bit a) (front7 1) (front7 4) * tone i (bit a) (front7 2) (front7 4) * tone i (bit a) (front7 3) (front7 4)) * (
  (q 5 * tone i (bit a) (front7 0) (front7 5) * tone i (bit a) (front7 1) (front7 5) * tone i (bit a) (front7 2) (front7 5) * tone i (bit a) (front7 3) (front7 5) * tone i (bit a) (front7 4) (front7 5)) * (
  (q 6 * tone i (bit a) (front7 0) (front7 6) * tone i (bit a) (front7 1) (front7 6) * tone i (bit a) (front7 2) (front7 6) * tone i (bit a) (front7 3) (front7 6) * tone i (bit a) (front7 4) (front7 6) * tone i (bit a) (front7 5) (front7 6)) * (1)))))))

variable {a : Host} {b : Bool}

theorem tone_front (h : Front a b) (i : Bool) (x y : I) (ne : x ≠ y) :
    tone i (bit a) (front7 x) (front7 y) = if i = b then 1 else 0 := by
  cases i <;> cases b <;> simp [tone,bit,opp,h _ _ ne]

theorem group5_eq (h : Front a b) (i : Bool) (q : I → ℝ) :
    group5 a i q = if i = b then q 2 * (q 3 * (q 4 * (q 5 * (q 6 * (1))))) else 0 := by
  by_cases he : i = b <;>
    simp (disch := decide) only [group5,tone_front h,he,ite_true,ite_false,
      mul_zero,mul_one]

theorem group6_eq (h : Front a b) (i : Bool) (q : I → ℝ) :
    group6 a i q = if i = b then q 1 * (q 2 * (q 3 * (q 4 * (q 5 * (q 6 * (1)))))) else 0 := by
  by_cases he : i = b <;>
    simp (disch := decide) only [group6,tone_front h,he,ite_true,ite_false,
      mul_zero,mul_one]

theorem group7_eq (h : Front a b) (i : Bool) (q : I → ℝ) :
    group7 a i q = if i = b then q 0 * (q 1 * (q 2 * (q 3 * (q 4 * (q 5 * (q 6 * (1))))))) else 0 := by
  by_cases he : i = b <;>
    simp (disch := decide) only [group7,tone_front h,he,ite_true,ite_false,
      mul_zero,mul_one]

def insideEdge (a : Host) (i j : I) := bit a (front7 i) (front7 j)
def crossEdge (a : Host) (i : I) (u : U) := bit a (front7 i) (back4 u)
def reverseEdge (a : Host) (u : U) (i : I) := bit a (back4 u) (front7 i)
def linkEdge (a : Host) (u v : U) := bit a (back4 u) (back4 v)

set_option maxHeartbeats 1500000

theorem five (a : Host) :
    evaluate nestFive (pull a p_nestFive) =
      (1*insideEdge a 0 1 * ((1*crossEdge a 0 0*crossEdge a 1 0*1) *
      group5 a true (fun j => 1*insideEdge a 0 j*insideEdge a 1 j)) * 1) * 1 := by
  rfl

theorem six (a : Host) :
    evaluate nestSix (pull a p_nestSix) =
      (1*crossEdge a 0 0 * group6 a true
        (fun j => 1*insideEdge a 0 j*(1-reverseEdge a 0 j)) * 1) * 1 := by
  rfl

theorem seven (a : Host) :
    evaluate nestSeven (pull a p_nestSeven) =
      (group7 a false (fun j => 1*reverseEdge a 0 j) * 1) * 1 := by
  rfl

theorem reduce_red (a : Host) :
    evaluate twoRed (pull a p_twoRed) =
    insideEdge a 0 1 * ((
      (3984334688014/10^12 *
        ((1*crossEdge a 0 0*1 + 1*crossEdge a 0 0*(1-crossEdge a 1 0)*1 + (-56/100)) *
         (1*crossEdge a 0 1*1 + 1*crossEdge a 0 1*(1-crossEdge a 1 1)*1 + (-56/100)))) *
      group5 a true (fun j => 1*insideEdge a 0 j*insideEdge a 1 j)) * 1) := by
  rfl

theorem reduce_blue (a : Host) :
    evaluate twoBlue (pull a p_twoBlue) =
    linkEdge a 0 1 * ((
      (3013409216036/10^12 + (-27762054705/10^12) * (1*linkEdge a 0 2*linkEdge a 1 2*1)) *
      group7 a false (fun j => 1*reverseEdge a 0 j*reverseEdge a 1 j)) * 1) := by
  rfl

theorem short_loss (a : Host) :
    evaluate lossSix (pull a p_lossSix) =
    ((30/9 + (-25/9)*(1*linkEdge a 0 1*1)) *
      (1*reverseEdge a 0 0 * ((1*linkEdge a 0 2*crossEdge a 0 2*1) *
        group6 a false (fun j => 1*reverseEdge a 0 j*(1-insideEdge a 0 j))))) * 1 := by
  rfl

theorem long_loss (a : Host) :
    evaluate lossSeven (pull a p_lossSeven) =
    ((30/9 + (-25/9)*(1*linkEdge a 0 1*1)) *
      (1*linkEdge a 0 2 *
        group7 a false (fun j => 1*reverseEdge a 0 j*reverseEdge a 2 j))) * 1 := by
  rfl

def rootGraph (a : Host) : RootData.G :=
  pull a (Fin.cases (front7 0) back4)

theorem anchor (a : Host) :
    evaluate (anchored RootData.correction) a =
      (group6 a true (fun j => 1*insideEdge a 0 j) +
       group6 a false (fun j => 1*(1-insideEdge a 0 j))) *
      ((RootData.entry (rootGraph a) : ℝ) / RootData.den) := by
  have e : (fun i j => decide (bit (rootGraph a) i j = 1)) = rootGraph a := by
    funext i j
    cases h : rootGraph a i j <;> simp [bit,h]
  conv => rhs; arg 2; rw [← e]
  rfl

end Comparison.Relabel
