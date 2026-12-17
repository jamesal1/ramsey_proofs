module
public import ToneRead

/- The triangular transition table retains just the ordered report
pairs. A report in the reverse order gives zero. -/
@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

open Orthant Forms

def slot (x y : ℕ) := (if x = 0 then 0 else if x = 1 then 3 else if x = 2 then 5 else 6) + y
def pay (r : List ℤ) (x y : ℕ) : ℤ := if x ≤ y then r[slot x y]?.getD 0 else 0

def pickReport (j : V) (x y : B) : ℝ :=
  if x.val + 2*y.val = j.val then 1 else 0

theorem report_pick (i : Bool) (j : V) (a : Rel (Two ⊕ Fin 1)) (x y : B)
    (hx : tone i a (.inl Tests.s) (.inr 0) = (x.val:ℝ))
    (hy : tone i a (.inl Tests.t) (.inr 0) = (y.val:ℝ)) :
    report i j a = pickReport j x y := by
  have flip (u v) : tone (!i) a u v = 1-tone i a u v := by cases i <;> simp [tone,opp]
  have e (b : Bool) (z : Two) :
      tone b (sub (sub a bindPos) Sum.inl) (some z) none = tone b a (.inl z) (.inr 0) := by
    cases b <;> rfl
  simp only [report,massTest,summation,fresh,gate,restrict,unit,e,const,fixed]
  fin_cases j <;> norm_num [flip,hx,hy,pickReport] <;>
    fin_cases x <;> fin_cases y <;> norm_num

def selectPay (r : List ℤ) (x y : V) : ℝ :=
  let z (k : ℕ) (a b : V) := co r k *
    ((if x = a then (1:ℝ) else 0) * (if y = b then 1 else 0))
  (z 0 0 0 + z 1 0 1 + (z 2 0 2 + z 3 0 3)) +
    (z 4 1 1 + z 5 1 2 + (z 6 1 3 + z 7 2 2 + (z 8 2 3 + z 9 3 3)))

set_option maxHeartbeats 1500000 in
theorem select_pay (r : List ℤ) (x y : V) :
    selectPay r x y = (pay r x.val y.val : ℝ) / 10^12 := by
  fin_cases x <;> fin_cases y <;> norm_num [selectPay,pay,co,slot]

def makeV (x y : B) : V := ⟨x.val + 2*y.val,by omega⟩
theorem pickV (x y : B) (j : V) :
    pickReport j x y = if makeV x y = j then 1 else 0 := by
  simp [pickReport,Fin.ext_iff,makeV]

theorem read_u (i : Bool) (r : List ℤ) (a : Rel (Two ⊕ Fin 2)) (x y z w : B)
    (hx : tone i a (.inl Tests.s) (.inr 0) = (x.val:ℝ))
    (hy : tone i a (.inl Tests.t) (.inr 0) = (y.val:ℝ))
    (hz : tone i a (.inl Tests.s) (.inr 1) = (z.val:ℝ))
    (hw : tone i a (.inl Tests.t) (.inr 1) = (w.val:ℝ)) :
    uTest i r a = (pay r (x.val+2*y.val) (z.val+2*w.val) : ℝ) / 10^12 := by
  let l := sub a (Sum.map id (fun j => finSumFinEquiv (Sum.inl j : Fin 1 ⊕ Fin 1)))
  let d := sub a (Sum.map id (fun j => finSumFinEquiv (Sum.inr j : Fin 1 ⊕ Fin 1)))
  have h (j : V) : report i j l = pickReport j x y :=
    report_pick _ _ _ _ _ (by cases i <;> exact hx) (by cases i <;> exact hy)
  have g (j : V) : report i j d = pickReport j z w :=
    report_pick _ _ _ _ _ (by cases i <;> exact hz) (by cases i <;> exact hw)
  unfold l at h
  unfold d at g
  simp only [uTest,Tests.plus,linear,Tests.times,h,g,pickV]
  exact select_pay r (makeV x y) (makeV z w)

end Comparison.Relabel
