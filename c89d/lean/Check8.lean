module
public import Eight89
public import Check7
public import Limit89
meta import Eight89
meta import FastEight

@[expose] public section
namespace Comparison.Eight
open Cover89 Flags Catalogue

theorem check_six : check8 data perms (reps 8).toList = true := by
  native_decide

theorem third : OnReps (reps 8) six := valid check_six

theorem small : SmallGraphs :=
  small_of_checks (of_cover seven (price_off _ _) Seven.first)
    (of_cover seven (price_off _ _) Seven.second) (of_cover eight six_off third)

theorem after_eight (m : Checks RootData.score11) : 2231/100000000000 ≤ c7 :=
  Seven.after_seven third m limit

#print axioms after_eight
end Comparison.Eight
