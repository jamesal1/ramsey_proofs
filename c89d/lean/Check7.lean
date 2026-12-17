module
public import Seven89
meta import Fast89
meta import Seven89

@[expose] public section
namespace Comparison.Seven
open Cover89 Box89 Flags
set_option maxHeartbeats 2000000 in
theorem compiled_eq (d : Data) (m t : ℤ) (g : List ℕ) :
    check7 d m t perms g = certify d m t g := by
  rfl

theorem check_one : check7 data₁ 1 14554831 perms (reps 7).toList = true := by
  native_decide
theorem check_two : check7 data₂ 2 26244875 perms (reps 7).toList = true := by
  native_decide

theorem first : OnReps (reps 7) (price 1 A) := by
  have h := check_one
  rw [compiled_eq] at h
  simpa only [A,Int.cast_one,Int.cast_ofNat] using valid h
theorem second : OnReps (reps 7) (price 2 B) := by
  have h := check_two
  rw [compiled_eq] at h
  simpa only [B,Int.cast_ofNat] using valid h

theorem after_seven (d : OnReps (reps 8) six) (m : Checks RootData.score11)
    {C : ℝ} (h : Filter.Tendsto Catalogue.minimum Filter.atTop (nhds C)) :
    2231/100000000000 ≤ C :=
  catalogue_of_reps first second d m h

#print axioms after_seven
end Comparison.Seven
