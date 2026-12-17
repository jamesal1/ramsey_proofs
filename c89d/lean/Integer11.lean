module
public import Record
public import FastScore
meta import FastScore
meta import Record

/- A separate exact integer replay of the compressed score on all
representatives. Compression.lean relates this to the ordered tests. -/
@[expose] public section
namespace Comparison.Numeric
open Record

def scores := prepare Data89.rows RootData.table
def codes := Extend.reps 4

theorem checked : verify Data89.rows RootData.table codes = true := by
  native_decide

theorem nonnegative (j : ℕ) (hj : j < codes.size) :
    0 ≤ amount scores (codes[j]?.getD 0) := by
  have h := checked
  rw [verify,Eight.batch_eq] at h
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

#print axioms nonnegative
end Comparison.Numeric
