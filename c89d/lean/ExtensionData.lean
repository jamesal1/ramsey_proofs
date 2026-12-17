module
public import FastCover
meta import FastCover

@[expose] public section
namespace Comparison.Extend

def hosts := readRows (include_str "hosts11.txt")
def steps := readRows (include_str "steps11.txt")
def reps : Nat → Array Nat
  | 0 => #[2097151]
  | n+1 => hosts[n]?.getD #[]
def hints (n : Nat) := steps[n]?.getD #[]

theorem transitions : (List.range 4).all (fun j =>
    check (7+j) (reps j) (reps (j+1)) (hints j)) := by
  native_decide

theorem size : (reps 4).size = 396944 := by native_decide

#print axioms transitions
end Comparison.Extend
