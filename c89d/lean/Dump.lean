import Integer11

/- Optional diagnostic only. The proofs do not read this output. -/
open Comparison.Numeric

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one output path")
  IO.FS.withFile path .write fun f => do
    let d := scores
    for g in codes do
      f.putStrLn (toString (amount d g))
