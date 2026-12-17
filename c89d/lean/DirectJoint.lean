module
public import FastJoint
public import PairMoments
meta import FastJoint
meta import PairMoments

@[expose] public section
namespace Comparison.Numeric.Direct
open Gram

theorem replayed : replay (Gram.orders 7) = true := by native_decide

#print axioms replayed
end Comparison.Numeric.Direct
