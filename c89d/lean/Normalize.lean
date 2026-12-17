module
public import Joint

/- From the ordered host comparison to a single marked configuration.
The first seven positions are fixed as a clique before simplifying
the margin and converting the square witnesses to matrix products. -/
@[expose] public noncomputable section
open scoped Classical
namespace Comparison.Normalize
open Flags Support Marks Align Record Enum11 Witness

def Front (a : Host) (b : Bool) :=
  ∀ i j : Fin 7, i ≠ j → a (front7 i) (front7 j) = b

theorem front_mark (j : ℕ) (b : Bool) (s : ↥selections)
    (h : Numeric.complete (raw j) s.val.1) (p : Small) (q : Outer) :
    Front (pull (host j b) (arrangement (Bridge.markOf s) p q)) b := by
  have e := (translate_list j b s.property).mp h
  intro u v ne
  rw [pull,on_left,on_left]
  let a := leftSide (Bridge.markOf s)
  exact e _ (a (p u)).property _ (a (p v)).property
    (fun t => ne (p.injective (a.injective (Subtype.ext t))))

variable {a : Host} {b : Bool}

theorem full_indicator (h : Front a b) :
    firstClique 7 4 a + firstClique 7 4 (Catalogue.inv a) = 1 := by
  have e : Catalogue.monoTuple a front7 := by
    cases b
    · right
      intro i j ne
      simp [Catalogue.inv,h i j ne]
    · left; exact h
  change Catalogue.yes (Catalogue.full a front7) +
    Catalogue.yes (Catalogue.full (Catalogue.inv a) front7) = 1
  rw [← Catalogue.two]
  simp [Catalogue.yes,e]

theorem ready {t m : ℕ} (s : Shape t m) (h : Front a b) :
    ok s (sideL s a) := by
  intro i j ne
  change a (s.place (.inl (s.q i))) (s.place (.inl (s.q j))) =
    a (s.place (.inl (s.q 0))) (s.place (.inl (s.q 1)))
  rw [s.first,s.first,s.first,s.first,h i j ne.ne,h 0 1 (by decide)]

def matrixTerms (a : Host) : ℝ :=
  let leftReport := read (sideL single a)
  let rightReport := read (sideR single a)
  dot (Numeric.table 0) (scalar leftReport) (scalar rightReport) +
  dot (Numeric.table 0) ((centered 0) leftReport) ((centered 0) rightReport) +
  dot (Numeric.table 0) ((centered 1) leftReport) ((centered 1) rightReport) +
  dot (Numeric.table 0) ((centered 2) leftReport) ((centered 2) rightReport) +
  dot (Numeric.table 0) ((centered 3) leftReport) ((centered 3) rightReport) +
  dot (Numeric.table 0) ((centered 4) leftReport) ((centered 4) rightReport) +
  dot (Numeric.table 0) ((centered 5) leftReport) ((centered 5) rightReport) +
  dot (Numeric.table 0) ((centered 6) leftReport) ((centered 6) rightReport) +
  dot (Numeric.table 1) (pivot leftReport) (pivot rightReport) +
  dot (Numeric.table 2) (two leftReport) (two rightReport) +
  dot (Numeric.table 3) (fine leftReport) (fine rightReport) +
  dot (Numeric.table 4) ((shared false) leftReport) ((shared false) rightReport) +
  dot (Numeric.table 4) ((shared true) leftReport) ((shared true) rightReport) +
  dot (Numeric.table 5) (splitPair (sideL paired a)) (splitPair (sideR paired a))

theorem matrix_terms (h : Front a b) : sos Witness.rows a = matrixTerms a := by
  have hs := ready single h
  have hp := ready paired h
  simp only [Witness.rows, Gram.sos_append,gram single _ _ a hs,gram paired _ _ a hp,
    Function.comp_def,matrixTerms]

theorem lookup (k b x y : ℕ) (u v : ℝ) :
    dot (Numeric.table k) ⟨b,x,u⟩ ⟨b,y,v⟩ =
      u * v * ((Numeric.matrix k b x y : ℤ) : ℝ) / 10^24 := rfl

def charge (a : Host) : ℝ :=
  aligned a + aligned (Catalogue.inv a) -
    Tests.evaluate (Tests.anchored RootData.correction) a - matrixTerms a

theorem ordered (h : Front a b) : residual Witness.rows a = charge a - margin := by
  rw [Record.residual,paid,full_indicator h,matrix_terms h,charge]
  ring

def compressed (j : ℕ) (s : ↥selections) :=
  Numeric.value Numeric.scores (Numeric.marking (raw j) s.val.1 s.val.2)

def Compression : Prop :=
  ∀ j < Numeric.codes.size, ∀ b : Bool, ∀ s : ↥selections,
    Numeric.complete (raw j) s.val.1 →
    (Numeric.Z : ℝ) * ordersAt charge (host j b) (Bridge.markOf s) =
      5040 * (compressed j s : ℝ)

theorem normalization (j : ℕ) (b : Bool) (s : ↥selections)
    (h : Numeric.complete (raw j) s.val.1) :
    ordersAt (residual Witness.rows) (host j b) (Bridge.markOf s) =
      ordersAt charge (host j b) (Bridge.markOf s) - 5040*24*margin := by
  unfold ordersAt
  have e (p : Small) (q : Outer) := ordered (front_mark j b s h p q)
  simp only [e,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

theorem identity (h : Compression) : Bridge.Identity Witness.rows := by
  intro j hj b s hs
  have eq := h j hj b s hs
  rw [normalization j b s hs,Bridge.scale]
  change _ = 5040 * (↑(420000000000000000000000000 * compressed j s -
    424661131694219687992019 * 24 * Numeric.Z : ℤ) : ℝ)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,margin]
  linear_combination 420000000000000000000000000 * eq

theorem bound (h : Compression) : 2231/100000000000 ≤ Catalogue.c7 :=
  Witness.bound (identity h)

#print axioms bound
end Comparison.Normalize
