module
public import Align
public import Orbit

/- Tests use only edges between different positions. This is necessary
even when two iid positions have the same underlying vertex label. -/
@[expose] public noncomputable section
namespace Comparison.Safe
open Tests Flags Catalogue RootData
variable {I J : Type} {m n : ℕ} {i : Bool}

def Same (a b : Rel I) := ∀ x y, x ≠ y → a x y = b x y
def Good (f : Rel I → ℝ) := ∀ a b, Same a b → f a = f b
variable {q : Rule I} {u v : Test I m} {f : Rel I → ℝ}

theorem sub_same {a b : Rel I} (h : Same a b) {g : J → I} (hg : Function.Injective g) :
    Same (sub a g) (sub b g) := fun _ _ e => h _ _ (hg.ne e)

theorem constant (r : ℝ) : Good (const I n r) := fun _ _ _ => rfl
theorem add (h : Good u) (k : Good v) : Good (plus u v) :=
  fun a b e => congrArg₂ (· + ·) (h a b e) (k a b e)
theorem scale (r : ℝ) (h : Good u) : Good (linear r u) :=
  fun a b e => congrArg (r * ·) (h a b e)

theorem map_inj {α β γ δ : Type} {u : α → β} {v : γ → δ}
    (hu : Function.Injective u) (hv : Function.Injective v) : Function.Injective (Sum.map u v) := by
  intro x y h
  cases x <;> cases y <;> simp_all [hu.eq_iff,hv.eq_iff]

theorem mult {w : Test I n} (h : Good u) (k : Good w) : Good (times u w) := by
  intro a b e
  exact congrArg₂ (· * ·)
    (h _ _ (sub_same e (map_inj Function.injective_id
      (finSumFinEquiv.injective.comp Sum.inl_injective))))
    (k _ _ (sub_same e (map_inj Function.injective_id
      (finSumFinEquiv.injective.comp Sum.inr_injective))))

theorem extend_test (n : ℕ) (h : Good u) : Good (pad n u) := mult h (constant 1)

theorem new_pos {w : Test (Option I) m} (h : Good w) : Good (fresh w) := by
  intro a b e
  refine h _ _ (sub_same e ?_)
  intro x y ht
  rcases x with (_|x)|x <;> rcases y with (_|y)|y <;> simp_all [bindPos]
  exact Fin.succ_ne_zero _ ht.symm

theorem gate_test (h : Good f) (k : Good u) : Good (gate f u) :=
  fun a b e => congrArg₂ (· * ·) (h _ _ (sub_same e Sum.inl_injective)) (k a b e)

theorem summ {w : Test (Option I) m} (h : Good q) (k : Good w) : Good (summation q w) :=
  new_pos (gate_test h k)
theorem mass (h : Good q) : Good (massTest q) := summ h (constant _)
theorem one : Good (unit I) := fun _ _ _ => rfl

theorem edge (i : Bool) {x y : I} (hne : x ≠ y) :
    Good (fun a => tone i a x y) := by
  intro a b e
  cases i <;> simp [tone,opp,e _ _ hne]
theorem pin_test (x : I) (i : Bool) (h : Good q) : Good (restrict q x i) :=
  fun a b e => congrArg₂ (· * ·) (h a b e) (edge i (Option.some_ne_none _) a b e)
theorem more (i : Bool) (h : Good q) : Good (next q i) := by
  apply pin_test
  intro a b e
  refine h _ _ (sub_same e ?_)
  intro x y h
  cases x <;> cases y <;> simp_all

theorem cl (i : Bool) (n : ℕ) (h : Good q) : Good (clique i n q) := by
  induction n generalizing I with
  | zero => exact constant _
  | succ n ih => rw [clique]; exact summ h (ih (more _ h))

theorem tr (i : Bool) (n : ℕ) (y : I) {r : ℕ → Test I m} (h : Good q)
    (k : ∀ l, Good (r l)) : Good (track i n q y r) := by
  induction n generalizing I with
  | zero => exact k 0
  | succ n ih =>
    rw [track]
    have hg : Good (fun a => tone i a (some y) none) := edge i (Option.some_ne_none _)
    have hc : Good (fun a => 1 - tone i a (some y) none) :=
      fun a b e => congrArg (1 - ·) (hg a b e)
    have hr (l : ℕ) : Good (rename some (r l)) :=
      fun a b e => k l _ _ (sub_same e (map_inj (Option.some_injective _) Function.injective_id))
    exact summ h (add (gate_test hg (ih _ (more _ h) (fun l => hr (l+1))))
      (gate_test hc (ih _ (more _ h) hr)))


theorem paired {w : Test Two 9} (h : Good w) : Good (oneEdge w) :=
  new_pos (new_pos (gate_test (edge true (x := s) (y := t) (by decide)) h))

theorem reports (b : Bool) (j : Fin 4) : Good (report b j) :=
  mass (pin_test _ _ (pin_test _ _ one))

theorem pay (b : Bool) (r : List ℤ) : Good (uTest b r) := by
  unfold uTest
  dsimp only
  repeat' first | apply add | apply scale | apply mult | apply reports

theorem tracked (b : Bool) : Good (tTest b) :=
  tr _ _ _ (pin_test _ _ one) (fun _ => pay _ _)

theorem nested : Good nestTest := by
  unfold nestTest cascadeTest redTest lossTest tangentTest
  repeat' first | apply constant | apply one | apply more | apply pin_test | apply mass | apply cl | apply summ | apply extend_test | apply new_pos | apply add | apply scale | apply mult

theorem common : Good commonTest := by
  unfold commonTest pTest betaTest aff pinBoth pinCross pinS
  repeat' first | apply paired | apply extend_test | apply add | apply mult | apply scale | apply mass | apply cl | apply constant | apply pin_test | apply one

theorem color : Good oneColor :=
  add (add (paired (extend_test _ (add (tracked _) (tracked _)))) (scale _ nested)) (scale _ common)

theorem corr : Good correction := by
  intro a b e
  have h (u v : Fin 5) (ne : u ≠ v) := e (pos u) (pos v) ((show Function.Injective pos by decide).ne ne)
  unfold correction entry RootData.code
  simp only [h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide),h 0 3 (by decide),h 1 3 (by decide),h 2 3 (by decide),h 0 4 (by decide),h 1 4 (by decide),h 2 4 (by decide),h 3 4 (by decide)]

theorem anchor : Good (anchored correction) :=
  new_pos (mult (add (cl _ _ (pin_test _ _ one)) (cl _ _ (pin_test _ _ one))) corr)

theorem same_eval {a b : Support.Host} (e : ∀ x y, x ≠ y → a x y = b x y)
    {w : Test Empty 11} (h : Good w) : evaluate w a = evaluate w b := by
  apply h
  apply sub_same
  · intro x y ne; simp [bit,e x y ne]
  · intro x y ht
    rcases x with x|x <;> rcases y with y|y
    · exact x.elim
    · exact x.elim
    · exact y.elim
    · exact congrArg Sum.inr ht

theorem same_score {a b : Support.Host} (e : ∀ x y, x ≠ y → a x y = b x y) :
    score11 a = score11 b := by
  have ec : ∀ x y, x ≠ y → inv a x y = inv b x y := by
    intro x y ne; simp [inv,e x y ne]
  rw [score11,score11,raw11,raw11,same_eval e color,same_eval ec color,
    Cover89.first_same 7 4 a b e,Cover89.first_same 7 4 _ _ ec,same_eval e anchor]

#print axioms same_score

end Comparison.Safe
