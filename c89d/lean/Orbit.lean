module
public import Cover89
public import Root5

/- Relabelling and diagonal erasure for the finite score checks. -/
@[expose] public noncomputable section
namespace Comparison.Cover89
open Flags Catalogue Box89
open scoped Classical

variable {I J : Type} {n : ℕ}

def erase (a : Graph I) : Graph I := fun i j => if i = j then false else a i j

theorem erased {a : G n} (ha : Catalogue.Symmetric a) : Simple (erase a) := by
  constructor
  · intro i j; by_cases e : i = j
    · rw [e]
    simp [erase,e,Ne.symm e,ha i j]
  · intro i; simp [erase]

theorem pull_erase (a : Graph I) {v : J → I} (hv : Function.Injective v) :
    erase (pull a v) = pull (erase a) v := by
  funext i j
  simp [erase,pull,hv.eq_iff]

def clean (r : Row I) : Row I := {r with fn := fun a => r.fn (erase a)}

theorem clean_eval (r : Row I) (a : Graph I) :
    (clean r).value a = r.value (erase a) := by
  have h₁ : Function.Injective (left (T := Fin r.t) (M := Fin r.m)) := by
    intro x y h
    cases x <;> cases y <;> simp_all [left]
  have h₂ : Function.Injective (right (T := Fin r.t) (M := Fin r.m)) := by
    intro x y h
    cases x <;> cases y <;> simp_all [right]
  dsimp only [clean,Row.value,product]
  rw [pull_erase _ h₁,pull_erase _ h₂,pull_erase _ r.order.injective]

theorem clean_sos (l : List (Row I)) (a : Graph I) :
    sos (l.map clean) a = sos l (erase a) := by
  simp [sos,Function.comp_def,clean_eval]

def OnReps (r : Array ℕ) (f : G n → ℝ) : Prop :=
  ∃ l : List (Row (Fin n)), ∀ j < r.size,
    let a := graph n (r[j]?.getD 0)
    0 ≤ ∑ σ : Equiv.Perm (Fin n), (f (pull a σ) - sos l (pull a σ))

theorem of_cover {f : G n → ℝ} {r : Array ℕ} (h : Covers n r)
    (off : ∀ a, f (erase a) = f a) (ok : OnReps r f) : Checks f := by
  obtain ⟨l,hl⟩ := ok
  refine ⟨l.map clean, ?_⟩
  intro a ha
  obtain ⟨i,hi,π,e⟩ := h _ (erased ha)
  let g := graph n (r[i]?.getD 0)
  let w (σ : Equiv.Perm (Fin n)) := f (pull g σ) - sos l (pull g σ)
  have hw : 0 ≤ ∑ σ, w σ := hl i hi
  rw [← Equiv.sum_comp (Equiv.mulLeft π) w] at hw
  apply hw.trans
  refine Finset.sum_le_sum fun σ _ => le_of_eq ?_
  rw [clean_sos,← off (pull a σ),pull_erase _ σ.injective,e]
  rfl

theorem full_same {k : ℕ} (a a' : Graph I)
    (e : ∀ i j, i ≠ j → a i j = a' i j)
    (f : Fin k → I) (hf : Function.Injective f) :
    full a f ↔ full a' f := by
  constructor <;> intro h i j hij
  · rw [← e _ _ (hf.ne hij)]; exact h i j hij
  · rw [e _ _ (hf.ne hij)]; exact h i j hij

theorem first_same (k r : ℕ) (a a' : G (k+r))
    (e : ∀ i j, i ≠ j → a i j = a' i j) :
    firstClique k r a = firstClique k r a' := by
  unfold firstClique
  rw [full_same a a' e _ (fun i j h => Sum.inl.inj (finSumFinEquiv.injective h))]

theorem price_off (m d : ℝ) (a : G 7) : price m d (erase a) = price m d a := by
  unfold price
  rw [first_same 5 2 (erase a) a (fun i j h => by simp [erase,h]),
      first_same 7 0 (inv (erase a)) (inv a) (fun i j h => by simp [erase,inv,h])]
theorem six_off (a : G 8) : six (erase a) = six a := by
  unfold six
  rw [first_same 6 2 (erase a) a (fun i j h => by simp [erase,h]),
      first_same 6 2 (inv (erase a)) (inv a) (fun i j h => by simp [erase,inv,h])]

theorem catalogue_of_reps
    (a : OnReps (reps 7) (price 1 A)) (b : OnReps (reps 7) (price 2 B))
    (d : OnReps (reps 8) six) (m : Checks RootData.score11) {C : ℝ}
    (h : Filter.Tendsto minimum Filter.atTop (nhds C)) :
    2231/100000000000 ≤ C :=
  RootData.record_of_four_checks (of_cover seven (price_off _ _) a)
    (of_cover seven (price_off _ _) b) (of_cover eight six_off d) m h

#print axioms catalogue_of_reps
end Comparison.Cover89
