module
public import Root5

/- Support of an ordered test. Read the first k drawn positions even
when there are extra draws after the clique (as in track). -/
@[expose] public noncomputable section
namespace Comparison.Support
open Tests Flags Catalogue
variable {I : Type} {m k : ℕ} {i : Bool} {q : Rule I}

def front (m : ℕ) (j : Fin k) : Fin (m+k) := ⟨j.val,by omega⟩

structure Fits (i : Bool) (k : ℕ) (q : Rule I) (a : Rel (I ⊕ Fin (m+k))) : Prop where
  pin : ∀ u : Fin k, q (sub a (extend Sum.inl (.inr (front m u)))) ≠ 0
  edge : ∀ u v : Fin k, u < v →
    tone i a (.inr (front m u)) (.inr (front m v)) ≠ 0

theorem begin_fits {a : Rel (I ⊕ Fin (m+(k+1)))}
    (lead : q (sub (sub a bindPos) Sum.inl) ≠ 0)
    (tail : Fits (m := m) i k (next q i) (sub a bindPos)) :
    Fits (m := m) i (k+1) q a := by
  constructor
  · intro u
    cases u using Fin.cases with
    | zero =>
      have h : bindPos ∘ Sum.inl = extend (Sum.inl : I → I ⊕ Fin (m+k+1)) (.inr 0) := by
        funext x; cases x <;> rfl
      change q (sub a (bindPos ∘ Sum.inl)) ≠ 0 at lead
      rw [h] at lead
      exact lead
    | succ u =>
      have t := (mul_ne_zero_iff.mp (tail.pin u)).1
      let f := extend (Sum.inl : Option I → Option I ⊕ Fin (m+k)) (.inr (front m u))
      have h : bindPos ∘ f ∘ Option.map some =
          extend (Sum.inl : I → I ⊕ Fin (m+k+1)) (.inr (front m u.succ)) := by
        funext x; cases x <;> rfl
      change q (sub a (bindPos ∘ f ∘ Option.map some)) ≠ 0 at t
      rw [h] at t
      exact t
  · intro u v huv
    cases v using Fin.cases with
    | zero => exact (Fin.not_lt_zero u huv).elim
    | succ v =>
      cases u using Fin.cases with
      | zero =>
        have t := (mul_ne_zero_iff.mp (tail.pin v)).2
        cases i <;> exact t
      | succ u =>
        have t := tail.edge u v (Fin.succ_lt_succ_iff.mp huv)
        cases i <;> exact t

theorem track_fits (k : ℕ) (a : Rel (I ⊕ Fin (m+k))) (y : I) (f : ℕ → Test I m)
    (h : track i k q y f a ≠ 0) : Fits (m := m) i k q a := by
  induction k generalizing I with
  | zero => constructor <;> intro j <;> exact j.elim0
  | succ k ih =>
    simp only [track,summation,fresh,gate,plus] at h
    apply begin_fits (mul_ne_zero_iff.mp h).1
    have t := (mul_ne_zero_iff.mp h).2
    by_cases h₁ : track i k (next q i) (some y)
        (fun l => rename some (f (l+1))) (sub a bindPos) = 0
    · rw [h₁,mul_zero,zero_add] at t
      exact ih _ _ _ (mul_ne_zero_iff.mp t).2
    · exact ih _ _ _ h₁

def plain (k : ℕ) (q : Rule I) (i : Bool) (a : Rel (I ⊕ Fin k)) :=
  (∀ j : Fin k, q (sub a (extend Sum.inl (.inr j))) ≠ 0) ∧
    ∀ j l : Fin k, j < l → tone i a (.inr j) (.inr l) ≠ 0

theorem clique_fits (k : ℕ) (a : Rel (I ⊕ Fin k)) (h : clique i k q a ≠ 0) :
    plain k q i a := by
  induction k generalizing I with
  | zero => constructor <;> intro j <;> exact j.elim0
  | succ k ih =>
    rw [clique] at h
    have t := ih (q := next q i) (sub a bindPos) (mul_ne_zero_iff.mp h).2
    constructor
    · intro u
      cases u using Fin.cases with
      | zero =>
        have e : bindPos ∘ Sum.inl = extend (Sum.inl : I → I ⊕ Fin (k+1)) (.inr 0) := by
          funext x; cases x <;> rfl
        rw [← e]
        exact (mul_ne_zero_iff.mp h).1
      | succ u =>
        let f := extend (Sum.inl : Option I → Option I ⊕ Fin k) (.inr u)
        have e : bindPos ∘ f ∘ Option.map some =
            extend (Sum.inl : I → I ⊕ Fin (k+1)) (.inr u.succ) := by
          funext x; cases x <;> rfl
        rw [← e]
        exact (mul_ne_zero_iff.mp (t.1 u)).1
    · intro u v huv
      cases v using Fin.cases with
      | zero => exact (Fin.not_lt_zero u huv).elim
      | succ v =>
        cases u using Fin.cases with
        | zero =>
          have hs := (mul_ne_zero_iff.mp (t.1 v)).2
          cases i <;> exact hs
        | succ u =>
          have hs := t.2 u v (Fin.succ_lt_succ_iff.mp huv)
          cases i <;> exact hs


abbrev Host := Graph (Fin 11)
def Edges {n : ℕ} (a : Host) (i : Bool) (f : Fin n → Fin 11) : Prop :=
  ∀ j l, j < l → tone i (bit a) (f j) (f l) ≠ 0

def Off (a : Host) (f : Fin 7 → Fin 11) := ∀ i, ¬ Edges a i f

def cons {n : ℕ} (x : Fin 11) (f : Fin n → Fin 11) : Fin (n+1) → Fin 11 :=
  Fin.cons x f

theorem prepend {n : ℕ} {a : Host} {f : Fin n → Fin 11} {x : Fin 11}
    (e : ∀ j, tone i (bit a) x (f j) ≠ 0) (h : Edges a i f) :
    Edges a i (cons x f) := by
  intro u v hv
  cases v using Fin.cases with
  | zero => exact (Fin.not_lt_zero u hv).elim
  | succ v =>
    cases u using Fin.cases with
    | zero => simpa [cons] using e v
    | succ u => simpa [cons] using h u v (Fin.succ_lt_succ_iff.mp hv)

def slots (start n : ℕ) (h : start+n ≤ 11 := by decide) : Fin n → Fin 11 :=
  fun j => ⟨j.val+start, by omega⟩

variable {a : Host}

theorem off_inv {f : Fin 7 → Fin 11} (ha : Off a f) : Off (inv a) f := by
  intro i e
  apply ha (!i)
  intro j l hj
  have t := e j l hj
  rw [bit_opp] at t
  cases i <;> simpa [tone,opp] using t

set_option maxHeartbeats 3000000
theorem both_zero {x y : ℝ} (hx : x = 0) (hy : y = 0) : x+y=0 := by rw [hx,hy,add_zero]
def base := restrict (unit Tests.One) none true

def transfer : Test Empty 11 :=
  transferTest
theorem transfer_zero (ha : Off a (cons 0 (slots 2 6))) : evaluate transfer a = 0 := by
  simp only [evaluate,transfer,transferTest,oneEdge,pad,plus,times,gate,fresh]
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_left
  apply both_zero <;> unfold tTest
  · by_contra e
    have h := track_fits (m := 2) 6 _ _ _ e
    apply ha true
    apply prepend
    · intro u
      exact (mul_ne_zero_iff.mp (h.pin u)).2
    · intro u v hlt
      exact h.edge u v hlt
  · by_contra e
    have h := track_fits (m := 2) 6 _ _ _ e
    apply ha false
    apply prepend
    · intro u
      exact (mul_ne_zero_iff.mp (h.pin u)).2
    · intro u v hlt
      exact h.edge u v hlt

def twoRed : Test Empty 11 :=
  oneEdge (pad 2 (times pTest (clique true 5 pinBoth)))
theorem twoRed_zero (ha : Off a (cons 0 (cons 1 (slots 4 5)))) : evaluate twoRed a = 0 := by
  simp only [evaluate,twoRed,oneEdge,pad,times,gate,fresh]
  by_cases hx : tone true (bit a) 0 1 = 0
  · apply mul_eq_zero_of_left; exact hx
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_right
  by_contra e
  have h := clique_fits 5 _ e
  apply ha true
  apply prepend
  · intro u
    cases u using Fin.cases with
    | zero => exact hx
    | succ u => have pe := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (h.1 u)).1).2; fin_cases u <;> exact pe
  apply prepend
  · intro u; have pe := (mul_ne_zero_iff.mp (h.1 u)).2; fin_cases u <;> exact pe
  · intro u v hlt; have pe := h.2 u v hlt; fin_cases u <;> fin_cases v <;> exact pe

def twoBlue : Test Empty 11 :=
  oneEdge (pad 1 (times betaTest (clique false 7 pinBoth)))
theorem twoBlue_zero (ha : Off a (slots 3 7)) : evaluate twoBlue a = 0 := by
  simp only [evaluate,twoBlue,oneEdge,pad,times,gate,fresh]
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_right
  by_contra e
  have h := clique_fits 7 _ e
  apply ha false
  intro u v hlt; have pe := h.2 u v hlt; fin_cases u <;> fin_cases v <;> exact pe

def nestFive : Test Empty 11 :=
  pad 1 (fresh (pad 2 (summation base (times (massTest (next base true)) (clique true 5 (next base true))))))
theorem nestFive_zero (ha : Off a (cons 0 (cons 1 (slots 3 5)))) : evaluate nestFive a = 0 := by
  simp only [evaluate,nestFive,summation,pad,times,gate,fresh]
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_left
  by_cases hx : tone true (bit a) 0 1 = 0
  · apply mul_eq_zero_of_left; exact mul_eq_zero_of_right 1 hx
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  by_contra e
  have h := clique_fits 5 _ e
  apply ha true
  apply prepend
  · intro u
    cases u using Fin.cases with
    | zero => exact hx
    | succ u => have pe := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (h.1 u)).1).2; fin_cases u <;> exact pe
  apply prepend
  · intro u; have pe := (mul_ne_zero_iff.mp (h.1 u)).2; fin_cases u <;> exact pe
  · intro u v hlt; have pe := h.2 u v hlt; fin_cases u <;> fin_cases v <;> exact pe

def nestSix : Test Empty 11 :=
  pad 1 (fresh (pad 2 (summation base (clique true 6 (next base false)))))
theorem nestSix_zero (ha : Off a (cons 0 (slots 2 6))) : evaluate nestSix a = 0 := by
  simp only [evaluate,nestSix,summation,pad,times,gate,fresh]
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_left
  by_cases hx : tone true (bit a) 0 1 = 0
  · apply mul_eq_zero_of_left; exact mul_eq_zero_of_right 1 hx
  apply mul_eq_zero_of_right
  by_contra e
  have h := clique_fits 6 _ e
  apply ha true
  apply prepend
  · intro u; have pe := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (h.1 u)).1).2; fin_cases u <;> exact pe
  · intro u v hlt; have pe := h.2 u v hlt; fin_cases u <;> fin_cases v <;> exact pe

def nestSeven : Test Empty 11 :=
  pad 1 (fresh (pad 2 (clique false 7 base)))
theorem nestSeven_zero (ha : Off a (slots 1 7)) : evaluate nestSeven a = 0 := by
  simp only [evaluate,nestSeven,pad,times,fresh]
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_left
  by_contra e
  have h := clique_fits 7 _ e
  apply ha false
  intro u v hlt; have pe := h.2 u v hlt; fin_cases u <;> fin_cases v <;> exact pe

def lossSix : Test Empty 11 :=
  pad 1 (fresh (times (tangentTest base) (summation base (times (massTest (next base true)) (clique false 6 (next base false))))))
theorem lossSix_zero (ha : Off a (cons 2 (slots 4 6))) : evaluate lossSix a = 0 := by
  simp only [evaluate,lossSix,summation,pad,times,gate,fresh]
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  by_contra e
  have h := clique_fits 6 _ e
  apply ha false
  apply prepend
  · intro u; have pe := (mul_ne_zero_iff.mp (h.1 u)).2; fin_cases u <;> exact pe
  · intro u v hlt; have pe := h.2 u v hlt; fin_cases u <;> fin_cases v <;> exact pe

def lossSeven : Test Empty 11 :=
  pad 1 (fresh (times (tangentTest base) (summation base (clique false 7 (next base true)))))
theorem lossSeven_zero (ha : Off a (slots 3 7)) : evaluate lossSeven a = 0 := by
  simp only [evaluate,lossSeven,summation,pad,times,gate,fresh]
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  by_contra e
  have h := clique_fits 7 _ e
  apply ha false
  intro u v hlt; have pe := h.2 u v hlt; fin_cases u <;> fin_cases v <;> exact pe

theorem anchor_zero (ha : Off a (cons 0 (slots 1 6))) (r : Test One 4) : evaluate (anchored r) a = 0 := by
  simp only [evaluate,anchored,rootedTest,plus,fresh,times]
  apply mul_eq_zero_of_left
  apply both_zero
  · by_contra e
    have h := clique_fits 6 _ e
    apply ha true
    apply prepend
    · intro u; exact (mul_ne_zero_iff.mp (h.1 u)).2
    · intro u v hlt; exact h.2 u v hlt
  · by_contra e
    have h := clique_fits 6 _ e
    apply ha false
    apply prepend
    · intro u; exact (mul_ne_zero_iff.mp (h.1 u)).2
    · intro u v hlt; exact h.2 u v hlt

theorem first_zero (ha : Off a (slots 0 7)) : firstClique 7 4 a = 0 := by
  have hn : ¬full a (fun u : Fin 7 => finSumFinEquiv (Sum.inl u : Fin 7 ⊕ Fin 4)) := by
    intro h
    apply ha true
    intro u v hlt
    have he := h u v hlt.ne
    change a (slots 0 7 (by decide) u) (slots 0 7 (by decide) v) = true at he
    simp [tone,bit,he]
  simp [firstClique,yes,hn]


end Comparison.Support
