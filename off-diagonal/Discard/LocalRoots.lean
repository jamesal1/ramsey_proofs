module

public import Discard.ManyHit

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 1600000

variable {V : Type} {G : SimpleGraph V} {s u w : Finset V}

/-- Exactly one undirected edge in the induced graph. -/
def SingleEdge (G : SimpleGraph V) (R : Finset V) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧
    ∀ a ∈ R, ∀ b ∈ R, G.Adj a b → (a=x ∧ b=y) ∨ (a=y ∧ b=x)

/-- Only the common neighbors of the specified induced patterns are tested. -/
def LocalCap (G : SimpleGraph V) (s : Finset V) (j : ℕ) (t : ℝ) : Prop :=
  ∀ R ⊆ s, R.card = j+2 → SingleEdge G R →
    α G (s.filter fun z => ∀ v ∈ R, G.Adj v z) ≤ t

variable {R : Finset V} {p : V → ℝ} {B q t : ℝ} {j : ℕ}

def touches (G : SimpleGraph V) (R : Finset V) (i : V) : Prop :=
  ∃ v ∈ R, i = v ∨ G.Adj v i

lemma SingleEdge.grow {i : V} (h : SingleEdge G R) (e : ¬ touches G R i) :
    SingleEdge G (insert i R) := by
  obtain ⟨x,hx,y,hy,hxy,f⟩ := h
  refine ⟨x,mem_insert_of_mem hx,y,mem_insert_of_mem hy,hxy,?_⟩
  intro a ha b hb ab
  rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
  · exact (ab.ne rfl).elim
  · exact (e ⟨b,hb',Or.inr ab.symm⟩).elim
  · exact (e ⟨a,ha',Or.inr ab⟩).elim
  · exact f _ ha' _ hb' ab

lemma edge_pair {x y : V} (h : G.Adj x y) : SingleEdge G {x,y} := by
  refine ⟨x,by simp,y,by simp,h,?_⟩
  intro a ha b hb ab
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all

/-- A single earlier root rules out at most one repeat and B centers
adjacent both to the root and the current page. -/
lemma blocked (cap : Cap G u B) (hr : R ⊆ u) {z : V} (hz : z ∈ u)
    (adj : ∀ v ∈ R, G.Adj v z) :
    (∑ i ∈ u, if touches G R i ∧ G.Adj i z then (1:ℝ) else 0) ≤ N R*(1+B) := by
  calc
    _ ≤ ∑ i ∈ u, ∑ v ∈ R, ((if i=v then (1:ℝ) else 0) + a G v i*a G z i) := by
      refine sum_le_sum fun i _ => ?_
      have nn (v : V) (_ : v ∈ R) :
          0 ≤ (if i=v then (1:ℝ) else 0) + a G v i*a G z i :=
        add_nonneg (by split <;> norm_num) (mul_nonneg (ap _ _) (ap _ _))
      split
      · next h =>
          obtain ⟨⟨v,hv,e⟩,hi⟩ := h
          apply le_trans _ (single_le_sum nn hv)
          rcases e with rfl|e
          · simp
          · simp [a,e,hi.symm]; split <;> norm_num
      · exact sum_nonneg nn
    _ ≤ _ := by
      rw [sum_comm]
      have h (v : V) (hv : v ∈ R) :
          (∑ i ∈ u, ((if i=v then (1:ℝ) else 0) + a G v i*a G z i)) ≤ 1+B := by
        rw [sum_add_distrib]
        simpa [hr hv,co] using add_le_add (le_refl (1:ℝ)) (cap v (hr hv) z hz (adj v hv))
      simpa [N,mul_add] using sum_le_sum h

lemma blocked_mass (cap : Cap G u B) (hr : R ⊆ u) (hw : w ⊆ u)
    (adj : ∀ z ∈ w, ∀ v ∈ R, G.Adj v z) (qp : 0 < q)
    (ph : ∀ i ∈ u, p i ≤ 1/q) :
    (∑ i ∈ u, if touches G R i then p i*N (w.filter (G.Adj i)) else 0) ≤
      N w * (N R*(1+B)/q) := by
  have eq (i : V) : (if touches G R i then p i*N (w.filter (G.Adj i)) else 0) =
      ∑ z ∈ w, if touches G R i ∧ G.Adj i z then p i else 0 := by
    by_cases h : touches G R i
    · simp only [h,ite_true,true_and,← sum_filter]; simp [N,mul_comm]
    · simp [h]
  simp_rw [eq]
  rw [sum_comm]
  have h (z : V) (hz : z ∈ w) :
      (∑ i ∈ u, if touches G R i ∧ G.Adj i z then p i else 0) ≤ N R*(1+B)/q := by
    apply le_trans _ (div_le_div_of_nonneg_right (blocked cap hr (hw hz) (adj z hz)) qp.le)
    simp only [div_eq_mul_inv,sum_mul]
    refine sum_le_sum fun i hi => ?_
    split
    · simpa [div_eq_mul_inv] using ph i hi
    · simp
  simpa [N] using sum_le_sum h

lemma exception_le (hp : ∀ i ∈ u, 0 ≤ p i) (mass : ∑ i ∈ u, p i ≤ 1)
    (G : SimpleGraph V) (t : ℝ) (j : ℕ) (w : Finset V) :
    exceptionCost u p G.Adj G t j w ≤ N w := by
  induction j generalizing w with
  | zero => rw [exceptionCost]; split <;> unfold N <;> first | positivity | exact le_rfl
  | succ j ih =>
    rw [exceptionCost]
    calc
      _ ≤ ∑ i ∈ u, p i * N w := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left ((ih _).trans (Nat.cast_le.mpr
          (card_filter_le w (G.Adj i)))) (hp i hi)
      _ ≤ N w := by
        rw [← sum_mul]; exact mul_le_of_le_one_left (by unfold N; positivity) mass

/-- Bound the contribution of all bad tuples without enumerating them. -/
lemma root_cost (hc : LocalCap G s j t) (hu : u ⊆ s) (cap : Cap G u B)
    (bp : 0 ≤ B) (qp : 0 < q) (hp : ∀ i ∈ u, 0 ≤ p i)
    (ph : ∀ i ∈ u, p i ≤ 1/q) (mass : ∑ i ∈ u, p i ≤ 1)
    (r : ℕ) (hr : R ⊆ u) (hw : w ⊆ u) (e : SingleEdge G R)
    (size : R.card+r = j+2) (adj : ∀ z ∈ w, ∀ v ∈ R, G.Adj v z) :
    exceptionCost u p G.Adj G t r w ≤ N w * (r*((j:ℝ)+2)*(1+B)/q) := by
  induction r generalizing R w with
  | zero =>
    have sub : w ⊆ s.filter fun z => ∀ v ∈ R, G.Adj v z :=
      fun z hz => mem_filter.mpr ⟨hu (hw hz),adj z hz⟩
    have a := (monoA sub).trans (hc R (hr.trans hu) (by simpa using size) e)
    simp [exceptionCost,a]
  | succ r ih =>
    let f := (r:ℝ)*(j+2)*(1+B)/q
    have fn : 0 ≤ f := by unfold f; positivity
    have wn : 0 ≤ N w := by unfold N; positivity
    have step (i : V) (hi : i ∈ u) :
        p i * exceptionCost u p G.Adj G t r (w.filter (G.Adj i)) ≤
          (if touches G R i then p i*N (w.filter (G.Adj i)) else 0) + p i*(N w*f) := by
      split
      · exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_left (exception_le hp mass _ _ _ _) (hp i hi))
          (mul_nonneg (hp i hi) (mul_nonneg wn fn))
      · next h =>
          rw [zero_add]
          apply mul_le_mul_of_nonneg_left _ (hp i hi)
          have ni : i ∉ R := fun hv => h ⟨i,hv,Or.inl rfl⟩
          apply le_trans (ih (insert_subset hi hr) ((filter_subset _ _).trans hw)
            (e.grow h) (by rw [card_insert_of_notMem ni]; omega) ?_)
          · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) fn
          · intro z hz v hv
            rcases mem_insert.mp hv with rfl|hv
            · exact (mem_filter.mp hz).2
            · exact adj z (mem_filter.mp hz).1 v hv
    rw [exceptionCost]
    apply (sum_le_sum step).trans
    rw [sum_add_distrib,← sum_mul]
    apply (add_le_add (blocked_mass cap hr hw adj qp ph)
      (mul_le_of_le_one_left (mul_nonneg wn fn) mass)).trans
    have rl : N R ≤ (j:ℝ)+2 := by
      unfold N; exact_mod_cast (show R.card ≤ j+2 by omega)
    apply (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right rl (by positivity : 0 ≤ 1+B)) qp.le) wn) le_rfl).trans
    unfold f
    push_cast
    exact le_of_eq (by ring)

end Discard.Hit
