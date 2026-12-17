module
public import Catalogue

/- Sampling a finite host with replacement. Diagonal entries in the
   pulled-back graph may be arbitrary and two positions can coincide.
   This file uses no asymptotic flag-algebra theorem. -/
@[expose] public noncomputable section
open scoped Classical
namespace Comparison.Flags
open Catalogue Sampling Forms Box89
abbrev Graph (I : Type) := I → I → Bool
def pull {I J : Type} (b : Graph I) (f : J → I) : Graph J := fun i j => b (f i) (f j)
variable {α I J : Type} [Fintype α] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {p : α → ℝ} {b : Graph α}
def draw (p : α → ℝ) (f : (I → α) → ℝ) :=
  ∑ v : I → α, (∏ i, p (v i)) * f v

theorem draw_const (hp : Law p) (a : ℝ) :
    draw p (fun _ : I → α => a) = a := by
  unfold draw
  rw [← Finset.sum_mul,← Fintype.prod_sum (κ := fun _ : I => α) (fun _ i => p i)]
  simp [hp.2]

theorem draw_add (p : α → ℝ) (f g : (I → α) → ℝ) :
    draw p (fun v => f v + g v) = draw p f + draw p g := by
  simp only [draw,mul_add,Finset.sum_add_distrib]

theorem draw_sub (p : α → ℝ) (f g : (I → α) → ℝ) :
    draw p (fun v => f v - g v) = draw p f - draw p g := by
  simp only [draw,mul_sub,Finset.sum_sub_distrib]

theorem draw_mul (p : α → ℝ) (r : ℝ) (f : (I → α) → ℝ) :
    draw p (fun v => r * f v) = r * draw p f := by
  unfold draw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem draw_nonneg (hp : Law p) (f : (I → α) → ℝ) (hf : ∀ v, 0 ≤ f v) :
    0 ≤ draw p f :=
  Finset.sum_nonneg fun v _ => mul_nonneg (Finset.prod_nonneg fun i _ => hp.1 (v i)) (hf v)

theorem reindex (p : α → ℝ) (e : I ≃ J) (f : (I → α) → ℝ) :
    draw p (fun v => f (v ∘ e)) = draw p f := by
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl α))
  intro v
  change (∏ j, p (v j)) * f (v ∘ e) = (∏ i, p (v (e i))) * f (v ∘ e)
  rw [e.prod_comp (fun j => p (v j))]

theorem disjoint (p : α → ℝ) (f : (I ⊕ J → α) → ℝ) :
    draw p f = draw p fun u : I → α => draw p fun v : J → α => f (Sum.elim u v) := by
  unfold draw
  rw [← (Equiv.sumArrowEquivProdArrow I J α).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.prod_sum_type, mul_assoc]
  rfl

theorem independent (p : α → ℝ) (f : (I → α) → ℝ) (g : (J → α) → ℝ) :
    draw p (fun v : I ⊕ J → α => f (v ∘ Sum.inl) * g (v ∘ Sum.inr)) =
      draw p f * draw p g := by
  rw [disjoint]
  change draw p (fun u => draw p (fun v => f u * g v)) = _
  simp only [draw_mul]
  unfold draw
  rw [Finset.sum_mul]
  simp [mul_assoc]

def score (p : α → ℝ) (b : Graph α) (f : Graph I → ℝ) :=
  draw p fun v => f (pull b v)

-- No cardinality estimate is necessary. In particular there is no need
-- for the orbit sizes to be the same for different host graphs.
theorem transfer (hp : Law p) (hb : Catalogue.Symmetric b) (f : Graph I → ℝ)
    (h : ∀ a, Catalogue.Symmetric a → 0 ≤ ∑ σ : Equiv.Perm I, f (pull a σ)) :
    0 ≤ score p b f := by
  have h0 : 0 ≤ draw p (fun v : I → α => ∑ σ : Equiv.Perm I, f (pull (pull b v) σ)) :=
    draw_nonneg hp _ fun v => h _ (fun i j => hb (v i) (v j))
  have e : draw p (fun v : I → α => ∑ σ : Equiv.Perm I, f (pull (pull b v) σ)) =
      ∑ _σ : Equiv.Perm I, score p b f := by
    unfold draw
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact reindex p σ (fun v => f (pull b v))
  rw [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h0
  exact nonneg_of_mul_nonneg_right h0 (by exact_mod_cast Fintype.card_pos)

-- A flag row uses a common ordered prefix and disjoint exchangeable
-- extensions. A root-type indicator can be included in the row.
structure Row (I : Type) where
  t : ℕ
  m : ℕ
  order : (Fin t ⊕ Fin m ⊕ Fin m) ≃ I
  fn : Graph (Fin t ⊕ Fin m) → ℝ

def left {T M : Type} : T ⊕ M → T ⊕ M ⊕ M :=
  Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j))
def right {T M : Type} : T ⊕ M → T ⊕ M ⊕ M :=
  Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr j))

def product {t m : ℕ} (f : Graph (Fin t ⊕ Fin m) → ℝ)
    (a : Graph (Fin t ⊕ Fin m ⊕ Fin m)) := f (pull a left) * f (pull a right)
def Row.value (r : Row I) (a : Graph I) := product r.fn (pull a r.order)

theorem product_nonneg {t m : ℕ} (hp : Law p) (b : Graph α)
    (f : Graph (Fin t ⊕ Fin m) → ℝ) : 0 ≤ score p b (product f) := by
  unfold score
  rw [disjoint]
  apply draw_nonneg hp
  intro u
  let g (v : Fin m → α) := f (pull b (Sum.elim u v))
  have e (v : Fin m ⊕ Fin m → α) :
      product f (pull b (Sum.elim u v)) = g (v ∘ Sum.inl) * g (v ∘ Sum.inr) := by
    have h₁ : Sum.elim u v ∘ left = Sum.elim u (v ∘ Sum.inl) := by
      funext i; cases i <;> rfl
    have h₂ : Sum.elim u v ∘ right = Sum.elim u (v ∘ Sum.inr) := by
      funext i; cases i <;> rfl
    change f (pull b (Sum.elim u v ∘ left)) * f (pull b (Sum.elim u v ∘ right)) = _
    rw [h₁,h₂]
  simp_rw [e]
  rw [independent p g g]
  exact mul_self_nonneg _

theorem row_nonneg (hp : Law p) (b : Graph α) (r : Row I) :
    0 ≤ score p b r.value := by
  have a := reindex p r.order (fun v => product r.fn (pull b v))
  exact le_trans (product_nonneg hp b r.fn) (le_of_eq a.symm)

def sos (rows : List (Row I)) (a : Graph I) := (rows.map fun r => r.value a).sum

theorem sos_nonneg (hp : Law p) (b : Graph α) (rows : List (Row I)) :
    0 ≤ score p b (sos rows) := by
  induction rows with
  | nil => simp [sos,score,draw]
  | cons r l ih =>
    change 0 ≤ draw p (fun v => r.value (pull b v) + sos l (pull b v))
    rw [draw_add]
    exact add_nonneg (row_nonneg hp b r) ih

def Checks (f : Graph I → ℝ) : Prop :=
  ∃ rows : List (Row I), ∀ a, Catalogue.Symmetric a →
    0 ≤ ∑ σ : Equiv.Perm I, (f (pull a σ) - sos rows (pull a σ))

theorem sound (hp : Law p) (hb : Catalogue.Symmetric b) (f : Graph I → ℝ)
    (h : Checks f) : 0 ≤ score p b f := by
  obtain ⟨r,hr⟩ := h
  have a := transfer hp hb (fun g => f g - sos r g) hr
  unfold score at a
  rw [draw_sub] at a
  exact (sos_nonneg hp b r).trans (sub_nonneg.mp a)

-- Objective indicators use only the first k positions.
def firstClique (k r : ℕ) (a : Graph (Fin (k+r))) : ℝ :=
  yes (full a (fun i : Fin k => finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin r)))

theorem firstClique_score (hp : Law p) (hb : Catalogue.Symmetric b) (k r : ℕ) :
    score p b (firstClique k r) = K (bit b) p k := by
  let f (v : Fin k ⊕ Fin r → α) := yes (full b (v ∘ Sum.inl))
  have a := reindex p (finSumFinEquiv (m := k) (n := r)) f
  apply a.trans
  rw [disjoint,K_iid hb]
  change draw p (fun u : Fin k → α => draw p (fun _ : Fin r → α => yes (full b u))) = _
  simp only [draw_const hp]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [yes]

theorem firstClique_blue (hp : Law p) (hb : Catalogue.Symmetric b) (k r : ℕ) :
    score p b (fun a => firstClique k r (inv a)) = K (opp (bit b)) p k := by
  have hi : Catalogue.Symmetric (inv b) := by intro i j; unfold inv; rw [hb]
  rw [← bit_opp]
  exact firstClique_score hp hi _ _

def price (m d : ℝ) (a : Graph (Fin 7)) :=
  firstClique 5 2 a + m * firstClique 7 0 (inv a) - d
def six (a : Graph (Fin 8)) := firstClique 6 2 a + firstClique 6 2 (inv a) - D

theorem price_bound (hp : Law p) (hb : Catalogue.Symmetric b)
    {m d : ℝ} (h : Checks (price m d)) :
    d ≤ K (bit b) p 5 + m * K (opp (bit b)) p 7 := by
  have a := sound hp hb _ h
  unfold score price at a
  rw [draw_sub,draw_const hp,draw_add,draw_mul] at a
  rw [← firstClique_score hp hb 5 2,← firstClique_blue hp hb 7 0]
  exact sub_nonneg.mp a

theorem six_bound (hp : Law p) (hb : Catalogue.Symmetric b)
    (h : Checks six) : D ≤ mono (bit b) p 6 := by
  have a := sound hp hb _ h
  unfold score six at a
  rw [draw_sub,draw_const hp,draw_add] at a
  rw [mono,← firstClique_score hp hb 6 2,← firstClique_blue hp hb 6 2]
  exact sub_nonneg.mp a

theorem small_of_checks (a : Checks (price 1 A)) (b : Checks (price 2 B))
    (d : Checks six) : SmallGraphs := by
  intro n g hg
  refine ⟨fun p hp => ?_, fun p hp => price_bound hp hg b, fun p hp => six_bound hp hg d⟩
  simpa only [one_mul] using price_bound hp hg a

theorem conditional_record (a : Checks (price 1 A)) (b : Checks (price 2 B))
    (d : Checks six) (marked : MarkedGraphs) {C : ℝ}
    (h : Filter.Tendsto minimum Filter.atTop (nhds C)) :
    2231/100000000000 ≤ C :=
  catalogue_bound (small_of_checks a b d) marked h

#print axioms small_of_checks
#print axioms conditional_record
end Comparison.Flags
