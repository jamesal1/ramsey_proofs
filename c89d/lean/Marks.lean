module
public import Align
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Fin

/- The exact multiplicity of each mark is 7! 4!. Reindexing takes
place before any isomorphism grouping or removal of zero terms. -/
@[expose] public noncomputable section
open scoped Classical
namespace Comparison.Marks
open Flags Support Align Catalogue
abbrev Vertex := Fin 11
abbrev Mark := ↥(sets 11)
abbrev Small := Equiv.Perm (Fin 7)
abbrev Outer := Equiv.Perm (Fin 4)
abbrev Split := Mark × Small × Outer

def leftSide (s : Mark) : Fin 7 ≃ ↥s.val :=
  (Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp s.property).2).symm

def rightSide (s : Mark) : Fin 4 ≃ ↥((s.val : Set Vertex)ᶜ) :=
  Fintype.equivOfCardEq (by
    have h := (Finset.mem_powersetCard.mp s.property).2
    rw [Fintype.card_compl_set]
    simp [Vertex,h])

def arrangement (s : Mark) (p : Small) (q : Outer) : Align.Perm :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (p.trans (leftSide s)) (q.trans (rightSide s))).trans
      (Equiv.Set.sumCompl (s.val : Set Vertex)))

def back4 : Fin 4 → Vertex := fun i => finSumFinEquiv (Sum.inr i : Fin 7 ⊕ Fin 4)

theorem on_left (s : Mark) (p : Small) (q : Outer) (u : Fin 7) :
    arrangement s p q (front7 u) = (leftSide s (p u)).val := by
  change arrangement s p q (finSumFinEquiv (Sum.inl u : Fin 7 ⊕ Fin 4)) = _
  simp [arrangement]
  rfl

theorem on_right (s : Mark) (p : Small) (q : Outer) (u : Fin 4) :
    arrangement s p q (back4 u) = (rightSide s (q u)).val := by
  simp [arrangement,back4]
  rfl

theorem mark_range (s : Mark) (p : Small) (q : Outer) :
    Set.range (arrangement s p q ∘ front7) = (s.val : Set Vertex) := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    rw [Function.comp_apply,on_left]
    exact (leftSide s (p u)).property
  · intro hx
    refine ⟨p.symm ((leftSide s).symm ⟨x,hx⟩),?_⟩
    simp [on_left]

def position (x : Split) : Align.Perm := arrangement x.1 x.2.1 x.2.2

theorem unique : Function.Injective position := by
  rintro ⟨s,p,q⟩ ⟨t,r,u⟩ e
  change arrangement s p q = arrangement t r u at e
  have st : s = t := by
    apply Subtype.ext
    apply Finset.coe_injective
    rw [← mark_range s p q,← mark_range t r u,e]
  subst t
  have pr : p = r := by
    apply Equiv.ext
    intro i
    apply (leftSide s).injective
    apply Subtype.ext
    rw [← on_left s p q,← on_left s r u,e]
  have qu : q = u := by
    apply Equiv.ext
    intro i
    apply (rightSide s).injective
    apply Subtype.ext
    rw [← on_right s p q,← on_right s r u,e]
  rw [pr,qu]

theorem count : Fintype.card Mark = 330 := by
  simp [Mark,sets]
  decide

def enumerate : Split ≃ Align.Perm :=
  Equiv.ofBijective position ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨unique,by
      rw [Fintype.card_prod,Fintype.card_prod,count]
      simp only [Fintype.card_perm,Fintype.card_fin]
      decide⟩)

def ordersAt (f : Host → ℝ) (a : Host) (s : Mark) : ℝ :=
  ∑ p : Small, ∑ q : Outer, f (pull a (arrangement s p q))

theorem decompose (f : Host → ℝ) (a : Host) :
    ∑ σ : Align.Perm, f (pull a σ) = ∑ s : Mark, ordersAt f a s := by
  rw [← enumerate.sum_comp (fun σ => f (pull a σ)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  rfl


theorem off_mark {a : Host} (ha : Catalogue.Symmetric a) {s : Mark}
    (h : ¬monoSet a s.val) (p : Small) (q : Outer) :
    Off (pull a (arrangement s p q)) front7 := by
  intro i g
  let f := arrangement s p q ∘ front7
  have e (x y : Fin 7) (hxy : x < y) : a (f x) (f y) = i := by
    have z : Tests.tone i (bit a) (f x) (f y) ≠ 0 := by cases i <;> exact g _ _ hxy
    cases i <;> cases t : a (f x) (f y) <;> simp [Tests.tone,opp,bit,t] at z ⊢
  apply h
  refine ⟨i,?_⟩
  intro x hx y hy ne
  have hr : Set.range f = (s.val : Set Vertex) := mark_range s p q
  obtain ⟨u,rfl⟩ := (show x ∈ Set.range f from hr.symm ▸ (show x ∈ (s.val : Set Vertex) from hx))
  obtain ⟨v,rfl⟩ := (show y ∈ Set.range f from hr.symm ▸ (show y ∈ (s.val : Set Vertex) from hy))
  rcases lt_or_gt_of_ne (show u ≠ v from fun t => ne (congrArg f t)) with t | t
  · exact e u v t
  · rw [ha]; exact e v u t

def marks (a : Host) := Finset.univ.filter (fun s : Mark => monoSet a s.val)

def Supported (f : Host → ℝ) := ∀ a, Off a front7 → f a = 0

theorem trim {f : Host → ℝ} (hf : Supported f) {a : Host} (ha : Catalogue.Symmetric a) :
    (∑ σ : Align.Perm, f (pull a σ)) = ∑ s ∈ marks a, ordersAt f a s := by
  rw [decompose,marks,Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split
  · rfl
  · rename_i hn
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
      hf _ (off_mark ha hn p q)

def Check : Prop :=
  ∃ l : List (Row Vertex), Supported (sos l) ∧
    ∀ a : Host, Catalogue.Symmetric a → (marks a).Nonempty →
      0 ≤ ∑ s ∈ marks a, ordersAt (fun b => paid b - sos l b) a s

theorem reduce (h : Check) : Checks RootData.score11 := by
  obtain ⟨l,hl,ho⟩ := h
  refine ⟨l,?_⟩
  intro a ha
  rw [Finset.sum_sub_distrib,← equal_total,← Finset.sum_sub_distrib]
  have hs : Supported (fun b => paid b - sos l b) := by
    intro b hb
    change paid b - sos l b = 0
    rw [paid_zero hb,hl b hb,sub_zero]
  rw [trim hs ha]
  by_cases h : (marks a).Nonempty
  · exact ho a ha h
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

#print axioms reduce

end Comparison.Marks
