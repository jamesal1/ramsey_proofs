module
public import Check8
public import Extensions
public import ExtensionData
public import Safe
public import Marks

/- Reduce the lower bound to an inequality on the verified
eleven-position list, with the sum restricted to actual markings. -/
@[expose] public noncomputable section
namespace Comparison.Record
open Support Catalogue Flags Marks Align Extend

theorem covered (j : ℕ) (hj : j ≤ 4) : Covers j (reps j) := by
  induction j with
  | zero => exact start
  | succ j ih =>
    exact step (ih (by omega)) (List.all_eq_true.mp transitions j (List.mem_range.mpr hj))

def shift : Align.Perm := Equiv.ofBijective ![7,8,9,10,0,1,2,3,4,5,6]
    (Finite.injective_iff_bijective.mp (by decide))

def tint (c : Bool) (a : Host) : Host := if c then a else inv a
def host (j : ℕ) (c : Bool) : Host :=
  Cover89.erase (tint c (graph 11 ((reps 4)[j]?.getD 0)))

theorem present {a : Host} (ha : Cover89.Simple a) (hm : (marks a).Nonempty) :
    ∃ j < (reps 4).size, ∃ c : Bool, ∃ σ : Align.Perm, a = pull (host j c) σ := by
  classical
  obtain ⟨s,hs⟩ := hm
  obtain ⟨c,hc⟩ := (Finset.mem_filter.mp hs).2
  let π := shift.trans (arrangement s 1 1)
  let b := Cover89.erase (pull (tint c a) π)
  have simple : Cover89.Simple b := by
    apply Cover89.erased
    intro i l
    cases c <;> simp [pull,tint,inv,ha.1 (π i) (π l)]
  have inside (i : Fin 7) : π (tail7 4 i) ∈ s.val := by
    have he : shift (tail7 4 i) = front7 i := by fin_cases i <;> rfl
    change arrangement s 1 1 (shift (tail7 4 i)) ∈ _
    rw [he,on_left]
    exact (leftSide s _).property
  have hf : full b (tail7 4) := by
    intro i l ne
    have h : tail7 4 i ≠ tail7 4 l := by
      intro e; apply ne; apply Fin.ext
      have eq := congrArg Fin.val e
      simp [tail7] at eq
      exact eq
    have e := hc _ (inside i) _ (inside l) (π.injective.ne h)
    cases c <;> simp [b,Cover89.erase,h,pull,tint,inv,e]
  obtain ⟨j,hj,σ,he⟩ := covered 4 le_rfl b simple hf
  refine ⟨j,hj,c,π.symm.trans σ,?_⟩
  funext i l
  by_cases ne : i = l
  · subst l; simp [ha.2,pull,host,Cover89.erase]
  have d := congrFun (congrFun he (π.symm i)) (π.symm l)
  have ne' := π.symm.injective.ne ne
  have ne'' := σ.injective.ne ne'
  cases c <;> simp [b,Cover89.erase,ne',pull,tint,inv] at d <;>
    simp [host,Cover89.erase,pull,tint,inv,ne'',← d]

def residual (l : List (Row Vertex)) (a : Host) := paid a - sos l a

def Check11 : Prop :=
  ∃ l : List (Row Vertex), Supported (sos l) ∧
    ∀ j < (reps 4).size, ∀ c : Bool,
      0 ≤ ∑ s ∈ marks (host j c), ordersAt (residual l) (host j c) s

theorem pass (h : Check11) : Checks RootData.score11 := by
  obtain ⟨l,hl,ok⟩ := h
  have hs : Supported (residual l) := by
    intro a ha
    rw [residual,paid_zero ha,hl a ha,sub_zero]
  have fullsum (a : Host) (ha : Cover89.Simple a) :
      0 ≤ ∑ σ : Align.Perm, residual l (pull a σ) := by
    by_cases hm : (marks a).Nonempty
    · obtain ⟨j,hj,c,π,e⟩ := present ha hm
      have he : Catalogue.Symmetric (host j c) := by
        intro u v
        have eq := ha.1 (π.symm u) (π.symm v)
        simpa [e,pull] using eq
      have z := ok j hj c
      rw [← trim hs he,← Equiv.sum_comp (Equiv.mulLeft π)
        (fun σ : Align.Perm => residual l (pull (host j c) σ))] at z
      rw [e]
      exact z
    · rw [trim hs ha.1,Finset.not_nonempty_iff_eq_empty.mp hm,Finset.sum_empty]
  refine ⟨l.map Cover89.clean,?_⟩
  intro a ha
  have hz := fullsum (Cover89.erase a) (Cover89.erased ha)
  simp only [residual,Finset.sum_sub_distrib,equal_total] at hz
  rw [← Finset.sum_sub_distrib] at hz
  apply hz.trans
  refine Finset.sum_le_sum fun σ _ => le_of_eq ?_
  rw [Cover89.clean_sos,Cover89.pull_erase _ σ.injective]
  exact congrArg (· - _) (Safe.same_score (by
    intro i j ne; simp [pull,Cover89.erase,σ.injective.ne ne]))

theorem bound (h : Check11) : 2231/100000000000 ≤ c7 :=
  Eight.after_eight (pass h)

#print axioms bound
end Comparison.Record
