module
public import Record
public import FastScore
meta import FastScore
meta import Record

/- The numeric evaluator enumerates seven-subsets as lists. Verify the
labels and the absence of omissions independently of every host. -/
@[expose] public section
namespace Comparison.Enum11
open Marks Numeric Catalogue Record Flags Support

abbrev Selection := List Nat × List Nat
def selections : Finset Selection := splits.toFinset
def label (x : ℕ) : Vertex := ⟨x%11,by omega⟩
def subset (s : Selection) := (s.1.map label).toFinset
def valid (s : Selection) : Bool :=
  decide (s.1.Nodup ∧ s.2.Nodup ∧ s.1.length = 7 ∧ s.2.length = 4 ∧
    (∀ i ∈ s.1 ++ s.2, i < 11) ∧ (∀ i ∈ s.1, i ∉ s.2) ∧ (subset s).card = 7)

theorem table_ok : splits.Nodup ∧ splits.length = 330 ∧
    (∀ s ∈ splits, valid s = true) ∧ (selections.image subset).card = 330 := by
  native_decide

theorem info {s : Selection} (hs : s ∈ selections) :
    s.1.Nodup ∧ s.2.Nodup ∧ s.1.length = 7 ∧ s.2.length = 4 ∧
    (∀ i ∈ s.1 ++ s.2, i < 11) ∧ (∀ i ∈ s.1, i ∉ s.2) ∧ (subset s).card = 7 :=
  of_decide_eq_true (table_ok.2.2.1 s (List.mem_toFinset.mp hs))

theorem image_eq : selections.image subset = sets 11 := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro q hq
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(info hs).2.2.2.2.2.2⟩
  · rw [table_ok.2.2.2]
    have h := Marks.count
    unfold Marks.Mark at h
    rw [Fintype.card_coe] at h
    exact h.le

theorem inj : Set.InjOn subset (↑selections) := by
  apply Finset.card_image_iff.mp
  rw [table_ok.2.2.2,selections,List.toFinset_card_of_nodup table_ok.1,table_ok.2.1]

theorem red_hosts : (Extend.reps 4).toList.all (fun g =>
    Numeric.complete g [4,5,6,7,8,9,10]) := by native_decide


theorem symm (g x y : ℕ) : Seven.edgeBit g x y = Seven.edgeBit g y x := by
  simp only [Seven.edgeBit,min_comm x y,max_comm x y,bne_comm]

theorem complete_iff (g : ℕ) {l : List ℕ} (hl : l.Nodup) :
    complete g l = true ↔ ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Seven.edgeBit g x y = true := by
  induction l with
  | nil => simp [complete]
  | cons t l ih =>
    obtain ⟨ht,h⟩ := List.nodup_cons.mp hl
    rw [complete,Bool.and_eq_true,List.all_eq_true,ih h]
    constructor
    · rintro ⟨f,e⟩ x hx y hy ne
      rcases List.mem_cons.mp hx with rfl|hx' <;> rcases List.mem_cons.mp hy with rfl|hy'
      · contradiction
      · exact f _ hy'
      · rw [symm]; exact f _ hx'
      · exact e x hx' y hy' ne
    · intro e
      refine ⟨fun x hx => e t (by simp) x (by simp [hx]) ?_,?_⟩
      · exact fun he => ht (he.symm ▸ hx)
      · intro x hx y hy ne; exact e x (by simp [hx]) y (by simp [hy]) ne

def colour (a : Host) (c : Bool) (s : Finset Vertex) :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → a u v = c

def raw (j : ℕ) := (Extend.reps 4)[j]?.getD 0

theorem translate (j : ℕ) (c : Bool) {x y : ℕ} (hx : x < 11) (hy : y < 11)
    (h : x ≠ y) :
    host j c (label x) (label y) = c ↔ Seven.edgeBit (raw j) x y = true := by
  have hne : label x ≠ label y := by
    intro he
    have t := congrArg Fin.val he
    simp [label,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at t
    exact h t
  have e : Extend.graph 11 (raw j) (label x) (label y) = Seven.edgeBit (raw j) x y := by
    simp [Extend.graph,Seven.edgeBit,label,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
    rfl
  change Cover89.erase (tint c (Extend.graph 11 (raw j))) _ _ = _ ↔ _
  cases c <;> simp [Cover89.erase,hne,tint,inv,e]

theorem translate_list (j : ℕ) (c : Bool) {s : Selection} (hs : s ∈ selections) :
    complete (raw j) s.1 = true ↔ colour (host j c) c (subset s) := by
  have h := info hs
  have hb (x) (hx : x ∈ s.1) := h.2.2.2.2.1 x (List.mem_append_left _ hx)
  rw [complete_iff _ h.1]
  constructor
  · intro f u hu v hv ne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have n : x ≠ y := fun e => ne (congrArg label e)
    exact (translate j c (hb x hx) (hb y hy) n).mpr (f x hx y hy n)
  · intro f x hx y hy ne
    apply (translate j c (hb x hx) (hb y hy) ne).mp
    apply f _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)) _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩))
    intro he
    have t := congrArg Fin.val he
    simp [label,Nat.mod_eq_of_lt (hb x hx),Nat.mod_eq_of_lt (hb y hy)] at t
    exact ne t

def fixed : Selection := ([4,5,6,7,8,9,10],[0,1,2,3])
theorem fixed_mem : fixed ∈ selections := by native_decide

theorem tone_unique {s t : Selection} (hs : s ∈ selections) (ht : t ∈ selections)
    {a : Host} {c d : Bool} (h : colour a c (subset s)) (k : colour a d (subset t)) : c = d := by
  have e := Finset.card_union_add_card_inter (subset s) (subset t)
  rw [(info hs).2.2.2.2.2.2,(info ht).2.2.2.2.2.2] at e
  have ub : (subset s ∪ subset t).card ≤ 11 :=
    (Finset.card_le_univ _).trans (by simp [Vertex])
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (subset s ∩ subset t).card by omega)
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hu
  obtain ⟨k₁,k₂⟩ := Finset.mem_inter.mp hv
  exact (h u h₁ v k₁ ne).symm.trans (k u h₂ v k₂ ne)

theorem matches_mark (j : ℕ) (hj : j < (Extend.reps 4).size) (c : Bool)
    {s : Selection} (hs : s ∈ selections) :
    complete (raw j) s.1 = true ↔ monoSet (host j c) (subset s) := by
  have mem : raw j ∈ (Extend.reps 4).toList := by
    unfold raw; rw [Array.getElem?_eq_getElem hj]; simp
  have hh : complete (raw j) fixed.1 = true := List.all_eq_true.mp red_hosts _ mem
  have red := (translate_list j c fixed_mem).mp hh
  rw [translate_list j c hs]
  constructor
  · intro h; exact ⟨c,h⟩
  · rintro ⟨d,hd⟩
    have he := tone_unique fixed_mem hs red (show colour _ d _ from hd)
    subst d
    exact hd

end Comparison.Enum11
