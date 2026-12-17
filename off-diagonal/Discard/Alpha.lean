module

public import Discard.Rates

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

def Free (s : Finset V) : Prop := ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j
def pool := s.powerset.filter (Free G)
def α : ℝ := ((pool G s).sup Finset.card : ℕ)
variable {G s}
lemma realizes (G : SimpleGraph V) (s : Finset V) :
    ∃ t ⊆ s, Free G t ∧ N t = α G s := by
  have ne : (pool G s).Nonempty := ⟨∅,by simp [pool,Free]⟩
  obtain ⟨t,ht,e⟩ := exists_mem_eq_sup (s:=pool G s) ne Finset.card
  simp only [pool,mem_filter,mem_powerset] at ht
  exact ⟨t,ht.1,ht.2,by simp [N, α,e]⟩
lemma below {t : Finset V} (ht : t ⊆ s) (hf : Free G t) : N t ≤ α G s := by
  have hm : t ∈ pool G s := by simp [pool,ht,hf]
  unfold N α
  exact_mod_cast (le_sup (f:=Finset.card) hm : t.card ≤ (pool G s).sup Finset.card)
lemma apos (G : SimpleGraph V) (s : Finset V) : 0 ≤ α G s := by unfold α; positivity
lemma monoA {t : Finset V} (h : t ⊆ s) : α G t ≤ α G s := by
  obtain ⟨u,hu,hf,e⟩ := realizes G t
  rw [← e]; exact below (hu.trans h) hf

lemma takeA {i : V} (hi : i ∈ s) : α G (drop G s i) + 1 ≤ α G s := by
  obtain ⟨t,ht,hf,e⟩ := realizes G (drop G s i)
  have ha : ∀ j ∈ t, j ∈ s ∧ ¬ G.Adj i j ∧ i ≠ j := fun j hj => mem_filter.mp (ht hj)
  have hn : i ∉ t := fun h => (ha i h).2.2 rfl
  have he : N (insert i t) = α G (drop G s i) + 1 := by rw [← e]; simp [N,hn]
  rw [← he]
  apply below (insert_subset hi (show t ⊆ s from fun _ hj => (ha _ hj).1))
  intro j hj k hk
  rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
  · exact G.loopless.irrefl _
  · exact (ha _ hk').2.1
  · exact fun b => (ha _ hj').2.1 b.symm
  · exact hf _ hj' _ hk'

lemma mmono {t : Finset V} (ht : t ⊆ s) : M G t ≤ M G s := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (f:=deg G s) (fun i _ _ => dp i))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => ap _ _

lemma greedy (G : SimpleGraph V) (s : Finset V) {c : ℝ} (hc : 0 < c) :
    N s ≤ (1+c)*α G s + (1/c)*M G s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, deg G s i < c
    · obtain ⟨i,hi,hl⟩ := h
      have sub : drop G s i ⊆ s := filter_subset _ _
      have ss : drop G s i ⊂ s := ⟨sub,fun bad => by simpa [drop] using bad hi⟩
      linarith only [nDrop (G:=G) i hi,hl,ih _ ss, mul_le_mul_of_nonneg_left (takeA (G:=G) hi)
        (show 0 ≤ 1+c by positivity), mul_le_mul_of_nonneg_left (mmono (G:=G) sub)
        (show 0 ≤ 1/c by positivity)]
    · push Not at h
      have hM : N s*c ≤ M G s := by simpa [N,M] using sum_le_sum h
      apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (apos G s))
      rw [one_div,inv_mul_eq_div]
      exact (le_div_iff₀ hc).mpr hM

lemma alphaMove (G : SimpleGraph V) (s : Finset V) (h : V → ℝ) (hp : ∀ i, 0 ≤ h i) :
    N s ≤ Move G s h (α G) := by
  have hn : N s = ∑ _ ∈ s, (1 : ℝ) := by simp [N]
  rw [hn]
  refine sum_le_sum fun i hi => le_add_of_le_of_nonneg ?_ ?_
  · linarith [takeA (G:=G) hi]
  · exact mul_nonneg (hp i) (sub_nonneg.mpr (monoA (filter_subset _ _)))

end Discard
