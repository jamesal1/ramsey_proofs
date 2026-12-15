module

public import Discard.TowerThinning

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Factor
open Five Law
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

variable {j m t : ℕ}

/-- Recursively intersect with the neighborhoods of vertices in the current
common neighborhood. Each such extension increases the clique size by one. -/
def tree (G : SimpleGraph V) : ℕ → Finset V → Books V
  | 0, w => {(0,w)}
  | j+1, w => insert (j+1,w) (w.biUnion fun i => tree G j (link G w i))

def forest (G : SimpleGraph V) (s : Finset V) (m : ℕ) :=
  (sets G s).biUnion (tree G (m-2))

lemma root_mem (G : SimpleGraph V) (w : Finset V) (j : ℕ) : (j,w) ∈ tree G j w := by
  cases j <;> simp [tree]

lemma labels (h : G.CliqueFreeOn w (j+2)) :
    ∀ a ∈ tree G j w, a.1 ≤ j ∧ G.CliqueFreeOn a.2 (a.1+2) ∧
      (0 < a.1 → ∀ i ∈ a.2, (a.1-1,link G a.2 i) ∈ tree G j w) := by
  induction j generalizing w with
  | zero =>
    intro a ha
    rw [tree,mem_singleton] at ha
    subst a; exact ⟨le_rfl,h,by simp⟩
  | succ j ih =>
    intro a ha
    rw [tree,mem_insert,mem_biUnion] at ha
    rcases ha with rfl|⟨i,hi,ha⟩
    · refine ⟨le_rfl,h,fun _ i hi => ?_⟩
      rw [tree]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,root_mem _ _ _⟩)
    · obtain ⟨hb,hf,he⟩ := ih (link_free h hi) a ha
      refine ⟨by omega,hf,fun hp v hv => ?_⟩
      rw [tree]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,he hp v hv⟩)

lemma root_free (hm : 3 ≤ m) (h : G.CliqueFreeOn s (m+2)) (hw : w ∈ sets G s) :
    G.CliqueFreeOn w (m-2+2) := by
  rw [Nat.sub_add_cancel (by omega)]
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hw
  simp only [mem_filter,mem_product] at hp
  exact link_free (link_free h hp.1.1) (mem_filter.mpr ⟨hp.1.2,hp.2⟩)

/-- Every vertex inside a monitored set extends its defining clique.
Thus the next level bounds all internal degrees in every remainder. -/
lemma make_family (hm : 3 ≤ m) (h : G.CliqueFreeOn s (m+2)) (hi : G.IndepSetFree t)
    (ht : 1 ≤ (t:ℝ)) : Family G s (forest G s m) m t := by
  refine ⟨(alpha_lt hi).le,ht,?_,?_,?_⟩
  · intro a ha
    obtain ⟨w,hw,ha⟩ := mem_biUnion.mp ha
    exact (labels (root_free hm h hw) a ha).1
  · intro u hu B H a ha
    obtain ⟨w,hw,ha⟩ := mem_biUnion.mp ha
    obtain ⟨_,hf,he⟩ := labels (root_free hm h hw) a ha
    apply mean_le
    intro i hi'
    have hv := (mem_inter.mp hi').1
    rw [child]
    split
    next hz =>
      rw [hz] at hf
      have z (v) (hv' : v ∈ a.2 ∩ u) : Discard.a G i v = 0 := by
        have hn : ¬ G.Adj i v := fun e =>
          (SimpleGraph.cliqueFreeOn_two G).mp hf hv (mem_inter.mp hv').1 e.ne e
        simp [Discard.a,hn]
      exact (sum_eq_zero z).le
    next hn =>
      have ha' : (a.1-1,link G a.2 i) ∈ forest G s m :=
        mem_biUnion.mpr ⟨w,hw,he (Nat.pos_of_ne_zero hn) i hv⟩
      have eq : link G (a.2 ∩ u) i = link G a.2 i ∩ u := by ext; simp [link]; tauto
      rw [dlink,eq]
      exact H _ ha'
  · intro u hu B H i hi' j hj he
    let W := link G (link G s i) j
    have hw : W ∈ sets G s :=
      mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨hu hi',hu hj⟩,he⟩,rfl⟩
    have hw' : (m-2,W) ∈ forest G s m := mem_biUnion.mpr ⟨W,hw,root_mem _ _ _⟩
    have eq : W ∩ u = link G (link G u i) j := by
      ext v; simp only [W,link,mem_inter,mem_filter]
      exact ⟨fun a => ⟨⟨a.2,a.1.1.2⟩,a.1.2⟩,fun a => ⟨⟨⟨hu a.1.1,a.1.2⟩,a.2⟩,a.1.1⟩⟩
    rw [clink,dlink,← eq]
    exact H _ hw'

lemma tree_size (G : SimpleGraph V) (j : ℕ) (w : Finset V) :
    (tree G j w).card ≤ (1+w.card)^j := by
  induction j generalizing w with
  | zero => simp [tree]
  | succ j ih =>
    rw [tree]
    apply (card_insert_le _ _).trans
    have h (i) (_hi : i ∈ w) : (tree G j (link G w i)).card ≤ (1+w.card)^j := by
      apply (ih _).trans
      have : (link G w i).card ≤ w.card := card_le_card (filter_subset _ _)
      gcongr
    have H := card_biUnion_le.trans (sum_le_sum h)
    simp only [sum_const,nsmul_eq_mul] at H
    have H' : 1 ≤ (1+w.card)^j := Nat.one_le_pow j _ (by omega)
    rw [pow_succ]
    nlinarith

lemma forest_size (G : SimpleGraph V) (s : Finset V) (m : ℕ) (hm : 3 ≤ m) :
    ((forest G s m).card:ℝ) ≤ (1+N s)^m := by
  have h (w) (hw : w ∈ sets G s) : (tree G (m-2) w).card ≤ (1+s.card)^(m-2) := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hw
    apply (tree_size _ _ _).trans
    have hh : (link G (link G s i) j).card ≤ s.card :=
      card_le_card ((filter_subset _ _).trans (filter_subset _ _))
    gcongr
  have H := card_biUnion_le.trans (sum_le_sum h)
  simp only [sum_const,nsmul_eq_mul] at H
  have H' : ((forest G s m).card:ℝ) ≤ (sets G s).card*(1+N s)^(m-2) := by
    unfold forest N; exact_mod_cast H
  apply H'.trans
  have hn : 0 ≤ N s := by unfold N; positivity
  have hc : ((sets G s).card:ℝ) ≤ (1+N s)^2 := sets_card.trans (by gcongr;linarith)
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  rw [← pow_add,show 2+(m-2)=m by omega]

end Discard.Factor
