module

public import Discard.Thinning

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Five
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

variable {L e b b' : ℝ} {t : ℕ}

/-- All original edge common neighborhoods, with duplicates removed. -/
def sets (G : SimpleGraph V) (s : Finset V) :=
  ((s ×ˢ s).filter fun p => G.Adj p.1 p.2).image (fun p => link G (link G s p.1) p.2)

lemma sets_card : ((sets G s).card:ℝ) ≤ N s ^ 2 := by
  unfold sets N
  have h := card_image_le (f:=fun p : V × V => link G (link G s p.1) p.2)
    (s:=(s ×ˢ s).filter fun p => G.Adj p.1 p.2)
  have h' := h.trans (card_filter_le _ _)
  rw [card_product,← sq] at h'
  exact_mod_cast h'

lemma sets_free (h : G.CliqueFree 5) {w : Finset V} (hw : w ∈ sets G s) :
    G.CliqueFreeOn w 3 := by
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hw
  simp only [mem_filter,mem_product] at hp
  exact link_free (link_free h.cliqueFreeOn hp.1.1) (mem_filter.mpr ⟨hp.1.2,hp.2⟩)

lemma family_five (h : G.CliqueFree 5) (hi : G.IndepSetFree t)
    (ht : exp L = (t:ℝ)) (hl : 0 < L) : Family G s (sets G s) (exp L) := by
  refine ⟨ht.symm ▸ (alpha_lt hi).le,one_le_exp_iff.mpr hl.le,?_,?_⟩
  · intro u hu w hw
    have h3 : G.CliqueFreeOn (w ∩ u : Finset V) 3 := by
      apply (sets_free h hw).subset G
      intro i h
      exact (mem_inter.mp h).1
    rw [ht]
    exact mean_le fun i hi' => tri_degree h3 hi hi'
  · intro u hu B hB i hi' j hj he
    have hw : link G (link G s i) j ∈ sets G s :=
      mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨hu hi',hu hj⟩,he⟩,rfl⟩
    have eq : link G (link G s i) j ∩ u = link G (link G u i) j := by
      ext v; simp only [link,mem_inter,mem_filter]
      exact ⟨fun a => ⟨⟨a.2,a.1.1.2⟩,a.1.2⟩,fun a => ⟨⟨⟨hu a.1.1,a.1.2⟩,a.2⟩,a.1.1⟩⟩
    rw [clink,dlink,← eq]
    exact hB _ hw

def ceiling (t : ℕ) (L e : ℝ) := (t:ℝ)^3 / (2 * gain e^2 * L^2)

lemma five_bounds (h : G.CliqueFree 5) (hi : G.IndepSetFree t)
    (ht : exp L = (t:ℝ)) (S : Scale L e b t)
    (S' : Scale (2*L) e b' ((t:ℝ)*t/(gain e*L))) (hL : 1 ≤ gain e * L) :
    M G s ≤ N s * ceiling t L e ∧ ∀ w ∈ sets G s, N (w ∩ s) ≤ exp (2*L) := by
  have tp := S.up
  have lp : 0 < L := by linarith [S.lp]
  have gp := gain_pos S.small
  constructor
  · apply mean_le
    intro i hi'
    have h4 : G.CliqueFreeOn (link G s i) 4 := link_free h.cliqueFreeOn hi'
    have hm : M G (link G s i) ≤ N (link G s i) * ((t:ℝ)*t/(gain e*L)) := by
      apply mean_le
      intro j hj
      have h3 : G.CliqueFreeOn (link G (link G s i) j) 3 := link_free h4 hj
      rw [dlink]
      exact (size_bound S (mean_le fun _ hk => tri_degree h3 hi hk)
        (tri_cap h3 (exp_pos _).le) hi).le
    have hc : Cap G (link G s i) (exp (2*L/2)) := by
      rw [show 2*L/2 = L by ring,ht]
      intro j hj k hk he
      rw [clink]
      exact tri_degree (link_free h4 hj) hi (mem_filter.mpr ⟨hk,he⟩)
    rw [dlink]
    apply (size_bound S' hm hc hi).le.trans
    unfold ceiling
    exact le_of_eq (by field_simp)
  · intro w hw
    have h3 := sets_free h hw
    have hu := size_bound S (mean_le fun _ hk => tri_degree h3 hi hk)
      (tri_cap h3 (exp_pos _).le) hi
    rw [two_mul,exp_add,ht]
    have hn : N (w ∩ s) ≤ N w := Nat.cast_le.mpr (card_le_card inter_subset_left)
    exact hn.trans (hu.le.trans (div_le_self (by positivity) hL))

end Discard.Five
