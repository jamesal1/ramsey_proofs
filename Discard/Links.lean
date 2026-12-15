module

public import Discard.Deletion

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

def link (i : V) := s.filter (G.Adj i)
lemma dlink (i : V) : deg G s i = N (link G s i) := by simp [deg,N,link,a]
lemma clink (i j : V) : co G s i j = deg G (link G s i) j := by
  unfold co deg link
  rw [sum_filter]
  exact sum_congr rfl fun k _ => by by_cases h : G.Adj i k <;> simp [a,h]

variable {G s} {t : ℕ}
lemma link_free {n : ℕ} (h : G.CliqueFreeOn s (n+1)) {i : V} (hi : i ∈ s) :
    G.CliqueFreeOn (link G s i) n := by
  apply (h.of_succ G hi).subset G
  intro j hj
  exact mem_filter.mp hj

lemma alpha_lt (h : G.IndepSetFree t) : α G s < (t:ℝ) := by
  obtain ⟨u,_,hf,he⟩ := realizes G s
  rw [← he]
  unfold N
  suffices u.card < t by exact_mod_cast this
  by_contra! bad
  obtain ⟨v,hv,hc⟩ := exists_subset_card_eq bad
  exact h v ⟨fun _ hi _ hj _ => hf _ (hv hi) _ (hv hj),hc⟩

lemma tri_degree (h : G.CliqueFreeOn s 3) (ht : G.IndepSetFree t)
    {i : V} (hi : i ∈ s) : deg G s i ≤ (t:ℝ) := by
  rw [dlink]
  apply le_trans _ (alpha_lt (s:=s) ht).le
  refine below (filter_subset _ _) ?_
  intro j hj k hk hadj
  exact (SimpleGraph.cliqueFreeOn_two G).mp (link_free h hi) hj hk hadj.ne hadj

lemma tri_cap (h : G.CliqueFreeOn s 3) {A : ℝ} (ha : 0 ≤ A) : Cap G s A := by
  intro i hi j hj hij
  rw [clink,deg]
  have hj' : j ∈ link G s i := mem_filter.mpr ⟨hj,hij⟩
  have he : ∀ k ∈ link G s i, a G j k = 0 := by
    intro k hk
    have hn : ¬G.Adj j k := fun hadj =>
      (SimpleGraph.cliqueFreeOn_two G).mp (link_free h hi) hj' hk hadj.ne hadj
    simp [a,hn]
  rw [sum_eq_zero he]
  exact ha

lemma four_cap (h : G.CliqueFree 4) (ht : G.IndepSetFree t) : Cap G s (t:ℝ) := by
  intro i hi j hj hij
  rw [clink]
  exact tri_degree (link_free h.cliqueFreeOn hi) ht (mem_filter.mpr ⟨hj,hij⟩)

lemma mean_le {D : ℝ} (h : ∀ i ∈ s, deg G s i ≤ D) : M G s ≤ N s * D := by
  simpa [N,M] using sum_le_sum h

def gain (e : ℝ) := (1-e)*(1-40*e)
lemma gain_pos {e : ℝ} (h : e ≤ 1/100) : 0 < gain e :=
  mul_pos (by linarith) (by linarith)

lemma size_bound {L e b U : ℝ} (S : Scale L e b U)
    (hd : M G s ≤ N s * U) (hc : Cap G s (exp (L/2))) (ht : G.IndepSetFree t) :
    N s < (t:ℝ) * U / (gain e * L) := by
  have h := (independence S hd hc).trans_lt (alpha_lt ht)
  have lp : 0 < L := by linarith [S.lp]
  have up := S.up
  rw [lt_div_iff₀ (mul_pos (gain_pos S.small) lp)]
  unfold goal at h
  unfold gain
  field_simp at h
  linarith

lemma four_bound [Fintype V] (h : G.CliqueFree 4) (ht : G.IndepSetFree t)
    {L e b b' : ℝ} (hl : exp L = (t:ℝ))
    (S : Scale L e b t) (S' : Scale (2*L) e b' ((t:ℝ)*t/(gain e*L))) :
    (Fintype.card V : ℝ) < (t:ℝ)^3 / (2 * (gain e)^2 * L^2) := by
  have hm : M G univ ≤ N (univ : Finset V) * ((t:ℝ)*t/(gain e*L)) := by
    apply mean_le
    intro i hi
    have link3 : G.CliqueFreeOn (link G univ i) 3 := link_free h.cliqueFreeOn hi
    rw [dlink]
    exact (size_bound S (mean_le fun _ hj => tri_degree link3 ht hj)
      (tri_cap link3 (exp_pos _).le) ht).le
  have hc : Cap G (univ : Finset V) (exp (2*L/2)) := by
    rw [show 2*L/2 = L by ring,hl]; exact four_cap h ht
  have r := size_bound S' hm hc ht
  apply lt_of_lt_of_eq r
  have lp : 0 < L := by linarith [S.lp]
  have hp := gain_pos S.small
  field_simp

end Discard
