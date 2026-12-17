module

public import Discard.CrossRun

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

namespace Info
open Sample

variable {E : Type} [Fintype E] {x y : E → ℝ} {A : V → E → ℝ}
variable {u b D β γ B C d q : ℝ} {k : ℕ} {p : Law s}

namespace Half
variable {w : Finset V} {r : ℕ} {z : ℝ}

def level (G : SimpleGraph V) : ℕ → Finset V → Finset (Finset V)
  | 0, s => {s}
  | r+1, s => s.biUnion fun v => level G r (link G s v)

lemma level_size (G : SimpleGraph V) (s : Finset V) (r : ℕ) :
    ((level G r s).card:ℝ) ≤ N s^r := by
  induction r generalizing s with
  | zero => simp [level]
  | succ r ih =>
    rw [level,pow_succ']
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum]
    have u (v) (_ : v ∈ s) : ((level G r (link G s v)).card:ℝ) ≤ N s ^ r :=
      (ih _).trans (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) _)
    simpa [N] using sum_le_sum u

lemma levels (hc : Links G r s B) (w) (hw : w ∈ level G r s) : N w ≤ B := by
  induction r generalizing s with
  | zero => simp only [level,mem_singleton] at hw; subst w; exact hc
  | succ r ih =>
    rw [level,mem_biUnion] at hw
    obtain ⟨v,hv,h⟩ := hw
    rw [Links] at hc
    exact ih (hc v hv) h

lemma restrict_level (sub : w ⊆ s) (test : ∀ a ∈ level G r s, N (a ∩ w) ≤ B) :
    Links G r w B := by
  induction r generalizing s w with
  | zero =>
    have h := test s (by simp [level])
    rw [inter_eq_right.mpr sub] at h; exact h
  | succ r ih =>
    rw [Links]
    intro v hv
    apply ih (s:=link G s v) (filter_subset_filter _ sub)
    intro a ha
    exact le_trans (show N (a ∩ link G w v) ≤ N (a ∩ w) from
      Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) (filter_subset _ _))))
      (test a (by rw [level,mem_biUnion]; exact ⟨v,sub hv,ha⟩))

def marks (G : SimpleGraph V) (s : Finset V) (r : ℕ) :=
  insert s (level G 2 s ∪ level G r s)

lemma cap_two (h : Cap G s B) : Links G 2 s B := by
  simp only [Links]
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  rw [← dlink,← clink]; exact h i hi j a b

def matrix (s : Finset V) (F : Finset (Finset V)) (B : ℝ) (v : V) (e : ↥F) :=
  B/(2*N s) + if v ∈ e.val then B/(2*max B (N e.val)) else 0

variable {F : Finset (Finset V)}
lemma limits (bp : 0 < B) (bn : B ≤ N s) (v : V) (e : ↥F) :
    B/(2*N s) ≤ matrix s F B v e ∧ matrix s F B v e ≤ 1 := by
  have ns := bp.trans_le bn
  have a := le_max_left B (N e.val)
  have b := bp.trans_le a
  unfold matrix
  split <;> constructor <;>
    linarith [show B/(2*N s) ≤ 1/2 by field_simp; linarith,
      show B/(2*max B (N e.val)) ≤ 1/2 by field_simp; linarith,
      show 0 ≤ B/(2*max B (N e.val)) by positivity]

lemma matrix_sum (s w : Finset V) (e : ↥F) :
    ∑ v ∈ w, matrix s F B v e =
    N w * (B/(2*N s)) + N (e.val ∩ w) * (B/(2*max B (N e.val))) := by
  have h : w.filter (fun v => v ∈ e.val) = e.val ∩ w := by ext; simp [and_comm]
  unfold matrix; rw [sum_add_distrib,← sum_filter,h]; simp [N]

lemma matrix_top (bp : 0 < B) (bn : B ≤ N s) (e : ↥F) :
    ∑ v ∈ s, matrix s F B v e ≤ B := by
  have ns := bp.trans_le bn
  have a : N (e.val ∩ s) ≤ max B (N e.val) :=
    le_trans (Nat.cast_le.mpr (card_le_card inter_subset_left)) (le_max_right _ _)
  have u := bp.trans_le (le_max_left B (N e.val))
  rw [matrix_sum]; field_simp
  linarith

lemma matrix_limit (bp : 0 < B) (bn : B ≤ N s)
    (ok : Safe (matrix s F B) (B*exp (-z)) w)
    (e : Finset V) (he : e ∈ F) :
    N w ≤ 4*N s*exp (-z) ∧ N (e ∩ w) ≤ 4*max B (N e)*exp (-z) := by
  have h := ok ⟨e,he⟩
  rw [matrix_sum] at h
  dsimp only at h
  have ns := bp.trans_le bn
  have u := bp.trans_le (le_max_left B (N e))
  have a : 0 ≤ N w := by unfold N; positivity
  have b : 0 ≤ N (e ∩ w) := by unfold N; positivity
  constructor
  · have c := (le_add_of_nonneg_right (by positivity : 0 ≤ N (e ∩ w)*(B/(2*max B (N e))))).trans h
    field_simp at c; linarith
  · have c := (le_add_of_nonneg_left (by positivity : 0 ≤ N w*(B/(2*N s)))).trans h
    field_simp at c; linarith

lemma matrix_links (bp : 0 < B) (bn : B ≤ N s)
    (ok : Safe (matrix s F B) (B*exp (-z)) w) (sub : w ⊆ s)
    (levels_mem : level G r s ⊆ F) (cap : Links G r s D) (le : B ≤ D)
    {b : ℝ} (u : 4*D*exp (-z) ≤ b) : Links G r w b := by
  apply restrict_level sub
  intro e he
  apply (matrix_limit bp bn ok e (levels_mem he)).2.trans
  exact le_trans (by gcongr; exact max_le le (levels cap e he)) u

end Half
end Info
end Discard.Hit
