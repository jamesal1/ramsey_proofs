module

public import Discard.Ramsey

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

lemma sparse_square {t : ℝ} (ht : 0 < t) (ha : α G w ≤ t) :
    N w ^ 2 ≤ 4*t*(N w + M G w) := by
  have hn : 0 ≤ N w := by unfold N; positivity
  have hm : 0 ≤ M G w := mp
  by_cases hz : N w = 0
  · rw [hz]; simp; positivity
  have hp : 0 < N w := lt_of_le_of_ne hn (Ne.symm hz)
  have hu := (greedy G w (show 0 < N w / (2*t) by positivity)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) le_rfl)
  field_simp at hu
  nlinarith [mul_nonneg ht.le hn]

/-- Count edges inside each hit set in both orders. The factor four comes
from the elementary greedy bound, and open neighborhoods suffice for a lower
bound on the number of pages lost. -/
lemma pairs {t B Z : ℝ} (ht : 0 < t) (ha : α G s ≤ t)
    (hw : w ⊆ s) (hp : 0 ≤ B) (hc : Cap G s B) (hd : M G w ≤ N w * Z) :
    ∑ i ∈ s, deg G w i ^ 2 ≤
      4*t*((∑ i ∈ s, deg G w i) + B * (N w * Z)) := by
  have hb : ∑ i ∈ s, M G (link G w i) ≤ B * (N w * Z) := by
    have eq (i : V) : M G (link G w i) =
        ∑ j ∈ w, ∑ k ∈ w, a G j k * (a G j i * a G k i) := by
      unfold M deg link
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_filter]
      by_cases p : G.Adj i j
      · simp only [ite_eq_left p]
        refine sum_congr rfl fun k _ => ?_
        rw [asymm j i,asymm k i]
        by_cases h : G.Adj i k <;> simp [a,p,h]
      · simp [p,asymm j i,show a G i j = 0 by simp [a,p]]
    have e : ∑ i ∈ s, M G (link G w i) =
        ∑ j ∈ w, ∑ k ∈ w, a G j k * co G s j k := by
      simp only [eq, co,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [e]
    · apply le_trans _ (mul_le_mul_of_nonneg_left hd hp)
      simp only [M,deg,mul_sum]
      refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
      by_cases a' : G.Adj j k
      · simpa [a,a'] using hc j (hw hj) k (hw hk) a'
      · simp [a,a']
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hb) (by positivity))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [dlink]
  exact sparse_square ht ((monoA ((filter_subset _ _).trans hw)).trans ha)

lemma load_sum (G : SimpleGraph V) (s w : Finset V) :
    ∑ i ∈ s, deg G w i = ∑ j ∈ w, deg G s j := by
  unfold deg
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => asymm _ _

lemma loss_pow {m a : ℝ} (ha : 0 ≤ a) (hm : a ≤ m) (r : ℕ) :
    (r:ℝ)*m^r*a ≤ m*(m^r-(m-a)^r) + (r:ℝ)^2*m^(r-1)*a^2 := by
  have hh := ha.trans hm
  have hd := sub_nonneg.mpr hm
  induction r with
  | zero => simp
  | succ r ih =>
    have aux : m*(m^r-(m-a)^r) ≤ (r:ℝ)*m^r*a := by
      clear ih
      induction r with
      | zero => simp
      | succ r h =>
        rw [Nat.cast_succ,pow_succ,pow_succ (m-a)]
        linarith only [mul_le_mul_of_nonneg_left h hd,show 0 ≤ (r:ℝ)*m^r*a^2 by positivity]
    rw [Nat.cast_succ,Nat.succ_sub_one,pow_succ,pow_succ (m-a)]
    cases r with
    | zero => norm_num; nlinarith [sq_nonneg a]
    | succ r =>
      rw [Nat.succ_sub_one] at ih
      have A := mul_le_mul_of_nonneg_left ih hh
      have B := mul_le_mul_of_nonneg_left aux ha
      rw [pow_succ m r] at A B ⊢
      push_cast at A B ⊢
      linarith only [A,B,show 0 ≤ (r:ℝ)*m^r*m*a^2 by positivity,
        show 0 ≤ m^r*m*a^2 by positivity]


lemma power_est {m u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hm : u + a ≤ m) (r : ℕ) :
    (r:ℝ)*m^r*m*a ≤ m^2*(m^r-u^r) + (r:ℝ)^2*m^r*a^2 := by
  have mp : 0 ≤ m := by linarith
  have h := loss_pow ha (show a ≤ m by linarith) r
  have h' : u^r ≤ (m-a)^r := by gcongr; linarith
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.succ_sub_one] at h
    have z := mul_le_mul_of_nonneg_left h mp
    rw [pow_succ m r] at z ⊢
    linarith only [z,mul_le_mul_of_nonneg_left h' (sq_nonneg m)]

/-- Pages in a fixed original common neighborhood still present in s.
We keep tracking them even if one or both endpoints have disappeared. -/
def book (w : Finset V) (r : ℕ) (s : Finset V) := N (w ∩ s) ^ r

lemma book_mono (w : Finset V) (r : ℕ) {u : Finset V} (hu : u ⊆ s) :
    book w r u ≤ book w r s := by
  unfold book N
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (card_le_card
    (inter_subset_inter Subset.rfl hu))) _

lemma drop_est (i : V) :
    N (w ∩ drop G s i) + deg G (w ∩ s) i ≤ N (w ∩ s) := by
  have sub : w ∩ drop G s i ⊆ (w ∩ s).filter (fun j => ¬ G.Adj i j) := by
    intro j hj
    simp only [mem_inter,drop,mem_filter] at hj ⊢
    exact ⟨⟨hj.1,hj.2.1⟩,hj.2.2.1⟩
  rw [dlink]
  unfold link N
  rw [← Nat.cast_add,Nat.cast_le]
  exact (Nat.add_le_add_right (card_le_card sub) _).trans (by
    rw [add_comm,card_filter_add_card_filter_not])

lemma del_est {i : V} (hi : i ∈ s) :
    N (w ∩ del s i) + (if i ∈ w then 1 else 0) ≤ N (w ∩ s) := by
  by_cases hw : i ∈ w
  · have eq : w ∩ del s i = (w ∩ s).erase i := by
      ext; simp [del,ne_comm]; tauto
    have hh := mem_inter.mpr ⟨hw,hi⟩
    rw [eq,N,N,card_erase_of_mem hh,Nat.cast_sub (card_pos.mpr ⟨_,hh⟩)]
    simp [hw]
  · simp only [ite_eq_right hw,add_zero,N,Nat.cast_le]
    exact card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))

end Discard.Five
