module

public import Discard.CliqueTree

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

variable {m j r t : ℕ} {L e U b : ℝ}

/-- A crude bound suffices to initialize every monitored set. -/
lemma rough (h : G.CliqueFreeOn s (j+2)) (hi : G.IndepSetFree t) (ht : 1 ≤ (t:ℝ)) :
    N s ≤ (6*(t:ℝ))^(j+1) := by
  induction j generalizing s with
  | zero =>
    have hf : Free G s := by
      intro i hi' k hk a
      exact (SimpleGraph.cliqueFreeOn_two G).mp h hi' hk a.ne a
    apply (below Subset.rfl hf).trans
    exact (alpha_lt hi).le.trans (by norm_num; linarith)
  | succ j ih =>
    let A := (6*(t:ℝ))^(j+1)
    have ha : 1 ≤ A := one_le_pow₀ (by linarith)
    have hp : 0 < A := by linarith
    have hm : M G s ≤ N s * A := by
      apply mean_le
      intro i hi'
      rw [dlink]
      exact ih (link_free h hi')
    have H := greedy G s (show 0 < 2*A by positivity)
    have h' : 1/(2*A)*M G s ≤ N s/2 := by
      apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
      exact le_of_eq (by field_simp)
    rw [pow_succ _ (j+1)]
    change N s ≤ A * _
    linarith only [H,h',mul_le_mul_of_nonneg_left (alpha_lt (s:=s) hi).le
      (show 0 ≤ 1+2*A by positivity),mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (t:ℝ))]

lemma rough_exp (h : G.CliqueFreeOn s (j+2)) (hi : G.IndepSetFree t)
    (ht : exp L = (t:ℝ)) (hl : 0 ≤ L) :
    N s ≤ exp (((j:ℝ)+1)*(L+6)) := by
  have tp : 1 ≤ (t:ℝ) := ht ▸ one_le_exp_iff.mpr hl
  apply (rough h hi tp).trans
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_comm L,exp_add,ht]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (6:ℝ)]) (by positivity)

lemma frame (A : Params m L e U b r) (ht : exp L = (t:ℝ))
    (hbig : 6*(m:ℝ) ≤ e*L) (h : G.CliqueFreeOn s (m+2)) (hi : G.IndepSetFree t)
    (ns : 1 ≤ N s) (hd : M G s ≤ N s*U) :
    Frame G s (forest G s m) m L e b U r := by
  have hm := A.row
  have hl : 0 ≤ L := by linarith [A.lp]
  have hL : 6 ≤ L := by nlinarith [A.rowR,A.main.small]
  have H : N s ≤ exp (3*span m L) := by
    apply (rough_exp h hi ht hl).trans
    rw [exp_le_exp]
    unfold span
    linarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right A.rowR hl]
  have P : Family G s (forest G s m) m (exp L) := by
    rw [ht]
    exact make_family hm h hi (ht ▸ one_le_exp_iff.mpr hl)
  refine ⟨A,P,ns,H,?_,?_,hd⟩
  · apply (forest_size G s m hm).trans
    have h1 : 1+N s ≤ exp (10*span m L) := by
      have hu : 2 ≤ exp (7*span m L) := by linarith [add_one_le_exp (7*span m L),A.D]
      rw [show 10*span m L = 7*span m L+3*span m L by ring,exp_add]
      linarith [mul_le_mul_of_nonneg_right hu (exp_pos (3*span m L)).le]
    apply (pow_le_pow_left₀ (by linarith) h1 m).trans
    rw [← exp_nat_mul,budget]
    exact le_of_eq (by congr 1; ring)
  · intro a ha
    have hj := P.index a ha
    have hj' : (a.1:ℝ)+1 ≤ m := by exact_mod_cast (show a.1+1 ≤ m by omega)
    obtain ⟨w,hw,ha⟩ := mem_biUnion.mp ha
    have hf := (labels (root_free hm h hw) a ha).2.1
    have hn : N (a.2 ∩ s) ≤ N a.2 := Nat.cast_le.mpr (card_le_card inter_subset_left)
    apply hn.trans ((rough_exp hf hi ht hl).trans _)
    rw [exp_le_exp];linarith

/-- Independence estimate specialized to a graph avoiding both targets. -/
theorem graph_gain (A : Params m L e U b r) (ht : exp L = (t:ℝ))
    (hbig : 6*(m:ℝ) ≤ e*L) (h : G.CliqueFreeOn s (m+2)) (hi : G.IndepSetFree t)
    (hd : M G s ≤ N s*U) :
    N s/U * (span m L*(1-2000*err m e)) < (t:ℝ) := by
  by_cases ns : 1 ≤ N s
  · exact (thinning (frame A ht hbig h hi ns hd)).trans_lt (alpha_lt hi)
  have hz : s.card = 0 := by
    unfold N at ns
    exact Nat.eq_zero_of_not_pos (fun h => ns (by exact_mod_cast h))
  have tp : 0 < (t:ℝ) := ht ▸ exp_pos _
  simpa [N,hz] using tp

end Discard.Factor
