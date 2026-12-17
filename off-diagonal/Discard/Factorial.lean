module

public import Discard.FactorInduction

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

def coefficient (m : ℕ) : ℝ := 1 / (m.factorial:ℝ)

theorem forcing (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    ∃ n : ℕ, Forces (m+2) t n ∧ (n:ℝ) ≤ prev m t (log t) (coefficient m+δ) := by
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hc : 1 < (coefficient m+δ/2)*(m.factorial:ℝ) := by
    unfold coefficient
    rw [add_mul,div_mul_cancel₀ _ hf.ne']
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨T,hT⟩ := factorial_upper hm hc
  refine ⟨max T ⌈exp (1+2/δ)⌉₊,?_⟩
  intro t ht
  have h : exp (1+2/δ) ≤ (t:ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans ht)
  have tp : 0 < (t:ℝ) := lt_of_lt_of_le (exp_pos _) h
  have hl : 0 < log t := lt_of_lt_of_le (by positivity) ((le_log_iff_exp_le tp).mpr h)
  let B := prev m t (log t) (coefficient m+δ/2)
  refine ⟨⌈B⌉₊,?_,?_⟩
  · intro G
    by_contra! bad
    have hK : G.CliqueFree (m+2) := bad.1
    have hi : G.IndepSetFree t := bad.2
    have H := hT t ((le_max_left _ _).trans ht) G univ hK.cliqueFreeOn hi
    rw [N,card_univ,Fintype.card_fin] at H
    exact (Nat.le_ceil B).not_gt H
  · have hb : 0 ≤ B := by unfold B prev coefficient; positivity
    apply (Nat.ceil_lt_add_one hb).le.trans
    have hlt : log t ≤ t := by linarith [log_le_sub_one_of_pos tp]
    have hp : 2 ≤ δ*t := by
      rw [mul_comm];apply (div_le_iff₀ hδ).mp
      linarith [add_one_le_exp (1+2/δ)]
    have hpow : (log t)^m ≤ (t:ℝ)^m := pow_le_pow_left₀ hl.le hlt _
    unfold B prev
    rw [pow_succ]
    field_simp
    linarith only [hpow,mul_le_mul_of_nonneg_right hp (show 0 ≤ (t:ℝ)^m by positivity)]

end Discard.Factor

namespace Discard
/-- The factorial upper coefficient for every fixed forbidden clique size k ≥ 3.
Both the forcing order and the bound on the least such order are explicit
in the conclusion. The threshold is allowed to depend on k and δ. -/
theorem ramsey_factorial (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      (∃ n : ℕ, Forces k t n ∧
        (n:ℝ) ≤ (1/((k-2).factorial:ℝ)+δ)*(t:ℝ)^(k-1)/(log t)^(k-2)) ∧
      (ramsey k t:ℝ) ≤ (1/((k-2).factorial:ℝ)+δ)*(t:ℝ)^(k-1)/(log t)^(k-2) := by
  obtain ⟨T,hT⟩ := Factor.forcing (k-2) (by omega) δ hδ
  unfold Factor.prev Factor.coefficient at hT
  rw [show k-2+2=k by omega,show k-2+1=k-1 by omega] at hT
  refine ⟨T,?_⟩
  intro t ht
  obtain ⟨n,hn,hb⟩ := hT t ht
  have hmin : ramsey k t ≤ n := Nat.sInf_le (s:={n : ℕ | Forces k t n}) hn
  exact ⟨⟨n,hn,hb⟩,(Nat.cast_le.mpr hmin).trans hb⟩

end Discard
