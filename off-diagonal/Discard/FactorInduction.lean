module

public import Discard.FactorStep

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

variable {c : ℝ} {m t : ℕ}

lemma base_three (hc : 1 < c) : Upper 1 c := by
  let e := min ((c-1)/100) (1/1000)
  have he : 0 < e := by have := sub_pos.mpr hc;unfold e;positivity
  have hs : e ≤ 1/1000 := min_le_right _ _
  have hδ : 1+100*e ≤ c := by linarith [show e ≤ (c-1)/100 from min_le_left _ _]
  refine ⟨⌈exp (max (200/e^5) (1/e))⌉₊,?_⟩
  intro t ht V G s h hi
  obtain ⟨tp,hl,hx,h1⟩ := threshold he (Nat.ceil_le.mp ht)
  have S := (initial_scales he (by linarith) hl (exp_log tp) hx h1).1
  have H := size_bound S (mean_le fun _ hv => tri_degree h hi hv)
    (tri_cap h (exp_pos _).le) hi
  have gp := gain_pos S.small
  have Hc : 1 ≤ c * gain e := by
    apply le_trans _ (mul_le_mul hδ (gain_lower (c:=e)) (by linarith) (by linarith))
    nlinarith
  apply H.trans_le
  unfold prev
  rw [pow_one]
  field_simp
  norm_num
  linarith only [mul_le_mul_of_nonneg_right Hc (sq_nonneg (t:ℝ))]

lemma base_four (hc : 1/2 < c) : Upper 2 c := by
  let e := min ((c-1/2)/100) (1/1000)
  have he : 0 < e := by have := sub_pos.mpr hc;unfold e;positivity
  have hs : e ≤ 1/1000 := min_le_right _ _
  have hδ : 1/2+100*e ≤ c := by linarith [show e ≤ (c-1/2)/100 from min_le_left _ _]
  refine ⟨⌈exp (max (200/e^5) (1/e))⌉₊,?_⟩
  intro t ht V G s h hi
  obtain ⟨tp,hl,hx,h1⟩ := threshold he (Nat.ceil_le.mp ht)
  obtain ⟨S,S'⟩ := initial_scales he (by linarith) hl (exp_log tp) hx h1
  have hm : M G s ≤ N s * ((t:ℝ)*t/(gain e*log t)) := by
    apply mean_le
    intro i hi'
    have h3 : G.CliqueFreeOn (link G s i) 3 := link_free h hi'
    rw [dlink]
    exact (size_bound S (mean_le fun _ hk => tri_degree h3 hi hk)
      (tri_cap h3 (exp_pos _).le) hi).le
  have hcap : Cap G s (exp (2*log t/2)) := by
    rw [show 2*log t/2 = log t by ring,exp_log tp]
    intro j hj k hk he
    rw [clink]
    exact tri_degree (link_free h hj) hi (mem_filter.mpr ⟨hk,he⟩)
  apply (size_bound S' hm hcap hi).trans_le
  have gp := gain_pos S.small
  have Hc := (gain_estimate he hs).trans (mul_le_mul_of_nonneg_right hδ
    (show 0 ≤ 2*gain e^2 by positivity))
  unfold prev
  field_simp
  norm_num
  linarith only [mul_le_mul_of_nonneg_right Hc (show 0 ≤ (t:ℝ)^3 by positivity)]

/-- Divide the leading coefficient by the row index at each step.
Choose the intermediate coefficient strictly between the two thresholds. -/
theorem factorial_upper (hm : 1 ≤ m) (hc : 1 < c * (m.factorial:ℝ)) : Upper m c := by
  induction m using Nat.strong_induction_on generalizing c with
  | ind m ih =>
    rcases m with _|m
    · omega
    rcases m with _|m
    · apply base_three; norm_num [Nat.factorial] at hc;exact hc
    rcases m with _|m
    · apply base_four; norm_num [Nat.factorial] at hc;linarith
    let j := m+2
    change 1 < c * (↑(j+1).factorial:ℝ) at hc
    rw [Nat.factorial_succ,Nat.cast_mul,← mul_assoc] at hc
    have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hj : 0 < (↑(j+1):ℝ) := by positivity
    have hcp : 0 < c := by
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hj.le) hf.le]
    obtain ⟨c',h',hgap⟩ := exists_between ((div_lt_iff₀ hf).mpr hc)
    have hp : 0 < c' := lt_trans (by positivity) h'
    exact transfer (m:=j) (by unfold j;omega) hp hcp hgap
      (ih j (by unfold j;omega) (by unfold j;omega) ((div_lt_iff₀ hf).mp h'))

end Discard.Factor
