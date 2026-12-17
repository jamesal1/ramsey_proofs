module

public import Discard.Links

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

variable {L e : ℝ}

lemma exponential_margin (he : 0 < e) (hl : 0 < L) (hx : 200 ≤ e^5 * L) :
    100*L*exp (-(e^2*L)) ≤ e := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ e^2*L by positivity)
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left h he.le, mul_le_mul_of_nonneg_right hx hl.le,
    show 0 < e^3*L by positivity,he]

lemma initial_scales {t : ℕ} (he : 0 < e) (hs : e ≤ 1/100) (hl : 0 < L)
    (ht : exp L = (t:ℝ)) (hx : 200 ≤ e^5 * L) (h1 : 1 ≤ e*L) :
    Scale L e (exp (-(e^2*L))) t ∧
    Scale (2*L) e (exp (-(e^2*(2*L)))) ((t:ℝ)*t/(gain e*L)) := by
  have h2 : 1 ≤ e*(2*L) := by linarith
  have hm := exponential_margin he (show 0 < 2*L by positivity)
    (show 200 ≤ e^5*(2*L) by linarith)
  refine ⟨⟨he,hs,h1,rfl,exponential_margin he hl hx,?_⟩,⟨he,hs,h2,rfl,hm,?_⟩⟩
  · rw [← ht,exp_le_exp]; linarith
  · have hL : gain e * L ≤ exp (e*(2*L)) := by
      have g : gain e ≤ 1 :=
        (mul_le_of_le_one_right (by linarith : 0 ≤ 1-e)
          (by linarith : 1-40*e ≤ 1)).trans (by linarith)
      have hee : e^2*(2*L) ≤ e*(2*L) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hm
      have hp := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hee) he.le
      have h3 : e * exp (e*(2*L)) ≤ exp (e*(2*L)) :=
        mul_le_of_le_one_left (exp_pos _).le (by linarith)
      linarith [mul_le_mul_of_nonneg_right g hl.le]
    rw [le_div_iff₀ (mul_pos (gain_pos hs) hl)]
    apply le_trans (mul_le_mul_of_nonneg_left hL (exp_pos _).le)
    rw [← ht,← exp_add,← exp_add]
    apply le_of_eq; congr 1; ring

lemma gain_estimate (he : 0 < e) (hs : e ≤ 1/1000) :
    1 ≤ (1/2+100*e)*(2*gain e^2) := by
  have hi : 1-41*e ≤ gain e := by unfold gain; nlinarith
  have hj : 1-82*e ≤ gain e^2 := by nlinarith [sq_nonneg (gain e - 1)]
  nlinarith only [mul_le_mul_of_nonneg_left hj (show 0 ≤ 1+200*e by positivity),
    mul_le_mul_of_nonneg_left hs he.le,he]

/-- Every avoiding graph satisfies the claimed order bound for an explicit
choice of the threshold on log t. -/
theorem avoiding_order [Fintype V] {t : ℕ}
    (he : 0 < e) (hs : e ≤ 1/1000)
    (ht : exp L = (t:ℝ)) (hl : 0 < L) (hx : 200 ≤ e^5 * L) (h1 : 1 ≤ e*L)
    (h : G.CliqueFree 4) (hi : G.IndepSetFree t) :
    (Fintype.card V : ℝ) < (1/2+100*e)*(t:ℝ)^3/L^2 := by
  obtain ⟨s1,s2⟩ := initial_scales he (by linarith) hl ht hx h1
  apply lt_of_lt_of_le (four_bound h hi ht s1 s2)
  have hp := gain_pos (show e ≤ 1/100 by linarith)
  rw [le_div_iff₀ (by positivity : 0 < L^2)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (gain_estimate he hs)
    (show 0 ≤ (t:ℝ)^3*L^2 by positivity)]

end Discard
