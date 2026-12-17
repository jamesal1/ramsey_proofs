module

public import Discard.FiveOrder

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

theorem forcing_five {e : ℝ} (he : 0 < e) (hs : e ≤ 1/10000) (t : ℕ)
    (ht : exp (max (200/e^5) (1/e)) ≤ t) :
    ∃ n : ℕ, Forces 5 t n ∧ (n:ℝ) ≤ (1/6+2000*e)*(t:ℝ)^4/(log t)^3 := by
  obtain ⟨tp,hl,hx,h1⟩ := threshold he ht
  let B := (1/6+1000*e)*(t:ℝ)^4/(log t)^3
  refine ⟨⌈B⌉₊,?_,?_⟩
  · intro G
    by_contra! bad
    have h5 : G.CliqueFree 5 := bad.1
    have hi : G.IndepSetFree t := bad.2
    have h := Five.avoiding_five (s:=univ) he hs (exp_log tp) hl hx h1 h5 hi
    rw [N,card_univ,Fintype.card_fin] at h
    exact (Nat.le_ceil B).not_gt h
  · have hb : 0 ≤ B := by unfold B; positivity
    apply (Nat.ceil_lt_add_one hb).le.trans
    have hlt : log t ≤ t := by linarith [log_le_sub_one_of_pos tp]
    have he1 : 1 ≤ e*t := h1.trans (mul_le_mul_of_nonneg_left hlt he.le)
    have sq : log t ^ 3 ≤ (t:ℝ)^3 := by gcongr
    unfold B
    field_simp
    linarith only [sq, mul_le_mul_of_nonneg_right he1 (show 0 ≤ (t:ℝ)^3 by positivity),show 0 ≤ (t:ℝ)^3 by positivity]

/-- For every positive error there is a threshold beyond which
R(5,t) ≤ (1/6 + error) t⁴ / (log t)³. The conclusion also exhibits
a forcing order, to avoid reliance on any convention for an empty infimum. -/
theorem ramsey_five (δ : ℝ) (hδ : 0 < δ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      (∃ n : ℕ, Forces 5 t n ∧ (n:ℝ) ≤ (1/6+δ)*(t:ℝ)^4/(log t)^3) ∧
      (ramsey 5 t : ℝ) ≤ (1/6+δ)*(t:ℝ)^4/(log t)^3 := by
  let e := min (δ/2000) (1/10000)
  have he : 0 < e := by unfold e; positivity
  have hs : e ≤ 1/10000 := min_le_right _ _
  have hd : 2000*e ≤ δ := by linarith [show e ≤ δ/2000 from min_le_left _ _]
  refine ⟨⌈exp (max (200/e^5) (1/e))⌉₊,?_⟩
  intro t ht
  obtain ⟨n,hn,hb⟩ := forcing_five he hs t (Nat.ceil_le.mp ht)
  have h : (n:ℝ) ≤ (1/6+δ)*(t:ℝ)^4/(log t)^3 := hb.trans (by gcongr)
  have hmin : ramsey 5 t ≤ n := Nat.sInf_le (s:={n : ℕ | Forces 5 t n}) hn
  exact ⟨⟨n,hn,h⟩,(Nat.cast_le.mpr hmin).trans h⟩

end Discard
