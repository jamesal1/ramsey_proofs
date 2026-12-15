module

public import Discard.Asymptotic

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-- The usual two-colour forcing property on n vertices. -/
def Forces (k t n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), (∃ s, G.IsNClique k s) ∨ (∃ s, G.IsNIndepSet t s)

/-- Least forcing order. The theorem below supplies a witness for the
infimum for every t in its range. -/
def ramsey (k t : ℕ) : ℕ := sInf {n : ℕ | Forces k t n}

lemma threshold {e : ℝ} {t : ℕ} (he : 0 < e) (ht : exp (max (200/e^5) (1/e)) ≤ t) :
    0 < (t:ℝ) ∧ 0 < log t ∧ 200 ≤ e^5 * log t ∧ 1 ≤ e * log t := by
  have tp : 0 < (t:ℝ) := lt_of_lt_of_le (exp_pos _) ht
  have h0 := (le_log_iff_exp_le tp).mpr ht
  have hx : 200 ≤ e^5 * log t := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < e^5)).mp ((le_max_left _ _).trans h0)
  have h1 : 1 ≤ e * log t := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp ((le_max_right _ _).trans h0)
  have hl : 0 < log t := by nlinarith
  exact ⟨tp,hl,hx,h1⟩

theorem forcing_bound {e : ℝ} (he : 0 < e) (hs : e ≤ 1/1000) (t : ℕ)
    (ht : exp (max (200/e^5) (1/e)) ≤ t) :
    ∃ n : ℕ, Forces 4 t n ∧ (n:ℝ) ≤ (1/2+200*e)*(t:ℝ)^3/(log t)^2 := by
  obtain ⟨tp,hl,hx,h1⟩ := threshold he ht
  let B := (1/2+100*e)*(t:ℝ)^3/(log t)^2
  refine ⟨⌈B⌉₊,?_,?_⟩
  · intro G
    by_contra! bad
    have h4 : G.CliqueFree 4 := bad.1
    have hi : G.IndepSetFree t := bad.2
    have h := avoiding_order G he hs (exp_log tp) hl hx h1 h4 hi
    rw [Fintype.card_fin] at h
    exact (Nat.le_ceil B).not_gt h
  · have hb : 0 ≤ B := by unfold B; positivity
    apply (Nat.ceil_lt_add_one hb).le.trans
    have hlt : log t ≤ t := by linarith [log_le_sub_one_of_pos tp]
    have he1 : 1 ≤ e*t := h1.trans (mul_le_mul_of_nonneg_left hlt he.le)
    have sq : log t ^ 2 ≤ (t:ℝ)^2 := by gcongr
    unfold B
    field_simp
    linarith only [sq, mul_le_mul_of_nonneg_right he1 (sq_nonneg (t:ℝ)),sq_nonneg (t:ℝ)]

/-- For every positive error there is a threshold beyond which
R(4,t) ≤ (1/2 + error) t³ / (log t)². The conclusion also exhibits
a forcing order, to avoid reliance on any convention for an empty infimum. -/
theorem ramsey_four (δ : ℝ) (hδ : 0 < δ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      (∃ n : ℕ, Forces 4 t n ∧ (n:ℝ) ≤ (1/2+δ)*(t:ℝ)^3/(log t)^2) ∧
      (ramsey 4 t : ℝ) ≤ (1/2+δ)*(t:ℝ)^3/(log t)^2 := by
  let e := min (δ/200) (1/1000)
  have he : 0 < e := by unfold e; positivity
  have hs : e ≤ 1/1000 := min_le_right _ _
  have hd : 200*e ≤ δ := by linarith [show e ≤ δ/200 from min_le_left _ _]
  refine ⟨⌈exp (max (200/e^5) (1/e))⌉₊,?_⟩
  intro t ht
  obtain ⟨n,hn,hb⟩ := forcing_bound he hs t (Nat.ceil_le.mp ht)
  have h : (n:ℝ) ≤ (1/2+δ)*(t:ℝ)^3/(log t)^2 := hb.trans (by gcongr)
  have hmin : ramsey 4 t ≤ n := Nat.sInf_le (s:={n : ℕ | Forces 4 t n}) hn
  exact ⟨⟨n,hn,h⟩,(Nat.cast_le.mpr hmin).trans h⟩

end Discard
