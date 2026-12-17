module

public import Discard.FactorParams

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

variable {L e c C : ℝ} {m t : ℕ}

/-- An order estimate on arbitrary induced sets so that it can be used
inside each link, without any change of the vertex type. -/
def Upper (m : ℕ) (c : ℝ) : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ {V : Type} (G : SimpleGraph V) (s : Finset V),
    G.CliqueFreeOn s (m+2) → G.IndepSetFree t → N s < prev m t (log t) c

lemma choose_error {k : ℕ} (hk : 0 < (k:ℝ)) (hc : 0 < c) (hC : 0 < C)
    (gap : c < C*k) :
    ∃ e : ℝ, 0 < e ∧ err k e ≤ 1/10000 ∧ e ≤ c ∧ e ≤ 1 ∧
      c ≤ C*k*(1-2000*err k e) := by
  let e := min (min c 1) (min (1/10000/((k:ℝ)*k)) ((C*k-c)/(C*k*2000*k*k)))
  have he : 0 < e := by unfold e; have := sub_pos.mpr gap; positivity
  have h : e ≤ min c 1 := min_le_left _ _
  have h' : e ≤ min (1/10000/((k:ℝ)*k)) ((C*k-c)/(C*k*2000*k*k)) := min_le_right _ _
  refine ⟨e,he,?_,h.trans (min_le_left _ _),h.trans (min_le_right _ _),?_⟩
  · unfold err; rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (h'.trans (min_le_left _ _))
  · have H := (le_div_iff₀ (show 0 < C*k*2000*k*k by positivity)).mp (h'.trans (min_le_right _ _))
    unfold err; linarith only [H]

lemma convert_gain (ht : 0 < (t:ℝ)) (hl : 0 < L) (hc : 0 < c)
    (he : err (m+1) e ≤ 1/10000)
    (hC : c ≤ C*↑(m+1)*(1-2000*err (m+1) e))
    {n : ℝ} (H : n / prev m t L c * (span (m+1) L * (1-2000*err (m+1) e)) < t) :
    n < prev (m+1) t L C := by
  have hp : 0 < 1-2000*err (m+1) e := by linarith
  have hq : 0 < (↑(m+1):ℝ) := by positivity
  unfold prev span at *
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (mul_nonneg hq.le hp.le)
  field_simp at H
  rw [pow_succ _ (m+1),pow_succ L m]
  linarith only [H,mul_le_mul_of_nonneg_right hC
    (show 0 ≤ (t:ℝ)^(m+1)*t by positivity)]

/-- A coefficient c for row m+2 gives any C > c/(m+1) for row m+3. -/
theorem transfer (hm : 3 ≤ m+1) (hc : 0 < c) (hC : 0 < C)
    (gap : c < C*↑(m+1)) (old : Upper m c) : Upper (m+1) C := by
  obtain ⟨e,he,hs,hec,heu,heC⟩ := choose_error (by positivity) hc hC gap
  obtain ⟨T,hT⟩ := old
  let X := max (max (200/e^5) (1/e)) (extra (m+1)/e)
  refine ⟨max T ⌈exp X⌉₊,?_⟩
  intro t ht V G s h hi
  have ht' : exp X ≤ t := Nat.ceil_le.mp ((le_max_right _ _).trans ht)
  have bnd : exp (max (200/e^5) (1/e)) ≤ t :=
    (exp_le_exp.mpr (le_max_left _ _)).trans ht'
  obtain ⟨tp,hl,hx,_⟩ := threshold he bnd
  have hbig : extra (m+1) ≤ e*log t := by
    rw [mul_comm e]
    exact (div_le_iff₀ he).mp ((le_max_right _ _).trans ((le_log_iff_exp_le tp).mpr ht'))
  obtain ⟨r,A,h6⟩ := parameterize hm he hs hec (exp_log tp) hl hx hbig
  have hd : M G s ≤ N s * prev m t (log t) c := by
    apply mean_le
    intro i hi'
    rw [dlink]
    exact (hT t ((le_max_left _ _).trans ht) G _ (link_free h hi') hi).le
  exact convert_gain tp hl hc hs heC (graph_gain A (exp_log tp) h6 h hi hd)

end Discard.Factor
