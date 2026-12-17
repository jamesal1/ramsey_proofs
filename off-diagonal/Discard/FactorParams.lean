module

public import Discard.TowerGraph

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

variable {L e c : ℝ} {m t : ℕ}

/-- It is convenient to give the preceding degree ceiling a positive
coefficient c. The threshold can depend on c and the fixed row. -/
def prev (m t : ℕ) (L c : ℝ) := c*(t:ℝ)^(m+1)/L^m

lemma prev_large (he : 0 < e) (hs : e ≤ 1/100) (hc : e ≤ c)
    (ht : exp L = (t:ℝ)) (hl : 0 < L) (hx : 200 ≤ e^5*L) (hL : 1 ≤ L) :
    exp ((1-e)*span (m+1) L) ≤ prev m t L c := by
  have h := exponential_margin he hl hx
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h
  have hh : L ≤ e*exp (e*L) := by
    apply le_trans (by linarith : L ≤ 100*L)
    apply h.trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by nlinarith) hl.le)) he.le
  have hL' : L ≤ exp (e*L) := hh.trans (mul_le_of_le_one_left (exp_pos _).le (by linarith))
  have hc' : 1 ≤ c*exp (e*L) := hL.trans (hh.trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le))
  have hpow : L^m ≤ exp (e*span (m+1) L)*c := by
    have hu := mul_le_mul (pow_le_pow_left₀ hl.le hL' m) hc' zero_le_one (by positivity)
    rw [mul_one,← exp_nat_mul, mul_comm c,← mul_assoc,← exp_add] at hu
    unfold span
    push_cast
    convert hu using 3
    ring
  unfold prev
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hpow (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add,← ht,← exp_nat_mul]
  rw [show (1-e)*span (m+1) L+e*span (m+1) L = span (m+1) L by ring, mul_comm]
  exact le_rfl

def extra (k : ℕ) : ℝ := 60*(k:ℝ)*k+10

/-- The power r depends only on the row and error, never on t. -/
lemma parameterize (hm : 3 ≤ m+1)
    (he : 0 < e) (hs : err (m+1) e ≤ 1/10000) (hc : e ≤ c)
    (ht : exp L = (t:ℝ)) (hl : 0 < L) (hx : 200 ≤ e^5*L)
    (hbig : extra (m+1) ≤ e*L) :
    ∃ r : ℕ, Params (m+1) L e (prev m t L c) (exp (-(e^2*span (m+1) L))) r ∧
      6*(↑(m+1):ℝ) ≤ e*L := by
  let k := m+1
  change 3 ≤ k at hm
  change err k e ≤ _ at hs
  change extra k ≤ _ at hbig
  have hk : 3 ≤ (k:ℝ) := by exact_mod_cast hm
  have he' : e ≤ 1/100 := by
    apply le_trans _ (show err k e ≤ 1/100 by linarith)
    unfold err
    exact (le_mul_of_one_le_right he.le (by linarith : 1 ≤ (k:ℝ))).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  unfold extra at hbig
  have h1 : 1 ≤ e*L := by nlinarith [sq_nonneg (k:ℝ)]
  have h2 : 6*(k:ℝ) ≤ e*L := by nlinarith
  have hl' : 1 ≤ L := by nlinarith
  have hD : L ≤ span k L := le_mul_of_one_le_left hl.le (by linarith)
  let r := ⌈60*(k:ℝ)*k/e⌉₊
  have hr : 60*(k:ℝ)*k ≤ e*r := by
    rw [mul_comm e]; exact (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hr' : (r:ℝ) ≤ L := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 60*(k:ℝ)*k/e by positivity)).le.trans
    rw [← le_sub_iff_add_le,div_le_iff₀ he]
    linarith
  have htiny := exponential_margin he hl hx
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at htiny
  have hhigh : 8*(r:ℝ) ≤ e*exp (e*L) := by
    apply le_trans (by linarith : 8*(r:ℝ) ≤ 100*L)
    apply htiny.trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by nlinarith) hl.le)) he.le
  refine ⟨r,⟨⟨he,he',?_,rfl,?_,prev_large he he' hc ht hl hx hl'⟩,hm,hs,h1,hx,hr,hhigh⟩,h2⟩
  · exact h1.trans (mul_le_mul_of_nonneg_left hD he.le)
  · exact exponential_margin he (hl.trans_le hD)
      (hx.trans (mul_le_mul_of_nonneg_left hD (by positivity)))

end Discard.Factor
