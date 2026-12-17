module

public import Discard.Pages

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

open Law
variable {q t B Z e : ℝ} {r : ℕ}

lemma move_book (G : SimpleGraph V) (s w : Finset V) (r : ℕ) (h : V → ℝ)
    (hp : ∀ i, 0 ≤ h i) :
    let m := N (w ∩ s)
    let D := (∑ i ∈ s, deg G (w ∩ s) i) + ∑ i ∈ w ∩ s, h i
    r*m^r*m*D ≤ m^2*Move G s h (book w r) +
      (r:ℝ)^2*m^r*((∑ i ∈ s, deg G (w ∩ s) i ^ 2) + ∑ i ∈ w ∩ s, h i) := by
  intro m D
  have eq : ∑ i ∈ w ∩ s, h i = ∑ i ∈ s, if i ∈ w then h i else 0 := by
    rw [← sum_filter,show s.filter (· ∈ w) = w ∩ s by ext; simp [and_comm]]
  simp only [D, eq, Move, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hd := power_est (by unfold N; positivity) (dp _) (drop_est (w:=w) (s:=s) (G:=G) i) r
  have he := power_est (by unfold N; positivity) (by split <;> norm_num)
    (del_est (w:=w) hi) r
  have hh := mul_le_mul_of_nonneg_left he (hp i)
  unfold book m
  by_cases hw : i ∈ w <;> simp only [hw,ite_true,ite_false] at hh ⊢ <;> linarith only [hd,hh]

lemma drift_math {m D R z : ℝ} (hm : 0 < m) (ht : 1 ≤ t) (he : 0 < e) (he' : e ≤ 1)
    (hq : 0 < q) (hd : m*q ≤ D)
    (ha : 8*r*t ≤ e*m) (hb : 8*r*t*Z*B ≤ e*m*q)
    (hz : (r:ℝ)*m^r*m*D ≤ m^2*z+(r:ℝ)^2*m^r*R)
    (hr : R ≤ 4*t*(D+B*(m*Z))) :
    ((1-e)*r*q)*m^r ≤ z := by
  have dp : 0 ≤ D := (by positivity : 0 ≤ m*q).trans hd
  have tp : 0 < t := by linarith
  have h1 : (r:ℝ)*R ≤ e*m*D := by
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_right ha dp,mul_le_mul_of_nonneg_right hb hm.le,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ e*m by positivity)]
  have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (r:ℝ)*m^r by positivity)
  have hh' := mul_le_mul_of_nonneg_left hd (show 0 ≤ (1-e)*(r:ℝ)*m^r*m by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
  linarith only [hz,hh,hh']

/-- The rth power decreases at rate at least (1-e) r q above the threshold. -/
lemma drift (ht : 1 ≤ t) (ha : α G s ≤ t)
    (hc : Cap G s B) (bp : 0 ≤ B) (hd : M G (w ∩ s) ≤ N (w ∩ s) * Z)
    (hq : 0 < q) (he : 0 < e) (he' : e ≤ 1)
    (hm : 0 < N (w ∩ s)) (h1 : 8*r*t ≤ e*N (w ∩ s))
    (h2 : 8*r*t*Z*B ≤ e*N (w ∩ s)*q) :
    ((1-e)*r*q)*book w r s ≤ loss G 0 q (book w r) s := by
  let h := rate G s 0 q
  have hp : ∀ i, 0 ≤ h i := rate_pos s hq le_rfl
  have hh : 0 ≤ ∑ i ∈ w ∩ s, h i := sum_nonneg fun i _ => hp i
  have hl : N (w ∩ s)*q ≤ (∑ i ∈ s, deg G (w ∩ s) i) + ∑ i ∈ w ∩ s, h i := by
    rw [load_sum,← sum_add_distrib]
    have hu (i : V) : q ≤ deg G s i + h i := by
      simp only [h,rate,zero_div,zero_mul,add_zero]
      linarith [le_max_left (q-deg G s i) 0]
    simpa [N] using sum_le_sum (s:=w ∩ s) (fun i _ => hu i)
  have H := pairs (by linarith : 0 < t) ha (show w ∩ s ⊆ s from inter_subset_right) bp hc hd
  apply drift_math hm ht he he' hq hl h1 h2 (move_book G s w r h hp)
  linarith only [H,hh,mul_le_mul_of_nonneg_right ht hh]

end Discard.Five
