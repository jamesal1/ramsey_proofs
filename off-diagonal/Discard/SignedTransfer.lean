module

public import Discard.CenteredHits
public import Discard.CrossAverage

/-! Signed transfer through a sampled tuple of marks. Keep the term
linear in the hit, even when its coefficient is negative. -/
@[expose] public section
noncomputable section
open Finset Real Discard.Hit Discard.Hit.Sample
open scoped Classical

namespace Discard.CenteredHits
set_option maxHeartbeats 1800000
variable {V E : Type} [Fintype E] {s : Finset V} {k : ℕ}
variable {q u b D : ℝ} {w h y z : V → ℝ} {P : V → E → ℝ} {g : E → ℝ}

def fee (q u b D f : ℝ) :=
  u*f + u^2/(4*b) + ((u-2*q)*f+q^2)/(4*D)

lemma fee_mean (q u b D : ℝ) : fee q u b D q =
    u*q + u^2/(4*b) + q*(u-q)/(4*D) := by unfold fee; ring

lemma scalar {F x m f y z : ℝ}
    (hn : 0 ≤ F) (fx : x ≤ 1) (mn : |m| ≤ 1) (mz : |m| ≤ y+z)
    (zn : 0 ≤ z) (fn : 0 ≤ f) (fu : f ≤ 1)
    (qn : 0 ≤ q) (qu : q ≤ u) (bp : 0 < b) (dp : 0 < D) (qd : q ≤ D) :
    (F-q)*x ≤ u*f + u^2/(4*b) + (1-f)*(b*y^2) + u*z + D*(x-m)^2 +
      ((u-2*q)*F+q^2)/(4*D) + (if u < F then 2*F else 0) := by
  have un := qn.trans qu
  have h := sub_nonneg.mpr fu
  split
  next hi =>
    have e : -F ≤ ((u-2*q)*F+q^2)/(4*D) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hn un,mul_nonneg hn (sub_nonneg.mpr qd)]
    have l := mul_le_of_le_one_right (sub_nonneg.mpr (qu.trans hi.le)) fx
    linarith only [e,l,qn,show 0 ≤ u*f + u^2/(4*b) + (1-f)*(b*y^2) +
      u*z + D*(x-m)^2 by positivity]
  next hi =>
    have le := le_of_not_gt hi
    have p := page (c:=F-q) (y:=y) (δ:=b)
      (abs_le.mpr ⟨by linarith,by linarith⟩ : |F-q| ≤ u) mn mz zn fn fu bp
    have e : (F-q)*(x-m) - D*(x-m)^2 ≤ ((u-2*q)*F+q^2)/(4*D) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (2*D*(x-m)-(F-q)),mul_nonneg hn (sub_nonneg.mpr le)]
    linarith only [p,e,mul_nonneg fn (show 0 ≤ u^2/(4*b) by positivity)]

lemma avg_eq (pn : ∑ e, g e = 1) (f : E → ℝ) (hk : 0 < k) :
    ∑ t, prob g k t * avg f k t = ∑ e, g e * f e := by
  simp only [avg,div_eq_mul_inv,← mul_assoc,← sum_mul,mean pn]
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  field_simp

/-- A tuple contributes according to its conditional mean hit. The
bad-tuple term is a load, which is the quantity controlled by exceptional. -/
lemma per_tuple (hw : ∀ v ∈ s, 0 ≤ w v) (hp : ∀ v ∈ s, ∀ e, 0 ≤ P v e)
    (hn : ∀ v ∈ s, 0 ≤ h v) (hu : ∀ v ∈ s, h v ≤ 1)
    (zn : ∀ v ∈ s, 0 ≤ z v) (gx : ∀ e, g e ≤ 1)
    (qn : 0 ≤ q) (qu : q ≤ u) (bp : 0 < b) (dp : 0 < D) (qd : q ≤ D)
    (hk : 0 < k)
    (gm : ∀ v ∈ s, |∑ e, P v e*g e| ≤ 1)
    (gz : ∀ v ∈ s, |∑ e, P v e*g e| ≤ y v+z v) (t : Seq E k) :
    (∑ v ∈ s, w v*(h v-q)*(prob (P v) k t * avg g k t)) ≤
      (∑ v ∈ s, w v*prob (P v) k t *
        (fee q u b D (h v) + (1-h v)*(b*y v^2) + u*z v +
          D*(avg g k t - ∑ e, P v e*g e)^2)) +
      2*(if u*mass s w P k t < load s w P k h t then load s w P k h t else 0) := by
  let a := mass s w P k t
  let l := load s w P k h t
  have pos (v : V) (hv : v ∈ s) := mul_nonneg (hw v hv) (nn (hp v hv) k t)
  have ap : 0 ≤ a := sum_nonneg pos
  have lp : 0 ≤ l := sum_nonneg fun v hv => mul_nonneg (pos v hv) (hn v hv)
  have lu : l ≤ a := sum_le_sum fun v hv => mul_le_of_le_one_right (pos v hv) (hu v hv)
  let F := l/a
  have af : a*F=l := by
    rcases ap.eq_or_lt with e|p
    · rw [← e,zero_mul]; linarith
    exact mul_div_cancel₀ _ p.ne'
  have eq (c : ℝ) :
      (∑ v ∈ s, w v*prob (P v) k t * ((F-h v)*c)) = 0 := by
    simp only [← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib]
    change (a*F-l)*c=0
    rw [af,sub_self,zero_mul]
  have ex : a*(if u < F then 2*F else 0) =
      2*(if u*a < l then l else 0) := by
    rw [← af]
    rcases ap.eq_or_lt with e|p
    · simp [← e]
    simp only [mul_comm u a, mul_lt_mul_iff_right₀ p]
    split <;> ring
  let c := avg g k t - (u-2*q)/(4*D)
  have row (v : V) (hv : v ∈ s) :
      w v*(h v-q)*(prob (P v) k t * avg g k t) +
        w v*prob (P v) k t * ((F-h v)*c) ≤
      w v*prob (P v) k t *
        (fee q u b D (h v) + (1-h v)*(b*y v^2) + u*z v +
          D*(avg g k t - ∑ e, P v e*g e)^2) +
        w v*prob (P v) k t * (if u < F then 2*F else 0) := by
    have r := scalar (div_nonneg lp ap) (avg_le g gx hk t) (gm v hv)
      (gz v hv) (zn v hv) (hn v hv) (hu v hv) qn qu bp dp qd
    unfold fee c F
    simp only [div_eq_mul_inv] at r ⊢
    linarith only [mul_le_mul_of_nonneg_left r (pos v hv)]
  have r := sum_le_sum row
  rw [sum_add_distrib,eq,add_zero,sum_add_distrib,← sum_mul] at r
  rw [← ex]
  exact r

theorem signed_transfer (hw : ∀ v ∈ s, 0 ≤ w v) (hp : ∀ v ∈ s, ∀ e, 0 ≤ P v e)
    (pn : ∀ v ∈ s, ∑ e, P v e = 1) (hn : ∀ v ∈ s, 0 ≤ h v)
    (hu : ∀ v ∈ s, h v ≤ 1) (zn : ∀ v ∈ s, 0 ≤ z v) (gx : ∀ e, g e ≤ 1)
    (qn : 0 ≤ q) (qu : q ≤ u) (bp : 0 < b) (dp : 0 < D) (qd : q ≤ D)
    (hk : 0 < k)
    (gm : ∀ v ∈ s, |∑ e, P v e*g e| ≤ 1)
    (gz : ∀ v ∈ s, |∑ e, P v e*g e| ≤ y v+z v) :
    (∑ v ∈ s, w v*(h v-q)*(∑ e, P v e*g e)) ≤
    (∑ v ∈ s, w v*(fee q u b D (h v) + (1-h v)*(b*y v^2) + u*z v +
      D*((∑ e, P v e*g e^2)/k))) + 2*rare s w P k h u := by
  have r := sum_le_sum (s:=univ) fun t _ =>
    per_tuple hw hp hn hu zn gx qn qu bp dp qd hk gm gz t
  rw [sum_add_distrib,← mul_sum] at r
  conv at r => lhs; rw [sum_comm]
  conv at r => rhs; lhs; rw [sum_comm]
  refine le_trans (le_of_eq (sum_congr rfl fun v hv => ?_)) (le_trans r (add_le_add ?_ le_rfl))
  · rw [← mul_sum,avg_eq (pn v hv) g hk]
  refine sum_le_sum fun v hv => ?_
  have a := mul_le_mul_of_nonneg_left (Sample.variance (pn v hv) hk g) dp.le
  simp only [mul_assoc,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw v hv)
  simp only [mul_add,sum_add_distrib,← sum_mul,norm (pn v hv),one_mul]
  simp_rw [mul_left_comm (prob (P v) k _) D,← mul_sum]
  linarith only [a]

end Discard.CenteredHits
