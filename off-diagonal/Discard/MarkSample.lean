module

public import Discard.HeavyCenters

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

namespace Sample

variable {E : Type} [Fintype E] {p g : E → ℝ} {k : ℕ}

abbrev Seq (E : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => E × Seq E n

instance fin (E : Type) [Fintype E] (n : ℕ) : Fintype (Seq E n) := by
  induction n with
  | zero => rw [Seq]; infer_instance
  | succ n ih => rw [Seq]; infer_instance

def prob (p : E → ℝ) : (n : ℕ) → Seq E n → ℝ
  | 0, _ => 1
  | n+1, t => p t.1 * prob p n t.2

def total (g : E → ℝ) : (n : ℕ) → Seq E n → ℝ
  | 0, _ => 0
  | n+1, t => g t.1 + total g n t.2

lemma expand (k : ℕ) (f : Seq E (k+1) → ℝ) :
    ∑ t, f t = ∑ e : E, ∑ t : Seq E k, f (e,t) := by
  exact Fintype.sum_prod_type f

omit [Fintype E] in
lemma nn (h : ∀ e, 0 ≤ p e) (k : ℕ) (t : Seq E k) : 0 ≤ prob p k t := by
  induction k with
  | zero => simp [prob]
  | succ k ih => rw [prob]; exact mul_nonneg (h _) (ih _)

lemma power (p : E → ℝ) (k : ℕ) : ∑ t, prob p k t = (∑ e, p e)^k := by
  induction k with
  | zero => simp [prob,Seq]
  | succ k ih =>
    erw [expand (E:=E) k,pow_succ']
    simp only [prob,← mul_sum,ih,sum_mul]

lemma norm (hp : ∑ e, p e = 1) (k : ℕ) : ∑ t, prob p k t = 1 := by
  rw [power,hp,one_pow]

omit [Fintype E] in
lemma dominated {p' : E → ℝ} {a : ℝ} (h : ∀ e, 0 ≤ p e)
    (le : ∀ e, p e ≤ a*p' e) (k : ℕ) (t : Seq E k) :
    prob p k t ≤ a^k*prob p' k t := by
  induction k with
  | zero => simp [prob]
  | succ k ih =>
    rw [prob,prob,pow_succ',mul_mul_mul_comm a]
    exact mul_le_mul (le _) (ih _) (nn h _ _) ((h _).trans (le _))

lemma mean (hp : ∑ e, p e = 1) (g : E → ℝ) (k : ℕ) :
    ∑ t, prob p k t * total g k t = k * ∑ e, p e * g e := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    erw [expand (E:=E) k]
    simp only [prob,total,mul_add,mul_assoc,← mul_sum,sum_add_distrib,ih]
    have eq (e : E) : ∑ t, prob p k t * g e = g e := by rw [← sum_mul,norm hp,one_mul]
    simp only [eq,← sum_mul,hp]
    push_cast; ring

lemma centered (hp : ∑ e, p e = 1) (hg : ∑ e, p e * g e = 0) (k : ℕ) :
    ∑ t, prob p k t * (total g k t)^2 = k * ∑ e, p e * (g e)^2 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    erw [expand (E:=E) k]
    have eq (e : E) (t : Seq E k) :
        prob p (k+1) (e,t) * total g (k+1) (e,t)^2 =
          p e * g e^2 * prob p k t + 2*p e*g e*(prob p k t*total g k t) +
          p e*(prob p k t*total g k t^2) := by rw [prob,total]; ring
    simp only [eq,sum_add_distrib,← mul_sum,norm hp,mean hp,hg,ih,mul_zero,add_zero,mul_one]
    rw [← sum_mul,hp]
    push_cast; ring

def avg (g : E → ℝ) (k : ℕ) (t : Seq E k) := total g k t / k

lemma variance (hp : ∑ e, p e = 1) (hk : 0 < k) (g : E → ℝ) :
    ∑ t, prob p k t * (avg g k t - ∑ e, p e*g e)^2 ≤ (∑ e, p e * (g e)^2)/k := by
  let m := ∑ e, p e*g e
  let f := fun e => g e - m
  have zero : ∑ e, p e*f e = 0 := by simp [f,mul_sub,sum_sub_distrib,← sum_mul,hp,m]
  have eq (n : ℕ) (t : Seq E n) : total f n t = total g n t - n*m := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total,total,ih]; unfold f; push_cast; ring
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have v : ∑ e, p e*f e^2 ≤ ∑ e, p e*g e^2 := by
    have t := sum_congr (s₁:=univ) (s₂:=univ) (f:=fun e => p e*f e^2)
      (g:=fun e => p e*g e^2-2*m*(p e*g e)+p e*m^2) rfl (fun e _ => by unfold f; ring)
    rw [t,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hp]
    change (∑ e, p e*g e^2)-2*m*m+1*m^2 ≤ _
    nlinarith
  have e (t : Seq E k) : prob p k t * (avg g k t - m)^2 =
      prob p k t * total f k t ^2 * ((k:ℝ)^2)⁻¹ := by
    rw [eq,avg]; field_simp
  change (∑ t, prob p k t * (avg g k t - m)^2) ≤ _
  simp only [e,← sum_mul,centered hp zero]
  field_simp
  exact v


omit [Fintype E] in
lemma avg_le (g : E → ℝ) (hg : ∀ e, g e ≤ 1) (hk : 0 < k) (t : Seq E k) :
    avg g k t ≤ 1 := by
  have u (n : ℕ) (x : Seq E n) : total g n x ≤ n := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total]; push_cast; linarith [hg x.1,ih x.2]
  rw [avg,div_le_iff₀ (by positivity),one_mul]
  exact u k t

def gain (g : E → ℝ) (k : ℕ) (t : Seq E k) := max (avg g k t) 0

lemma jensen (h : ∀ e, 0 ≤ p e) (hp : ∑ e, p e = 1) (hk : 0 < k) (g : E → ℝ) :
    max (∑ e, p e*g e) 0 ≤ ∑ t, prob p k t * gain g k t := by
  apply max_le
  · have a : (∑ t, prob p k t * avg g k t) = (∑ e, p e * g e) := by
      simp only [avg,div_eq_mul_inv,← mul_assoc,← sum_mul,mean hp]
      have h : 0 < (k:ℝ) := by exact_mod_cast hk
      field_simp
    conv_lhs => rw [← a]
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (nn h _ t)
  · exact sum_nonneg fun t _ => mul_nonneg (nn h _ t) (le_max_right _ _)

/-- Pointwise cost of a clipped average on a tuple with hit fraction F.
The term z needs only a first moment. -/
lemma split {F u y z x m b d : ℝ}
    (fp : 0 ≤ F) (fu : F ≤ u) (zp : 0 ≤ z) (mu : m ≤ y+z)
    (bp : 0 < b) (dp : 0 < d) :
    F * max x 0 ≤ (u/b+u/d)*F + b*y^2 + u*z + d*(x-m)^2 := by
  have up := fp.trans fu
  have quad (a s : ℝ) (ap : 0 < a) :
      F*s ≤ u/a*F + a*s^2 := by
    rw [div_mul_eq_mul_div,div_add' _ _ _ ap.ne',le_div_iff₀ ap]
    nlinarith only [mul_le_mul_of_nonneg_left fu fp,sq_nonneg (F-a*s),sq_nonneg (a*s)]
  rw [mul_max_of_nonneg _ _ fp,mul_zero]
  apply max_le _ (by positivity)
  linarith only [quad b y bp,quad d (x-m) dp,mul_le_mul_of_nonneg_left mu fp,
    mul_le_mul_of_nonneg_right fu zp]

variable {w h y z : V → ℝ} {P : V → E → ℝ} {u b d : ℝ}

/-- Fix a move. Given any weights on the pages and any law of marks
through each page, transfer the clipped score to the conditional hit
fraction. The last sum is supported on the exceptional tuples. -/
def mass (s : Finset V) (w : V → ℝ) (P : V → E → ℝ) (k : ℕ) (t : Seq E k) :=
  ∑ v ∈ s, w v * prob (P v) k t

def load (s : Finset V) (w : V → ℝ) (P : V → E → ℝ) (k : ℕ) (h : V → ℝ) (t : Seq E k) :=
  ∑ v ∈ s, w v * prob (P v) k t * h v

def rare (s : Finset V) (w : V → ℝ) (P : V → E → ℝ) (k : ℕ) (h : V → ℝ) (u : ℝ) :=
  ∑ t, if u * mass s w P k t < load s w P k h t then load s w P k h t else 0

lemma transfer (hw : ∀ v ∈ s, 0 ≤ w v) (hp : ∀ v ∈ s, ∀ e, 0 ≤ P v e)
    (pn : ∀ v ∈ s, ∑ e, P v e = 1) (hh : ∀ v ∈ s, 0 ≤ h v)
    (gz : ∀ v ∈ s, 0 ≤ z v)
    (hg : ∀ e, g e ≤ 1) (hb : 0 < b) (hd : 0 < d) (hu : 0 ≤ u)
    (hk : 0 < k) (gm : ∀ v ∈ s, ∑ e, P v e*g e ≤ y v+z v) :
    (∑ v ∈ s, w v * h v * max (∑ e, P v e*g e) 0) ≤
    (∑ v ∈ s, w v * ((u/b+u/d)*h v + b*y v^2 + u*z v +
       d*((∑ e, P v e * (g e)^2)/k))) + rare s w P k h u := by
  let cost := fun v (t : Seq E k) => b*y v^2 + u*z v +
    d*(avg g k t - ∑ e, P v e*g e)^2
  let R := u/b+u/d
  have rp : 0 ≤ R := by unfold R; positivity
  have pos (v) (hv : v ∈ s) (t : Seq E k) := mul_nonneg (hw v hv) (nn (hp v hv) k t)
  have step (t : Seq E k) :
      (∑ v ∈ s, w v * h v * (prob (P v) k t * gain g k t)) ≤
      (∑ v ∈ s, w v * prob (P v) k t * (R*h v + cost v t)) +
      (if u * mass s w P k t < load s w P k h t then load s w P k h t else 0) := by
    let a := mass s w P k t
    let l := load s w P k h t
    have a0 : 0 ≤ a := sum_nonneg (fun v hv => pos v hv t)
    have l0 : 0 ≤ l := sum_nonneg (fun v hv => mul_nonneg (pos v hv t) (hh v hv))
    have c0 (v) (hv : v ∈ s) : 0 ≤ cost v t := by
      have := gz v hv
      unfold cost; positivity
    have e : (∑ v ∈ s, w v * h v * (prob (P v) k t * gain g k t)) = l * gain g k t := by
      unfold l load; rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    rw [e]
    split
    · apply le_add_of_nonneg_of_le (sum_nonneg fun v hv =>
        mul_nonneg (pos v hv t) (add_nonneg (mul_nonneg rp (hh v hv)) (c0 v hv)))
      exact mul_le_of_le_one_right l0 (max_le (avg_le g hg hk t) zero_le_one)
    next hle =>
      rw [add_zero]
      have le : l ≤ u*a := le_of_not_gt hle
      rcases a0.eq_or_lt with e|ap
      · have lz : l = 0 := by rw [← e,mul_zero] at le; linarith
        rw [lz,zero_mul]
        exact sum_nonneg fun v hv =>
          mul_nonneg (pos v hv t) (add_nonneg (mul_nonneg rp (hh v hv)) (c0 v hv))
      let F := l/a
      have fp : 0 ≤ F := div_nonneg l0 ap.le
      have fu : F ≤ u := (div_le_iff₀ ap).mpr le
      have m := sum_le_sum (s:=s) fun v hv => mul_le_mul_of_nonneg_left
        (show F*gain g k t ≤ R*F+cost v t by
          unfold cost R gain
          linarith only [split (x:=avg g k t) fp fu (gz v hv) (gm v hv) hb hd])
        (pos v hv t)
      simp only [mul_add,sum_add_distrib,← sum_mul] at m ⊢
      have eq : a*F=l := mul_div_cancel₀ l ap.ne'
      change a*(F*gain g k t) ≤ a*(R*F)+_ at m
      rw [← mul_assoc,eq,mul_left_comm a R,eq] at m
      rw [show (∑ v ∈ s, w v * prob (P v) k t * (R*h v)) = R*l by
        unfold l load; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
      exact m
  apply le_trans (sum_le_sum (s:=s) fun v hv => mul_le_mul_of_nonneg_left
    (jensen (hp v hv) (pn v hv) hk g) (mul_nonneg (hw v hv) (hh v hv)))
  simp only [mul_sum]
  rw [sum_comm (s:=s)]
  apply le_trans (sum_le_sum fun t _ => step t)
  rw [sum_add_distrib,sum_comm]
  apply add_le_add _ le_rfl
  refine sum_le_sum fun v hv => ?_
  have a := mul_le_mul_of_nonneg_left (variance (pn v hv) hk g) hd.le
  simp only [cost,mul_assoc,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw v hv)
  simp only [mul_add,sum_add_distrib,← sum_mul,norm (pn v hv),one_mul]
  simp_rw [mul_left_comm (prob (P v) k _) d,← mul_sum]
  unfold R
  linarith only [a]

end Sample
end Discard.Hit
