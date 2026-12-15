module

public import Discard.ManyHit

/-! Count all ordered pairs of pages over tuples of centers. A degree
sublevel argument keeps the cost linear in the edge codegree cap. -/

@[expose] public section
open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law
set_option maxHeartbeats 2000000

variable {V : Type} {G : SimpleGraph V} {s w : Finset V} {t B b q D : ℝ}

/-- Lift a hereditary sum inequality to the minimum of two weights. -/
lemma layers (X : V → V → ℝ) (Y : V → ℝ) (f : V → ℝ)
    (hp : ∀ i ∈ w, 0 ≤ f i)
    (h : ∀ u ⊆ w, (∑ i ∈ u, ∑ k ∈ u, X i k) ≤ ∑ i ∈ u, Y i) :
    (∑ i ∈ w, ∑ k ∈ w, min (f i) (f k)*X i k) ≤ ∑ i ∈ w, f i * Y i := by
  induction w using Finset.strongInductionOn generalizing f with
  | _ w ih =>
    rcases w.eq_empty_or_nonempty with rfl | hw
    · simp
    obtain ⟨v,hv,lo⟩ := exists_min_image w f hw
    let g := fun i => f i - f v
    have step := ih _ (erase_ssubset hv) g
      (fun i hi => sub_nonneg.mpr (lo i (mem_erase.mp hi).2))
      (fun u hu => h u (hu.trans (erase_subset v w)))
    have eq (i : V) (hi : i ∈ w) :
        (∑ k ∈ w, min (g i) (g k)*X i k) =
          ∑ k ∈ w.erase v, min (g i) (g k)*X i k := by
      rw [← add_sum_erase w _ hv,show g v = 0 by simp [g],
        min_eq_right (sub_nonneg.mpr (lo i hi)),zero_mul,zero_add]
    have step' : (∑ i ∈ w, ∑ k ∈ w, min (g i) (g k)*X i k) ≤ ∑ i ∈ w, g i * Y i := by
      rw [sum_congr rfl eq,← add_sum_erase _ _ hv,← add_sum_erase w (fun i => g i * Y i) hv]
      rw [show g v = 0 by simp [g],zero_mul,zero_add]
      have zero : (∑ k ∈ w.erase v, min 0 (g k)*X v k) = 0 :=
        sum_eq_zero fun k hk => by
          rw [min_eq_left (sub_nonneg.mpr (lo k (mem_erase.mp hk).2)),zero_mul]
      rw [zero,zero_add]
      exact step
    have id (i k : V) : min (g i) (g k) = min (f i) (f k)-f v := by
      unfold g; rcases le_total (f i) (f k) with a|a
      · rw [min_eq_left (by linarith : f i-f v ≤ f k-f v),min_eq_left a]
      · rw [min_eq_right (by linarith : f k-f v ≤ f i-f v),min_eq_right a]
    simp only [id,g,sub_mul,sum_sub_distrib,← mul_sum] at step'
    linarith only [step',mul_le_mul_of_nonneg_left (h w (Subset.refl _)) (hp v hv)]

/-- The random-order inequality summed over ordered tuples, with repeats. -/
lemma pair_powers (ha : α G s ≤ t) (ht : 0 < t) (hw : w ⊆ s) (j : ℕ) :
    (∑ v ∈ w, ∑ u ∈ w, (1-t*a G v u)*co G s v u ^ j) ≤
      ∑ v ∈ w, t * deg G s v ^ j := by
  induction j generalizing w with
  | zero =>
    have h := (order_tangent G w (N w/t)).trans
      (add_le_add (mul_le_mul_of_nonneg_left ((monoA hw).trans ha) (sq_nonneg _)) le_rfl)
    have z : N w ^ 2 ≤ t*(N w + M G w) := by field_simp at h; linarith
    simp only [pow_zero,mul_one,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    unfold M deg N at z
    linarith
  | succ j ih =>
    have h := sum_le_sum (s:=s) (fun i _ => ih ((filter_subset (G.Adj i) w).trans hw))
    simp only [sum_filter,ite_sum_zero] at h
    rw [sum_comm,sum_comm (s:=s)] at h
    conv_lhs at h => arg 2; ext v; rw [sum_comm]
    apply le_trans _ (h.trans _)
    · refine le_of_eq (sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_)
      rw [pow_succ,co,← mul_assoc,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [asymm v i,asymm u i]
      by_cases a1 : G.Adj i v <;> by_cases a2 : G.Adj i u <;> simp [a,a1,a2]
    · refine le_of_eq (sum_congr rfl fun v _ => ?_)
      rw [pow_succ,deg,← mul_assoc,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [asymm v i]
      by_cases a1 : G.Adj i v <;> simp [a,a1]

lemma pair_cut {x y c : ℝ} {k : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hq : 0 < q) (hb : 0 < b) :
    b^k*c ≤ b^(k+1)*(q+x+y) +
      min ((1/max q x)^k) ((1/max q y)^k) * c^(k+1) := by
  have xp : 0 < max q x := lt_of_lt_of_le hq (le_max_left _ _)
  have yp : 0 < max q y := lt_of_lt_of_le hq (le_max_left _ _)
  rcases le_total c (b*(q+x+y)) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [pow_succ c,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hc
  rw [min_mul_of_nonneg _ _ (pow_nonneg hc _),← mul_pow,← mul_pow]
  apply le_min <;> apply pow_le_pow_left₀ hb.le <;>
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] <;>
    apply le_trans _ h <;> apply mul_le_mul_of_nonneg_left _ hb.le <;>
    apply max_le <;> linarith

/-- An alternative to size-biased hits. No maximum degree is assumed. -/
theorem pair_moment {j : ℕ} (hj : 0 < j)
    (ht : 0 < t) (ha : α G s ≤ t) (_hp : 0 ≤ B)
    (hc : Cap G s B) (hw : w ⊆ s) (hq : 0 < q) (hb : 0 < b)
    (hd : N w*q ≤ D) (hh : (∑ i ∈ s, deg G w i) ≤ D)
    (h1 : t ≤ (b/8)^j*N w) (h2 : t*B^j ≤ (b/8)^j*q^j) :
    ∑ i ∈ s, deg G w i ^ 2 ≤ b * N w * D := by
  obtain _ | k := j
  · omega
  let z := b/8
  have zp : 0 < z := by unfold z; positivity
  let f := fun v => (1/max q (deg G s v))^k
  have den (v : V) : 0 < max q (deg G s v) := lt_of_lt_of_le hq (le_max_left _ _)
  have fp (v : V) : 0 ≤ f v := by unfold f; positivity
  have fl (v : V) : f v * deg G s v ^ (k+1) ≤ deg G s v := by
    have h := dp (G:=G) (s:=s) v
    unfold f
    rw [pow_succ,← mul_assoc,← mul_pow,one_div,inv_mul_eq_div]
    exact mul_le_of_le_one_left h (pow_le_one₀ (by positivity)
      ((div_le_one (den v)).mpr (le_max_right _ _)))
  have h := layers (w:=w) (fun v u => (1-t*a G v u)*co G s v u ^ (k+1))
    (fun v => t * deg G s v ^ (k+1)) f (fun v _ => fp v)
    (fun _ sub => pair_powers ha ht (sub.trans hw) _)
  rw [load_sum] at hh
  have right : (∑ v ∈ w, f v * (t * deg G s v ^ (k+1))) ≤ z^(k+1)*N w*D := by
    have hD : 0 ≤ D := (sum_nonneg fun _ _ => dp _).trans hh
    apply le_trans _ (mul_le_mul_of_nonneg_right h1 hD)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh ht.le)
    rw [mul_sum]
    exact sum_le_sum fun v _ => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (fl v) ht.le
  have left (v) (hv : v ∈ w) (u) (hu : u ∈ w) :
      z^k*co G s v u ≤ z^(k+1)*(2*q+deg G s v+deg G s u) +
        min (f v) (f u)*((1-t*a G v u)*co G s v u ^ (k+1)) := by
    have e : min (f v) (f u)*(t*a G v u*co G s v u ^ (k+1)) ≤ z^(k+1)*q := by
      by_cases a1 : G.Adj v u
      · rw [show a G v u = 1 by simp [a,a1],mul_one]
        apply le_trans (mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (cp v u) (hc v (hw hv) u (hw hu) a1) _) ht.le)
          (mul_nonneg ht.le (pow_nonneg (cp _ _) _)) (fp _))
        apply le_trans (mul_le_mul_of_nonneg_left h2 (fp v))
        have fv : f v ≤ (1/q)^k :=
          pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hq (le_max_left _ _)) _
        apply le_trans (mul_le_mul_of_nonneg_right fv (by positivity))
        rw [pow_succ q,div_pow,one_pow]
        exact le_of_eq (by unfold z; field_simp)
      · simp [a,a1]; positivity
    have l := pair_cut (k:=k) (dp (G:=G) (s:=s) v) (dp (G:=G) (s:=s) u)
      (cp (G:=G) (s:=s) v u) hq zp
    unfold f at *
    linarith only [l,e]
  have all := sum_le_sum fun v hv => sum_le_sum fun u hu => left v hv u hu
  simp only [sum_add_distrib,← mul_sum] at all
  have eq : (∑ v ∈ w, ∑ u ∈ w, co G s v u) = ∑ i ∈ s, deg G w i ^ 2 := by
    simp only [co,deg,sq,sum_mul,mul_sum]
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
      rw [asymm v i,asymm u i,mul_comm]
  rw [eq] at all
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at all
  have m : 0 ≤ N w := by unfold N; positivity
  have e1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ z^(k+1)*N w by positivity)
  have e2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ z^(k+1)*N w by positivity)
  have e3 := mul_nonneg (show 0 ≤ z^(k+1)*N w by positivity)
    (show 0 ≤ D from (mul_nonneg m hq.le).trans hd)
  apply le_of_mul_le_mul_left _ (show 0 < z^k by positivity)
  rw [show b = 8*z by unfold z; ring]
  simp only [pow_succ z,N] at all right e1 e2 e3 ⊢
  linarith only [all,h,right,e1,e2,e3]

end Discard.Hit
