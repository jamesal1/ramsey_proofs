module

public import Discard.FiveLinks

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

/-- The set hit by both open-neighborhood deletions. -/
def both (G : SimpleGraph V) (w : Finset V) (i j : V) :=
  link G (link G w i) j

lemma both_sum (i j : V) : N (both G w i j) =
    ∑ v ∈ w, a G i v * a G j v := by
  rw [both, ← dlink, ← clink]
  rfl

lemma both_edges (i j : V) : M G (both G w i j) =
    ∑ v ∈ w, ∑ u ∈ w, a G v u * (a G i v * a G i u) * (a G j v * a G j u) := by
  have b : both G w i j = w.filter (fun v => G.Adj i v ∧ G.Adj j v) := by
    ext; simp [both,link,and_assoc]
  rw [b,M,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [deg,sum_filter]
  by_cases h : G.Adj i v ∧ G.Adj j v
  · rw [ite_eq_left h]
    refine sum_congr rfl fun u _ => ?_
    by_cases p : G.Adj i u <;> by_cases q : G.Adj j u <;> simp [a,h.1,h.2,p,q]
  · rcases not_and_or.mp h with k|k <;> simp [h,a,k]

/-- Two independent draws, with weights p, expand to a sum of squares. -/
lemma squares {ι : Type} (W : Finset ι) (p : V → ℝ) (f : ι → V → ℝ) (c : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * ∑ v ∈ W, c v * f v i * f v j) =
    ∑ v ∈ W, c v * (∑ i ∈ s, p i * f v i)^2 := by
  simp only [sq, mul_sum, sum_mul]
  conv_lhs =>
    arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  -- The two factors use the same index set.
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma order_lower (G : SimpleGraph V) (s w : Finset V) (p : V → ℝ) (z : ℝ) :
    2*z*(∑ i ∈ s, p i * deg G w i) - N w*z^2 ≤
    ∑ i ∈ s, ∑ j ∈ s, p i*p j*N (both G w i j) := by
  have E := squares (s:=s) w p (fun v i => a G i v) (fun _ => 1)
  simp only [one_mul] at E
  simp only [both_sum,E]
  have F : ∑ i ∈ s, p i * deg G w i = ∑ v ∈ w, ∑ i ∈ s, p i*a G i v := by
    simp only [deg,mul_sum]; exact sum_comm
  rw [F,mul_sum,show N w*z^2 = ∑ _ ∈ w, z^2 by simp [N], ← sum_sub_distrib]
  exact sum_le_sum fun v _ => by nlinarith only [sq_nonneg ((∑ i ∈ s, p i*a G i v)-z)]

lemma edge_upper {B : ℝ} (hp : 0 ≤ B) (hc : Cap G s B) (hw : w ⊆ s) :
    let p := deg G w
    (∑ i ∈ s, ∑ j ∈ s, p i*p j*M G (both G w i j)) ≤ N w ^ 2 * (N w*B)^2 := by
  intro p
  let f := fun v : V × V => fun i => a G i v.1*a G i v.2
  have E := squares (s:=s) (w ×ˢ w) p f (fun v => a G v.1 v.2)
  simp only [sum_product,f] at E
  simp only [both_edges,E]
  have hn : 0 ≤ N w := by unfold N; positivity
  have point (v) (hv : v ∈ w) (u) (hu : u ∈ w) :
      a G v u * (∑ i ∈ s, p i*(a G i v*a G i u))^2 ≤ (N w*B)^2 := by
    by_cases he : G.Adj v u
    · rw [show a G v u = 1 by simp [a,he],one_mul]
      apply pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (dp _) (mul_nonneg (ap _ _) (ap _ _)))
      apply le_trans _ (mul_le_mul_of_nonneg_left (hc v (hw hv) u (hw hu) he) hn)
      rw [co,mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [asymm i v,asymm i u]
      exact mul_le_mul_of_nonneg_right (d_le i) (mul_nonneg (ap _ _) (ap _ _))
    · simp [a,he,sq_nonneg]
  have H := sum_le_sum fun v hv => sum_le_sum fun u hu => point v hv u hu
  simpa [N,sq,mul_assoc] using H

variable {t B q b D : ℝ}

lemma second_moment (ht : 0 < t) (ha : α G s ≤ t) (hp : 0 ≤ B)
    (hc : Cap G s B) (hw : w ⊆ s) (hq : 0 < q) (hb : 0 < b)
    (hd : N w*q ≤ D) (hh : (∑ i ∈ s, deg G w i) ≤ D)
    (h1 : 4*t ≤ b^2*N w) (h2 : 16*t*B^2 ≤ b^4*q^2) :
    ∑ i ∈ s, deg G w i ^ 2 ≤ b * N w * D := by
  let m := N w
  let p := deg G w
  have hm : 0 < m := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h1) (sq_nonneg b)
  have hd' : 0 < D := lt_of_lt_of_le (mul_pos hm hq) hd
  let c := b^2*m/(4*t)
  have cp : 0 < c := by unfold c; positivity
  have hsum : (∑ i ∈ s, ∑ j ∈ s, p i*p j*N (both G w i j)) ≤
      (1+c)*t * (∑ i ∈ s, p i)^2 + (1/c)*(∑ i ∈ s, ∑ j ∈ s, p i*p j*M G (both G w i j)) := by
    rw [sq]
    simp only [sum_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have sub : both G w i j ⊆ s := (filter_subset _ _).trans ((filter_subset _ _).trans hw)
    have g := (greedy G _ cp).trans (add_le_add (mul_le_mul_of_nonneg_left
      ((monoA sub).trans ha) (by positivity)) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ p i*p j from mul_nonneg (dp _) (dp _))]
  have L := (order_lower G s w p (b*D)).trans (hsum.trans
    (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ ∑ i ∈ s, p i from sum_nonneg fun _ _ => dp _) hh 2) (by positivity))
      (mul_le_mul_of_nonneg_left (edge_upper hp hc hw) (by positivity))))
  have h3 : (1+c)*t ≤ b^2*m/2 := by
    unfold c; field_simp; nlinarith only [show 4*t ≤ b^2*m from h1]
  have h4 : (1/c)*(m^2*(m*B)^2) ≤ b^2*m*D^2/4 := by
    have hh' := pow_le_pow_left₀ (mul_pos hm hq).le hd 2
    unfold c; field_simp
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg m),
      mul_le_mul_of_nonneg_left hh' (show 0 ≤ b^4 by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(b*D) by positivity)
  simp only [p,← sq] at L
  unfold m at h3 h4
  linarith only [L,h4,mul_le_mul_of_nonneg_right h3 (sq_nonneg D),
    show 0 ≤ b^2*N w*D^2 by unfold N; positivity]

end Discard.Hit
