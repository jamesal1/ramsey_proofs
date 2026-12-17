module
public import Reports

/- Reduction to the small-order inputs and a single explicit marked
   graph inequality. No assertion of that inequality is made here. -/
@[expose] public noncomputable section
namespace Comparison.Sampling
open Box89 Forms Data89
variable {α : Type} [Fintype α] {p : α → ℝ} {W : α → α → ℝ}

theorem g_nn (w : Kernel W) (hp : Law p) (s t : α) : 0 ≤ g W p s t := by
  obtain ⟨ha,hh,hd⟩ := range w hp s t
  have e := decompose W p s t
  have h0 : 0 ≤ degree W p s := by linarith
  let u := common W p s t / degree W p s
  have hu : 0 ≤ u := div_nonneg ha h0
  have hu' : u ≤ 1 := by
    rcases h0.eq_or_lt with h|h
    · simp [u,← h]
    · exact (div_le_iff₀ h).mpr (by linarith)
  have h : degree W p s * (1-u) = mixed W p s t := by
    rcases h0.eq_or_lt with h|h
    · rw [← h,zero_mul]; linarith
    · rw [mul_sub,mul_one,show degree W p s * u = common W p s t from mul_div_cancel₀ _ h.ne']
      linarith
  have z := (continuous_bound h0 hd hu hu').1
  rw [h] at z
  exact z

theorem fee_nn (w : Kernel W) (hp : Law p) : 0 ≤ fee W p := by
  unfold fee edge
  apply Finset.sum_nonneg
  intro s _
  apply Finset.sum_nonneg
  intro t _
  apply mul_nonneg (mul_nonneg (mul_nonneg (hp.1 s) (hp.1 t)) (w.lo s t))
  have hb : ∀ i, 0 ≤ both W p s t i := pin_nn w (pin_nn w hp.1 s) t
  have hc : ∀ i, 0 ≤ cross W p s t i := pin_nn w.flip (pin_nn w hp.1 s) t
  obtain ⟨ha,hh,hd⟩ := range w hp s t
  have de := decompose W p s t
  have d0 : 0 ≤ degree W p s := by linarith
  have beta0 : 0 ≤ beta (common W p s t) := by unfold beta; linarith
  have p0 : 0 ≤ P (degree W p s) (mixed W p s t) := by unfold P; positivity
  have l0 : 0 ≤ L := by unfold L; norm_num
  apply add_nonneg
  · apply add_nonneg
    · apply mul_nonneg (by unfold κ c; norm_num)
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg ha (K_nn w hb _))
        (mul_nonneg (div_nonneg l0 d0) (K_nn w.flip hb _))) (K_nn w hc _))
        (mul_nonneg (mul_nonneg l0 (div_nonneg hh d0)) (K_nn w.flip hc _))
    · exact mul_nonneg (g_nn w hp s t) (add_nonneg (K_nn w hc _) (K_nn w.flip hc _))
  · exact add_nonneg (mul_nonneg p0 (K_nn w hb _)) (mul_nonneg beta0 (K_nn w.flip hb _))

-- This form uses unnormalized sums and the exact reciprocal. Averaging
-- the eleven-position score in PROOF.md would prove this inequality
-- after applying the reciprocal tangent and the square corrections.
def graphPay (W : α → α → ℝ) (p : α → ℝ) :=
  Tsum W p - κ * edge W p (nestedCharge W p) - c * edge W p (commonCharge W p)

def GraphBound (W : α → α → ℝ) (p : α → ℝ) : Prop :=
  margin * mono W p 7 ≤ graphPay W p + graphPay (opp W) p

theorem pay_eq (W : α → α → ℝ) (p : α → ℝ) :
    graphPay W p = Tsum W p + c*Bsum W p - c*fee W p := by
  have he : c * fee W p = κ * edge W p (nestedCharge W p) + c * Bsum W p +
      c * edge W p (commonCharge W p) := by
    simp only [fee,Bsum,edge,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    unfold charge
    have hc : c ≠ 0 := by unfold c; norm_num
    field_simp
  unfold graphPay
  rw [he]
  ring

theorem bound_at_min (w : Kernel W) (hp : Law p)
    (hm : ∀ r, Law r → mono W p 7 ≤ mono W r 7)
    (h : Inputs W) (h' : Inputs (opp W)) (graph : GraphBound W p) :
    2231/100000000000 < mono W p 7 := by
  by_contra! low
  have lo : mono W p 7 * 10^8 ≤ c := by unfold c; linarith only [low]
  have pos := mono_pos w hp 7
  have hi := mul_le_mul_of_nonneg_left (ordinary w hp h h') pos.le
  have a := conditional w hp hm
  have b := mul_le_mul_of_nonneg_right lo (add_nonneg (fee_nn w hp) (fee_nn w.flip hp))
  unfold GraphBound at graph
  rw [pay_eq,pay_eq] at graph
  have e := mul_pos (show 0 < margin by unfold margin; norm_num) pos
  unfold eps at a
  linarith only [a,b,e,hi,graph]

def GraphStep (W : α → α → ℝ) : Prop :=
  ∀ q, Law q → (∀ r, Law r → mono W q 7 ≤ mono W r 7) → GraphBound W q

theorem finite_bound (w : Kernel W) (hp : Law p)
    (h : Inputs W) (h' : Inputs (opp W)) (hg : GraphStep W) :
    2231/100000000000 < mono W p 7 := by
  obtain ⟨q,hq,hm⟩ := minimizer W 7 hp
  exact (bound_at_min w hq hm h h' (hg q hq hm)).trans_le (hm p hp)

#print axioms finite_bound
end Comparison.Sampling
