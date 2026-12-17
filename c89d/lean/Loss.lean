module
public import Flags

/- Replace the nested reciprocal by an affine expression before
   passing to a host graph. The omitted mass is an actual difference
   of two clique counts. -/
@[expose] public noncomputable section
namespace Comparison.Sampling
open Box89
variable {α : Type} [Fintype α] {p q : α → ℝ} {W : α → α → ℝ}

theorem K_mono (w : Kernel W) (hp : ∀ i, 0 ≤ p i) (h : ∀ i, p i ≤ q i) (n : ℕ) :
    K W p n ≤ K W q n := by
  induction n generalizing p q with
  | zero => simp [K]
  | succ n ih =>
    rw [K,K]
    refine Finset.sum_le_sum fun i _ => mul_le_mul (h i) ?_
      (K_nn w (pin_nn w hp i) _) ((hp i).trans (h i))
    exact ih (pin_nn w hp i) fun j => mul_le_mul_of_nonneg_right (h j) (w.lo i j)

-- The extra root misses the first member of an opposite clique in
-- its colour, but does not miss all seven in that colour.
def lost (W : α → α → ℝ) (q : α → ℝ) :=
  ∑ t, q t * (degree W q t * K (opp W) (pin (opp W) q t) 6 - K (opp W) (pin W q t) 7)

theorem loss_nn (w : Kernel W) (hq : ∀ i, 0 ≤ q i) : 0 ≤ lost W q := by
  have lo : (∑ t, q t * K (opp W) (pin W q t) 7) ≤
      ∑ t, q t * (degree W q t * K (opp W) (pin (opp W) q t) 6) := by
    have ks (y : α) : K (opp W) (pin W q y) 7 = ∑ t, pin W q y t * K (opp W) (pin (opp W) (pin W q y) t) 6 := by rw [K]
    simp only [ks, degree, mass, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun y _ => ?_
    have m : K (opp W) (pin (opp W) (pin W q y) t) 6 ≤ K (opp W) (pin (opp W) q t) 6 :=
      K_mono w.flip (pin_nn w.flip (pin_nn w hq y) t)
        (fun j => mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hq j) (w.hi y j))
          (w.flip.lo t j)) _
    have v := mul_le_mul_of_nonneg_left m (mul_nonneg (hq y) (pin_nn w hq y t))
    simp only [pin,w.symm y t] at v ⊢
    linarith only [v]
  simp only [lost,mul_sub,Finset.sum_sub_distrib]
  exact sub_nonneg.mpr lo

def tangent (d : ℝ) := (30-25*d)/9
def blueRaw (W : α → α → ℝ) (q : α → ℝ) :=
  ∑ t, q t * (L / mass q * K (opp W) (pin W q t) 7 +
    L * (degree (opp W) q t / mass q) * K (opp W) (pin (opp W) q t) 6)

theorem blue_identity (W : α → α → ℝ) (q : α → ℝ) (h : mass q ≠ 0) :
    blueRaw W q = L * (K (opp W) q 7 - (1/mass q) * lost W q) := by
  have e (t : α) : degree (opp W) q t = mass q - degree W q t := by
    simp only [degree,mass,pin,opp,mul_sub,mul_one,Finset.sum_sub_distrib]
  unfold blueRaw lost
  conv_rhs => rw [show K (opp W) q 7 =
    ∑ t, q t * K (opp W) (pin (opp W) q t) 6 from K.eq_2 _ _ _]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [e]
  field_simp
  ring

theorem blue_upper (w : Kernel W) (hq : ∀ i, 0 ≤ q i) :
    blueRaw W q ≤ L * (K (opp W) q 7 - tangent (mass q)*lost W q) := by
  rcases (show 0 ≤ mass q from Finset.sum_nonneg fun i _ => hq i).eq_or_lt with z|z
  · have h (i : α) : q i = 0 := by
      have a := Finset.single_le_sum (f := q) (fun j _ => hq j) (Finset.mem_univ i)
      exact (a.trans z.ge).antisymm (hq i)
    have l : lost W q = 0 := by unfold lost; apply Finset.sum_eq_zero; intro t _; rw [h t,zero_mul]
    have b : blueRaw W q = 0 := by unfold blueRaw; apply Finset.sum_eq_zero; intro t _; rw [h t,zero_mul]
    rw [l,b,mul_zero,sub_zero]
    exact mul_nonneg (by unfold L; norm_num) (K_nn w.flip hq _)
  rw [blue_identity W q z.ne']
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (reciprocal z) (loss_nn w hq)) _) (by unfold L; norm_num)

def redRaw (W : α → α → ℝ) (q : α → ℝ) :=
  ∑ t, q t * (degree W q t * K W (pin W q t) 5 + K W (pin (opp W) q t) 6)
def cascade (W : α → α → ℝ) (q : α → ℝ) :=
  redRaw W q + L * (K (opp W) q 7 - tangent (mass q)*lost W q)
def nestedUpper (W : α → α → ℝ) (p : α → ℝ) :=
  ∑ s, p s * cascade W (pin W p s)

theorem nested_upper (w : Kernel W) (hp : Law p) :
    edge W p (nestedCharge W p) ≤ nestedUpper W p := by
  refine Finset.sum_le_sum fun s _ => ?_
  have aux := mul_le_mul_of_nonneg_left
    (add_le_add_right (blue_upper w (pin_nn w hp.1 s)) (redRaw W (pin W p s))) (hp.1 s)
  apply le_trans _ aux
  unfold blueRaw redRaw
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => le_of_eq ?_
  dsimp only [nestedCharge, degree, both, cross, pin]
  ring

def upperPay (W : α → α → ℝ) (p : α → ℝ) :=
  Tsum W p - κ * nestedUpper W p - c * edge W p (commonCharge W p)
theorem pay_lower (w : Kernel W) (hp : Law p) : upperPay W p ≤ graphPay W p :=
  by
  unfold upperPay graphPay
  linarith only [mul_le_mul_of_nonneg_left (nested_upper w hp) (show 0 ≤ κ by unfold κ; norm_num)]

theorem via_upper (w : Kernel W) (hp : Law p)
    (h : margin * mono W p 7 ≤ upperPay W p + upperPay (opp W) p) :
    GraphBound W p := h.trans (add_le_add (pay_lower w hp) (pay_lower w.flip hp))

end Comparison.Sampling
