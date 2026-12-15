module

public import Discard.Law

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

open Law
variable {q K θ A ε : ℝ}

/-- A vertexwise square bound. The choice θ = 0 controls density,
while θ = ε also charges the additional order loss from discards. -/
lemma pivot {d R : ℝ} (hp : 0 ≤ d) (hr : 0 ≤ R)
    (hq : 0 < q) (hk : 0 ≤ K) (_ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    let h := max (q-d) 0 + K/q * R
    (2+θ)*q*(1+d+h) + 2*q*d ≤
      (2*d^2 - R + 2*d*h) + ((2+θ+θ^2)*q^2+3*q) + (1+3*K)*R := by
  dsimp
  have he : q*(K/q*R)=K*R := by field_simp
  have h1 := mul_le_mul_of_nonneg_right ht' (mul_nonneg hk hr)
  have h2 := mul_nonneg hp (show 0 ≤ K/q*R by positivity)
  have h3 := mul_le_mul_of_nonneg_right ht' hq.le
  rcases le_total d q with h|h
  · rw [max_eq_left (by linarith : 0 ≤ q-d)]
    linarith only [he,congrArg (fun z : ℝ => θ*z) he,h1,h2,h3,sq_nonneg (θ*q)]
  · rw [max_eq_right (by linarith : q-d ≤ 0)]
    linarith only [he,congrArg (fun z : ℝ => θ*z) he,h1,h2,h3,
      sq_nonneg (d-q),sq_nonneg (d-q-θ*q),sq_nonneg (θ*q)]

lemma boundN (hq : 0 < q) (_hk : 0 ≤ K) :
    loss G K q N s ≤ (1+q)*N s + M G s + (K/q)*T G s := by
  change Move G s _ _ ≤ _
  rw [nMove, show (1+q)*N s = ∑ _ ∈ s, (1+q) by simp [N,mul_comm]; ring]
  unfold M T
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold rate
  linarith [max_le (sub_le_self q (dp (G:=G) (s:=s) i)) hq.le]

lemma boundM (hq : 0 < q) (hk : 0 ≤ K) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    (2+θ)*q * loss G K q N s + (2*q)*M G s ≤
      loss G K q (M G) s + ((2+θ+θ^2)*q^2+3*q)*N s + (1+3*K)*T G s := by
  change (2+θ)*q * Move G s _ _ + _ ≤ Move G s _ _ + _ + _
  rw [nMove,mMove,show ((2+θ+θ^2)*q^2+3*q)*N s =
    ∑ _ ∈ s, ((2+θ+θ^2)*q^2+3*q) by simp [N,mul_comm]; ring]
  unfold M T
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => pivot (dp _) (rp _) hq hk ht ht'

lemma capSub {t : Finset V} (h : Cap G s A) (ht : t ⊆ s) : Cap G t A := by
  intro i hi j hj he
  apply le_trans _ (h i (ht hi) j (ht hj) he)
  exact sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => mul_nonneg (ap _ _) (ap _ _)

lemma initT (h : Cap G s A) : T G s ≤ A*M G s := by
  unfold T M row deg
  simp only [mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  by_cases he : G.Adj i j
  · simpa [a,he] using h i hi j hj he
  · simp [a,he]

namespace Law
variable {s} (p : Law s)
lemma meanN (hq : 0 < q) (hk : 0 ≤ K) :
    p.E (loss G K q N) ≤ (1+q)*p.E N + p.E (M G) + (K/q)*p.E (T G) := by
  have u := p.mono (F:=loss G K q N) (H:=(1+q) • N + M G + (K/q) • T G)
    (fun t _ => boundN G t hq hk)
  rw [map_add, map_add,map_smul,map_smul] at u
  exact u

lemma meanM (hq : 0 < q) (hk : 0 ≤ K) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hm : p.E (M G) = q * p.E N) :
    (2+θ)*q * p.E (loss G K q N) ≤
      p.E (loss G K q (M G)) + ((θ+θ^2)*q^2+3*q)*p.E N + (1+3*K)*p.E (T G) := by
  have u := p.mono (F:=((2+θ)*q) • loss G K q N + (2*q) • M G)
    (H:=loss G K q (M G) + ((2+θ+θ^2)*q^2+3*q) • N + (1+3*K) • T G)
    (fun t _ => boundM G t hq hk ht ht')
  simp only [map_add,map_smul,smul_eq_mul,hm] at u
  linarith only [u]

lemma meanT (hq : 0 < q) (hk : 0 ≤ K) (he : 0 ≤ ε) (hke : 1 ≤ K*ε)
    (hc : Cap G s A) :
    max (3*q-3*A) ((2-2*ε)*q) * p.E (T G) ≤ p.E (loss G K q (T G)) :=
  p.avg fun t ht => trates G t hq hk he hke (capSub G s hc ht)

end Law
end Discard
