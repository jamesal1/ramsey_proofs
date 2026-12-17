module

public import Discard.TrimBlock

/-! Signed edge slack before and after selecting a center. Counts are
ordered. The joint score includes the factor 1-q. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical

namespace Discard.Excess
set_option maxHeartbeats 1800000

variable {V : Type} (G : SimpleGraph V) (s u b : Finset V)

def jointScore (q : ℝ) :=
  (1-q)*insideCost G s b q + q*ledger G s b q - ledger G (s \ u) b q

/-- U is the ordinary survivor set, B any further restriction. -/
theorem joint_decomposition (hu : u ⊆ s) (q : ℝ) :
    jointScore G s u b q =
      (1-q)*insideCost G s b q + ledger G u b q - (1-q)*ledger G s b q := by
  have step : ledger G (s \ u) b q + ledger G u b q = ledger G s b q :=
    sum_sdiff hu
  unfold jointScore
  rw [← step]
  ring

/-- Exact pre-trim identity. The mixed products with the random order
are kept until taking expectations. -/
theorem ordinary_score (hu : u ⊆ s) (q : ℝ) :
    jointScore G s u u q =
      T G u + q^3*(N u)^3 + q^3*((1-q)*N s)*(N u)^2
      - q^2*(2*N u+(1-q)*N s)*M G u
      - 2*(1-q)*q^2*N u*(∑ i ∈ u, (q*N s-deg G s i)) := by
  have t : insideCost G u u q = T G u - q^2*N u*M G u := by
    rw [inside_split G u u (Subset.refl _)]
    simp
  have e : (∑ i ∈ u, (q*N u-deg G u i)) = q*N u^2 - M G u := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    change N u * _ - M G u = _
    ring
  rw [joint_decomposition G s u u hu,ledger_eq G u u (Subset.refl _),
      ledger_eq G s u hu,t,e]
  ring

/-- Taylor expansion at the mean order l, with h the order fluctuation. -/
theorem order_expansion (q l h m g : ℝ) :
    q^3*(l+h)^3 + q^3*l*(l+h)^2 - q^2*(2*(l+h)+l)*m - 2*(1-q)*q^2*(l+h)*g =
    2*q^3*l^3 - 3*q^2*l*m - 2*(1-q)*q^2*l*g +
      (5*q^3*l^2 - 2*q^2*m - 2*(1-q)*q^2*g)*h + 4*q^3*l*h^2 + q^3*h^3 := by
  ring

/-- Survival covariance on an edge pays for itself from that edge's
initial codegree deficit. No lower bound on codegrees is needed. -/
theorem pay_covariance {q C c cap : ℝ}
    (hq : 0 ≤ q) (hu : q ≤ 1/7) (hc : c ≤ cap) (hC : -q^2 ≤ C) :
    ((1-q)^3+3*(1-q)*C)*(c-cap) ≤ -(cap-c)/2 := by
  have hi : (1-q)^3+3*(1-q)*C ≥ 1/2 := by
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6/7)
      (show 6/7 ≤ 1-q by linarith) 3
    have h₂ : q^2 ≤ (1/7:ℝ)^2 := pow_le_pow_left₀ hq hu 2
    have h₃ : 3*(1-q)*C ≥ -3*(1/7:ℝ)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1-q by linarith)
        (show 0 ≤ C+(1/7:ℝ)^2 by linarith),hq]
    linarith
  linarith only [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hc)]

/-- Conversion of the pair and triple moment identities into a signed
score with an centered third-order deletion moment k. -/
theorem mean_score (q n m t v c k : ℝ) :
    ((1-q)^3*t + 3*(1-q)*v - k)
    + 2*q^3*((1-q)*n)^3 - 3*q^2*((1-q)*n)*((1-q)^2*m+c)
    - 2*(1-q)*q^2*((1-q)*n)*((1-q)*(q*n^2-m)) =
    (1-q)^3*(t-q^2*n*m) + 3*(1-q)*(v-q^2*n*c)-k := by
  ring

/-- Regular graphs with one closed-neighborhood deletion. Inputs are
the expected edge and triangle counts by inclusion-exclusion. All
terms have been multiplied by n to avoid division. -/
theorem regular_score (q n m t v K : ℝ)
    (reg : m = n*(q*n-1)) :
    let b := (1-q)*n
    let σ := q^2*n*m-t
    let em := n*(1-q)^2*m+2*m-σ
    let et := n*(1-3*q)*t + 3*(v+2*q^2*n*t-(q^2*n)^2*m) + 3*t - K
    et + 2*n*q^3*b^3 - 3*q^2*b*em - 2*n*(1-q)*q^2*b^2 =
      q^5*n^2*m-K+3*v-3*q^2*(1-2*q)*n*m -
        (n*(1-3*q+3*q^2+3*q^3)+3)*σ := by
  subst m
  dsimp
  ring

/-- Algebra for the adaptive endpoint. Here z0 is the order shock,
z i the degree shock divided by q, and w i j the codegree shock
divided by q². No predictability or independence is required. -/
theorem centered_endpoint (q z0 : ℝ) (z : V → ℝ) (w : V → V → ℝ) :
    (∑ i ∈ b, ∑ j ∈ b, a G i j * w i j) -
      2*q*N b*(∑ i ∈ b, z i) + q*(N b)^2*z0 =
    (∑ i ∈ b, ∑ j ∈ b, a G i j * (w i j - z i - z j + z0)) +
      ∑ i ∈ b, (q*N b-deg G b i)*(z0-2*z i) := by
  have sw : (∑ i ∈ b, ∑ j ∈ b, a G i j*z j) =
      ∑ i ∈ b, ∑ j ∈ b, a G i j*z i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [asymm j i]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, sw]
  simp only [sub_mul, sum_sub_distrib, mul_left_comm (q * N b) 2,
    mul_left_comm (deg G b _) 2, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
  unfold deg N
  ring

/-- The endpoint degree deficit absorbs the one-vertex terms. -/
theorem endpoint_payment (q z0 : ℝ) (z : V → ℝ)
    (dc : ∀ i ∈ b, deg G b i ≤ q*N b) :
    (∑ i ∈ b, (q*N b-deg G b i)*(z0-2*z i)) - (q*(N b)^2-M G b) ≤
    ∑ i ∈ b, (q*N b-deg G b i)*max (z0-2*z i-1) 0 := by
  have h : q*(N b)^2-M G b = ∑ i ∈ b, (q*N b-deg G b i) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, M, N]
    ring
  rw [h, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  simpa [mul_sub] using mul_le_mul_of_nonneg_left
    (le_max_left (z0-2*z i-1) 0) (sub_nonneg.mpr (dc i hi))

end Discard.Excess
