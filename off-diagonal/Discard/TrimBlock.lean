module

public import Discard.CenteredHits

/-! Exact triangle accounting on a retained set. The removed set need not
come from one particular order of high-degree trims. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical

namespace Discard.Excess
set_option maxHeartbeats 1600000
variable {V : Type} (G : SimpleGraph V) (s b : Finset V)

/-- Ambient codegree surplus tested only on edges with both ends retained. -/
def insideCost (q : ℝ) :=
  ∑ i ∈ b, ∑ j ∈ b, a G i j * (co G s i j - q^2 * N s)

/-- The contribution of an omitted vertex is the link deficit less the
square of its deviation in degree into the retained set. -/
def outsideCost (q : ℝ) (v : V) :=
  q * deg G b v ^ 2 - M G (link G b v) - q * (deg G b v - q*N b)^2

lemma rooted_count (v : V) :
    (∑ i ∈ b, ∑ j ∈ b, a G i j * (a G i v * a G j v)) =
      M G (link G b v) := by
  unfold M deg link
  simp only [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [asymm i v, asymm j v]
  by_cases hi : G.Adj v i <;> by_cases hj : G.Adj v j <;> simp [a,hi,hj]

lemma inside_split (sub : b ⊆ s) (q : ℝ) :
    insideCost G s b q =
      T G b + (∑ v ∈ s \ b, M G (link G b v)) - q^2 * N s * M G b := by
  unfold insideCost T row M
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · simp_rw [co, mul_sum]
    rw [show (∑ i ∈ b, ∑ j ∈ b, ∑ v ∈ s, a G i j * (a G i v * a G j v)) =
        ∑ v ∈ s, M G (link G b v) by
          simp_rw [← rooted_count]
          rw [sum_comm (s := s)]
          exact sum_congr rfl fun i _ => sum_comm]
    rw [← sum_sdiff sub, add_comm]
    congr 1
    simp_rw [← rooted_count]
    rw [sum_comm (s := b) (f := fun v i => ∑ j ∈ b, a G i j * (a G i v * a G j v))]
    exact sum_congr rfl fun i _ => sum_comm
  · simp only [deg, ← sum_mul, mul_comm]

lemma outside_degrees (sub : b ⊆ s) :
    (∑ v ∈ s \ b, deg G b v) + M G b = ∑ i ∈ b, deg G s i := by
  unfold M
  rw [sum_sdiff sub]
  unfold deg
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => asymm _ _

/-- A single identity for an arbitrary block of removals. -/
theorem trim_block (sub : b ⊆ s) (q : ℝ) :
    T G b - q^3 * N b ^ 3 =
      insideCost G s b q +
      2*q^2*N b * (∑ i ∈ b, (q*N s - deg G s i)) +
      (∑ v ∈ s \ b, outsideCost G b q v) -
      q^2*(N s + 2*N b)*(q*N b^2 - M G b) := by
  have step (v : V) : outsideCost G b q v =
      2*q^2*N b * deg G b v - q^3*N b^2 - M G (link G b v) := by
    unfold outsideCost
    ring
  have sz : ((s \ b).card : ℝ) = N s - N b := by
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
    rfl
  rw [inside_split G s b sub]
  simp_rw [step]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, sum_const, nsmul_eq_mul, sz, ← outside_degrees G s b sub]
  change _ = _ + 2*q^2*N b * (N b * _ - _) + _ - _
  ring

/- The ledger is linear in the vertices of the ambient set. -/
def ledger (q : ℝ) := ∑ v ∈ s, -outsideCost G b q v

theorem ledger_eq (sub : b ⊆ s) (q : ℝ) :
    ledger G s b q =
      insideCost G s b q + 2*q^2*N b * (∑ i ∈ b, (q*N s - deg G s i)) -
      q^2*N s*(q*N b^2 - M G b) := by
  have init := trim_block G s b sub q
  have localSum : (∑ v ∈ b, outsideCost G b q v) =
      -(T G b - q^3*N b^3 + 2*q^2*N b*(q*N b^2 - M G b)) := by
    have steps (v : V) : outsideCost G b q v =
        2*q^2*N b * deg G b v - q^3*N b^2 - M G (link G b v) := by
      unfold outsideCost
      ring
    have tr : (∑ v ∈ b, M G (link G b v)) = T G b := by
      rw [← triangles,copies]
      exact sum_congr rfl fun v _ => (copies_two _ _).symm
    simp_rw [steps]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, tr]
    unfold M N
    ring
  unfold ledger
  rw [sum_neg_distrib, ← sum_sdiff sub, localSum]
  linarith only [init]

/-- A tangent bound on the contribution of an omitted vertex. -/
theorem outside_bound (v : V) {q η e : ℝ} (hq : 0 ≤ q) (hη : 0 ≤ η) (hu : η ≤ 1/2)
    (den : q*(1-η)*deg G b v ^ 2 ≤ M G (link G b v) + e) :
    outsideCost G b q v ≤ 2*η*q^3*N b^2 + e := by
  have h : deg G b v ^ 2 ≤ 2*(deg G b v-q*N b)^2 + 2*(q*N b)^2 := by
    linarith only [sq_nonneg (deg G b v-2*q*N b)]
  unfold outsideCost
  linarith only [den, mul_le_mul_of_nonneg_left h (mul_nonneg hq hη),
    mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hu)) (sq_nonneg (deg G b v-q*N b))]

/-- One step with ordinary deletion followed by arbitrary extra removals.
The reference orders appear as inverse weights. -/
theorem ledger_step (u w : Finset V) (h₁ : u ⊆ s) (h₂ : w ⊆ u)
    (p : ℝ) {r r' q : ℝ} (hr : r = (1-q)*r') :
    r' * ledger G w b p - r * ledger G s b p =
      r' * (q * ledger G s b p - ledger G (s \ u) b p) +
      r' * ∑ v ∈ u \ w, outsideCost G b p v := by
  have f : ledger G (s \ u) b p + ledger G u b p = ledger G s b p :=
    sum_sdiff h₁
  have g : ledger G (u \ w) b p + ledger G w b p = ledger G u b p :=
    sum_sdiff h₂
  rw [hr, ← neg_neg (∑ v ∈ u \ w, outsideCost G b p v), ← sum_neg_distrib]
  change _ = _ + r' * -ledger G (u \ w) b p
  rw [← f, ← g]
  ring

/-- At a degree-capped start, the endpoint slack pays the initial
degree deficits as soon as the unnormalized edge deficit is preserved.
The error r allows integer rounding at the trim threshold. -/
theorem block_bound (sub : b ⊆ s) {q η e r : ℝ}
    (hq : 0 ≤ q) (hη : 0 ≤ η) (hu : η ≤ 1/2)
    (degCap : ∀ i ∈ s, deg G s i ≤ q*N s)
    (keep : q*N s^2 - M G s ≤ q*N b^2 - M G b + r)
    (den : ∀ v ∈ s \ b, q*(1-η)*deg G b v ^ 2 ≤ M G (link G b v) + e) :
    T G b - q^3*N b^3 + q^2*N s*(q*N b^2 - M G b) ≤
      insideCost G s b q + 2*q^2*N b*r +
      (N s-N b)*(2*η*q^3*N b^2 + e) := by
  have d : (∑ i ∈ b, (q*N s - deg G s i)) ≤ q*N b^2 - M G b + r := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub
      (fun i hi _ => sub_nonneg.mpr (degCap i hi))) ?_
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    change N s * (q*N s) - M G s ≤ _
    linarith
  have c := sum_le_sum fun v hv => outside_bound G b v hq hη hu (den v hv)
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at c
  change _ ≤ (N s-N b)*_ at c
  rw [trim_block G s b sub]
  have bn : 0 ≤ N b := by unfold N; positivity
  linarith only [c,mul_le_mul_of_nonneg_left d (show 0 ≤ 2*q^2*N b by positivity)]

end Discard.Excess
