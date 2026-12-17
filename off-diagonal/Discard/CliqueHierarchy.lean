module

public import Discard.FourExcess
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical

namespace Discard.Excess
set_option maxHeartbeats 1400000

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

def edgeLink (v w : V) := link G (link G s v) w

/-- Expose the first oriented edge of an arbitrary ordered clique. -/
theorem edge_copies (r : ℕ) :
    copies G (r+2) s = ∑ v ∈ s, ∑ w ∈ s,
      a G v w * copies G r (edgeLink G s v w) := by
  rw [copies]
  refine sum_congr rfl fun v _ => ?_
  rw [copies]
  unfold edgeLink link
  rw [sum_filter]
  exact sum_congr rfl fun w _ => by by_cases h : G.Adj v w <;> simp [a,h]

lemma copies_two : copies G 2 s = M G s := by
  rw [copies,M]
  refine sum_congr rfl fun v _ => ?_
  rw [dlink]
  simp [copies,N]

/-- The only local remainder in the variance identity is the signed
edge deficit inside the common neighborhood. -/
theorem edge_variance (p b : ℝ) :
    p * (∑ i ∈ s, ∑ j ∈ s, a G i j * (co G s i j-b)^2) =
    copies G 4 s - 2*p*b*T G s + p*b^2*M G s +
    ∑ i ∈ s, ∑ j ∈ s, a G i j *
      (p * (N (edgeLink G s i j))^2 - M G (edgeLink G s i j)) := by
  have c (v w : V) : N (edgeLink G s v w) = co G s v w := by
    rw [clink,dlink]; rfl
  rw [edge_copies G s 2]
  conv_rhs => lhs; rhs; rw [M]
  simp only [copies_two,c,T,deg,row,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Covariance for a pair in an r-clique, with w the normalized
codegree and h the normalized number of completions. -/
lemma pair_split (w h : ℝ) (r : ℕ) :
    h*(w-1) = (w-1) + (w-1)^2*(∑ i ∈ range r, w^i) +
      (w-1)*(h-w^r) := by
  have t : (w-1)*(∑ i ∈ range r, w^i) = w^r-1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  linarith only [congrArg (fun u => (w-1)*u) t]

/-- First moment interpolation in a form with no fractional powers.
Applications take f = y^2 times the two-thirds power of a surplus. -/
theorem two_thirds {ι : Type} (I : Finset ι) (m f g : ι → ℝ) {c : ℝ}
    (cp : 0 < c) (mn : ∀ i ∈ I, 0 ≤ m i) (gn : ∀ i ∈ I, 0 ≤ g i)
    (dom : ∀ i ∈ I, f i ^ 3 ≤ g i ^ 2)
    (mass : ∑ i ∈ I, m i ≤ 1)
    (moment : ∑ i ∈ I, m i * g i ≤ c^3) :
    ∑ i ∈ I, m i * f i ≤ c^2 := by
  have step (i : ι) (hi : i ∈ I) : 3*c*f i ≤ 2*g i+c^3 := by
    have h := dom i hi
    have n := gn i hi
    by_contra! bad
    have v : (2*g i+c^3)^3 < (3*c*f i)^3 :=
      pow_lt_pow_left₀ bad (by positivity) (by decide)
    linarith only [v,mul_le_mul_of_nonneg_left h (show 0 ≤ c^3 by positivity),
      mul_nonneg (sq_nonneg (g i-c^3)) (show 0 ≤ 8*g i+c^3 by positivity)]
  have z : ∑ i ∈ I, 3*c*(m i * f i) ≤ ∑ i ∈ I, (2*(m i*g i)+c^3*m i) :=
    sum_le_sum fun i hi => by
      linarith only [mul_le_mul_of_nonneg_left (step i hi) (mn i hi)]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at z
  apply le_of_mul_le_mul_left _ (show 0 < 3*c by positivity)
  linarith only [z,moment,mul_le_mul_of_nonneg_left mass (show 0 ≤ c^3 by positivity)]

/-- n counts additional ranks beyond two. -/
def exponent : ℕ → ℝ
  | 0 => 3
  | n+1 => (7 + 2*exponent n)/3

def cutoff (n : ℕ) : ℝ := exponent n / (2*(1+exponent n))

theorem exponent_formula (n : ℕ) : exponent n = 7 - 4*(2/3)^n := by
  induction n with
  | zero => norm_num [exponent]
  | succ n ih => rw [exponent,ih,pow_succ]; ring

theorem five_cutoff : cutoff 3 = 157/368 := by norm_num [cutoff,exponent]

theorem cutoff_limit : Tendsto cutoff atTop (nhds (7/16)) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  have e : Tendsto exponent atTop (nhds 7) := by
    simp only [funext exponent_formula]
    simpa using (tendsto_const_nhds (x:=(7:ℝ))).sub (a.const_mul 4)
  unfold cutoff
  convert e.div (((tendsto_const_nhds (x:=(1:ℝ))).add e).const_mul 2)
    (by norm_num) using 2
  norm_num

end Discard.Excess
