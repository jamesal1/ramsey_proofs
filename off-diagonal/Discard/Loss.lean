module

public import Discard.Basic

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

theorem mloss (P : V → Prop) [DecidablePred P] :
    M G s - M G (s.filter P) =
    ∑ i ∈ s, ∑ j ∈ s, a G i j * (if P i ∧ P j then 0 else 1) := by
  simp only [M, deg, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : P i
  · simp only [h, ite_true, true_and, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp
  · simp [h]

theorem tloss (P : V → Prop) [DecidablePred P] :
    T G s - T G (s.filter P) =
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, tri G i j k * (if P i ∧ P j ∧ P k then 0 else 1) := by
  simp only [T, row_eq, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : P i
  · simp only [h, ite_true, true_and, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases g : P j
    · simp only [g, ite_true, true_and, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by split <;> simp
    · simp [g]
  · simp [h]

theorem mMove (h : V → ℝ) :
    Move G s h (M G) =
    ∑ i ∈ s, (2 * deg G s i ^ 2 - row G s i + 2 * deg G s i * h i) := by
  let F := fun u i j : V => a G i j * (if (¬G.Adj u i ∧ u ≠ i) ∧
    (¬G.Adj u j ∧ u ≠ j) then (0:ℝ) else 1) +
    h u * (a G i j * (if u ≠ i ∧ u ≠ j then 0 else 1))
  let B := fun i j : V => a G i j * (deg G s i + h i)
  have hp (i j : V) (hi : i ∈ s) (hj : j ∈ s) :
      ∑ u ∈ s, F u i j = B i j + B j i - a G i j * co G s i j := by
    have eq (u : V) : F u i j =
        a G i j * (a G i u + (if u = i then h u else 0)) +
        a G i j * (a G j u + (if u = j then h u else 0)) - a G i j * (a G i u * a G j u) := by
      unfold F
      by_cases e : G.Adj i j
      · have ne := e.ne
        by_cases b : u = i
        · subst u; simp [a,e,e.symm,ne,add_comm]
        by_cases c : u = j
        · subst u; simp [a,e,e.symm,b]
        rw [asymm i u, asymm j u]
        by_cases f : G.Adj u i <;> by_cases g : G.Adj u j <;> simp [a,e,f,g,b,c]
      · simp [a,e]
    simp only [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, B, co, deg, sum_ite_eq', hi, hj, ite_true]
    rw [asymm j i]
  have hb : ∑ i ∈ s, ∑ j ∈ s, B i j = ∑ i ∈ s, deg G s i * (deg G s i + h i) := by
    simp [B, ← sum_mul, deg]
  have hx : Move G s h (M G) = ∑ i ∈ s, ∑ j ∈ s, ∑ u ∈ s, F u i j := by
    rw [show Move G s h (M G) = ∑ u ∈ s, ∑ i ∈ s, ∑ j ∈ s, F u i j from by
      simp only [Move, drop, del, mloss, F, mul_sum, sum_add_distrib]]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [hx]
  trans ∑ i ∈ s, ∑ j ∈ s, (B i j + B j i - a G i j * co G s i j)
  · exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => hp i j hi hj
  simp only [sum_sub_distrib, sum_add_distrib, row]
  rw [show ∑ i ∈ s, ∑ j ∈ s, B j i = ∑ i ∈ s, ∑ j ∈ s, B i j from sum_comm, hb]
  simp only [mul_add, sum_add_distrib, mul_assoc, sq, ← mul_sum]
  ring

end Discard
