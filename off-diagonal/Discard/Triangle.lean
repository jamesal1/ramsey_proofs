module

public import Discard.Loss

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

def hit (u i j k : V) : ℝ :=
  if (¬G.Adj u i ∧ u ≠ i) ∧ (¬G.Adj u j ∧ u ≠ j) ∧ (¬G.Adj u k ∧ u ≠ k) then 0 else 1
def hazard (h : V → ℝ) (i j k : V) : ℝ :=
  (∑ u ∈ s, hit G u i j k) + h i + h j + h k
theorem hazard_lb (h : V → ℝ) (i j k : V) :
    deg G s i + h i + (deg G s j + h j) + (deg G s k + h k) -
      (co G s i j + co G s i k + co G s j k) ≤ hazard G s h i j k := by
  have aux (u : V) :
      a G i u + a G j u + a G k u - (a G i u * a G j u +
      a G i u * a G k u + a G j u * a G k u) ≤ hit G u i j k := by
    rw [asymm i u, asymm j u, asymm k u]
    by_cases p : G.Adj u i <;> by_cases b : G.Adj u j <;> by_cases c : G.Adj u k <;>
      norm_num [hit,a,p,b,c]
    split <;> norm_num
  have := sum_le_sum (s:=s) (fun u _ => aux u)
  simp only [sum_add_distrib, sum_sub_distrib] at this
  unfold hazard deg co
  linarith

def total (F : V → V → V → ℝ) := ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, tri G i j k * F i j k

theorem tMove (h : V → ℝ) : Move G s h (T G) = total G s (hazard G s h) := by
  let F := fun u i j k : V => tri G i j k * hit G u i j k +
    h u * (tri G i j k * (if u ≠ i ∧ u ≠ j ∧ u ≠ k then 0 else 1))
  have ht : Move G s h (T G) = ∑ u ∈ s, ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, F u i j k := by
    simp only [Move,drop,del,tloss,F,hit,mul_sum,sum_add_distrib]
  rw [ht, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have eq (u : V) : F u i j k = tri G i j k * (hit G u i j k +
      (if u = i then h u else 0) + (if u = j then h u else 0) + (if u = k then h u else 0)) := by
    unfold F
    by_cases b : i = j
    · subst j; simp [tri]
    by_cases c : i = k
    · subst k; simp [tri]
    by_cases d : j = k
    · subst k; simp [tri]
    by_cases e : u = i
    · subst u; simp [b,c]; ring
    by_cases g : u = j
    · subst u; simp [e,d]; ring
    by_cases l : u = k
    · subst u; simp [e,g]; ring
    simp [e,g,l]
  simp only [eq, ← mul_sum, sum_add_distrib, sum_ite_eq',hi,hj,hk,ite_true,hazard]

theorem cyclic (F : V → V → V → ℝ) :
    total G s (fun i j k => F j k i) = total G s F := by
  unfold total
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [tri12 i j k,tri23 j i k]

theorem charge (K q : ℝ) (hk : 0 ≤ K) (hq : 0 < q) :
    0 ≤ total G s (fun i j k => K / q * (row G s i - co G s i j * co G s i k)) := by
  apply sum_nonneg
  intro i _
  have he : ∑ j ∈ s, ∑ k ∈ s, tri G i j k * (co G s i j * co G s i k) ≤ row G s i * row G s i := by
    unfold row
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    unfold tri
    have := mul_le_of_le_one_right (mul_nonneg (ap (G:=G) i j) (ap (G:=G) i k)) (au (G:=G) j k)
    exact (mul_le_mul_of_nonneg_right this (mul_nonneg (cp _ _) (cp _ _))).trans (le_of_eq (by ring))
  have hf : 0 ≤ K/q * ((∑ j ∈ s, ∑ k ∈ s, tri G i j k) * row G s i -
        ∑ j ∈ s, ∑ k ∈ s, tri G i j k * (co G s i j * co G s i k)) := by
    rw [← row_eq]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr he)
  simpa only [mul_sub, sum_sub_distrib,mul_sum,sum_mul,mul_left_comm (K / q)] using hf

end Discard
