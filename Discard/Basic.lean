module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Finiteness

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

def a (i j : V) : ℝ := if G.Adj i j then 1 else 0
def tri (i j k : V) := a G i j * a G i k * a G j k
def deg (i : V) := ∑ j ∈ s, a G i j
def co (i j : V) := ∑ k ∈ s, a G i k * a G j k
def row (i : V) := ∑ j ∈ s, a G i j * co G s i j
/-- N is order, M counts oriented edges and T counts ordered triangles. -/
def N (s : Finset V) : ℝ := s.card
def M := ∑ i ∈ s, deg G s i
def T := ∑ i ∈ s, row G s i
def drop (i : V) := s.filter fun j => ¬ G.Adj i j ∧ i ≠ j
def del (s : Finset V) (i : V) := s.filter fun j => i ≠ j
/-- Sum of losses from selecting a vertex or discarding just that vertex. -/
def Move (h : V → ℝ) (F : Finset V → ℝ) :=
  ∑ i ∈ s, ((F s - F (drop G s i)) + h i * (F s - F (del s i)))

variable {G s} (i j k : V)
theorem asymm : a G i j = a G j i := by unfold a; rw [G.adj_comm]
@[simp] theorem azero : a G i i = 0 := by simp [a]
theorem a01 : a G i j = 0 ∨ a G i j = 1 := by unfold a; split <;> simp
theorem ap : 0 ≤ a G i j := by rcases a01 (G:=G) i j with h|h <;> simp [h]
theorem au : a G i j ≤ 1 := by rcases a01 (G:=G) i j with h|h <;> simp [h]
theorem tp : 0 ≤ tri G i j k :=
  mul_nonneg (mul_nonneg (ap _ _) (ap _ _)) (ap _ _)
theorem csymm : co G s i j = co G s j i := by simp [co, mul_comm]
theorem cp : 0 ≤ co G s i j := sum_nonneg fun _ _ => mul_nonneg (ap _ _) (ap _ _)
theorem dp : 0 ≤ deg G s i := sum_nonneg fun _ _ => ap _ _
theorem rp : 0 ≤ row G s i := sum_nonneg fun _ _ => mul_nonneg (ap _ _) (cp _ _)
theorem mp : 0 ≤ M G s := sum_nonneg fun _ _ => dp _
theorem tpos : 0 ≤ T G s := sum_nonneg fun _ _ => rp _
theorem c_le : co G s i j ≤ deg G s i := sum_le_sum fun _ _ =>
  mul_le_of_le_one_right (ap _ _) (au _ _)
theorem d_le : deg G s i ≤ N s := by
  simpa [N,deg] using (sum_le_sum (s:=s) (fun j _ => au (G:=G) i j))
theorem r_le : row G s i ≤ N s ^ 2 := by
  calc
    _ ≤ ∑ j ∈ s, a G i j * N s := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ((c_le i j).trans (d_le i)) (ap _ _)
    _ = deg G s i * N s := by rw [deg, sum_mul]
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (d_le i) (by unfold N; positivity)
theorem row_eq : row G s i = ∑ j ∈ s, ∑ k ∈ s, tri G i j k := by
  simp [row, co, mul_sum, tri, mul_assoc]
theorem tri12 : tri G i j k = tri G j i k := by
  unfold tri; rw [asymm i j]; ring
theorem tri23 : tri G i j k = tri G i k j := by
  unfold tri; rw [asymm j k]; ring

theorem nDrop (hi : i ∈ s) : N s - N (drop G s i) = 1 + deg G s i := by
  have hn (u : Finset V) : N u = ∑ _ ∈ u, (1 : ℝ) := by simp [N]
  have he : (1 : ℝ) = ∑ j ∈ s, if i = j then (1:ℝ) else 0 := by simp [hi]
  rw [hn, hn, drop, sum_filter, ← sum_sub_distrib, deg, he, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst j; simp [hi]
  · by_cases b : G.Adj i j <;> simp [e,b,a,hi]

theorem nMove (h : V → ℝ) :
    Move G s h N = ∑ i ∈ s, (1 + deg G s i + h i) := by
  refine sum_congr rfl fun i hi => ?_
  have h1 := nDrop (G:=G) i hi
  have h2 : N s - N (del s i) = 1 := by
    have : del s i = s.erase i := by ext j; simp [del, ne_comm, and_comm]
    rw [this]; unfold N; rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩)]
    simp
  rw [h1,h2,mul_one]

end Discard
