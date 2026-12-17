module
public import Normalize
meta import Normalize
meta import FastScore

/- Moments of two distinct ordered members of the seven-clique. -/
@[expose] public noncomputable section
namespace Comparison.PairMoments
open Finset Marks

def distinctSum (f : Fin 7 → Fin 7 → ℝ) :=
  ∑ i, ∑ j ∈ univ.erase i, f i j

theorem move_pair {x y u v : Fin 7} (ne : x ≠ y) (nd : u ≠ v) :
    ∃ σ : Small, σ x = u ∧ σ y = v := by
  let p := Equiv.swap x u
  have hx : p x = u := Equiv.swap_apply_left x u
  have e : u ≠ p y := hx ▸ p.injective.ne ne
  refine ⟨p.trans (Equiv.swap (p y) v),?_,?_⟩
  · rw [Equiv.trans_apply,hx,Equiv.swap_apply_of_ne_of_ne e nd]
  · exact Equiv.swap_apply_left _ _

theorem pair_average (f : Fin 7 → Fin 7 → ℝ) :
    (∑ σ : Small, f (σ 0) (σ 1)) = 120 * distinctSum f := by
  have move (x y : Fin 7) (h : x ≠ y) :
      (∑ σ : Small, f (σ x) (σ y)) = ∑ σ : Small, f (σ 0) (σ 1) := by
    obtain ⟨π,r,u⟩ := move_pair (x := 0) (y := 1) (by decide) h
    rw [← r,← u]
    exact Equiv.sum_comp (Equiv.mulRight π) (fun σ : Small => f (σ 0) (σ 1))
  have stable (σ : Small) : distinctSum (fun x y => f (σ x) (σ y)) = distinctSum f := by
    unfold distinctSum
    rw [← Equiv.sum_comp σ (fun x => ∑ y ∈ univ.erase x, f x y)]
    apply Finset.sum_congr rfl
    intro x _
    rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _)]
    rw [Equiv.sum_comp σ (fun y => f (σ x) y)]
  have h : (5040 : ℝ)*distinctSum f = 42 * ∑ σ : Small, f (σ 0) (σ 1) := by
    calc
      _ = ∑ σ : Small, distinctSum (fun x y => f (σ x) (σ y)) := by
        simp [stable,Fintype.card_perm,Nat.factorial]
      _ = ∑ x : Fin 7, ∑ y ∈ univ.erase x, ∑ σ : Small, f (σ 0) (σ 1) := by
        unfold distinctSum
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y hy => move x y (mem_erase.mp hy).1.symm
      _ = _ := by simp [card_erase_of_mem]; ring
  linarith

theorem centered (x y : Fin 7 → ℝ) :
    (∑ i, (x i - (∑ t, x t)/7)*(y i - (∑ t, y t)/7)) =
      (∑ i, x i * y i) - (∑ i, x i)*(∑ i, y i)/7 := by
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def factor (x : Fin 7 → ℝ) (i j : Fin 7) :=
  100*x i*(2 - x j) - 56

theorem affine (x y : Fin 7 → ℝ) (hx : ∀ i, x i*x i = x i) (hy : ∀ i, y i*y i = y i) :
    let a := ∑ i, x i
    let b := ∑ i, y i
    let n := ∑ i, x i*y i
    distinctSum (fun i j => factor x i j * factor y i j) =
      7*(40000*n-11200*(a+b)+21952) - 100*a*(200*n-56*a) -
      100*b*(200*n-56*b) + 10000*n*n - (10000*n-5600*(a+b)+21952) := by
  have p (i j) : factor x i j * factor y i j =
      40000*(x i*y i) - 11200*(x i + y i) + 3136 -
        100*(200*(x i*y i)-56*x i)*x j - 100*(200*(x i*y i)-56*y i)*y j +
        10000*(x i*y i)*(x j*y j) := by unfold factor; ring
  have diag (i) : factor x i i * factor y i i =
      10000*(x i*y i) - 5600*(x i+y i) + 3136 := by
    have e (z : Fin 7 → ℝ) (hz : z i*z i = z i) : factor z i i = 100*z i-56 := by
      unfold factor; linear_combination -100*hz
    rw [e x (hx i),e y (hy i)]
    ring
  unfold distinctSum
  simp only [sum_erase_eq_sub (mem_univ _),diag]
  simp only [p,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring_nf
  rw [← Finset.sum_mul (s := Finset.univ) (f := fun i => x i*y i) (a := (7:ℝ))]
  ring


open Numeric

def bit (m : ℕ) (i : Fin 7) : ℕ := 1-digit m i.val
def hit (m : ℕ) (i : Fin 7) := (bit m i : ℝ)

theorem bit_table :
    (∀ x : Fin 128, (∑ i, bit x.val i) = 7-count x.val) ∧
    (∀ x y : Fin 128, (∑ i, bit x.val i * bit y.val i) =
      count ((127-x.val) &&& (127-y.val))) := by native_decide

theorem total {x : ℕ} (hx : x < 128) : ∑ i, hit x i = ↑(7-count x : ℕ) := by
  unfold hit
  exact_mod_cast bit_table.1 ⟨x,hx⟩

theorem both {x y : ℕ} (hx : x < 128) (hy : y < 128) :
    ∑ i, hit x i * hit y i = (count ((127-x) &&& (127-y)) : ℝ) := by
  unfold hit
  exact_mod_cast bit_table.2 ⟨x,hx⟩ ⟨y,hy⟩

theorem idem (m : ℕ) (i : Fin 7) : hit m i * hit m i = hit m i := by
  have e : bit m i = 0 ∨ bit m i = 1 := by unfold bit; omega
  unfold hit
  rcases e with h|h <;> simp [h]

theorem affine_average {x y : ℕ} (hx : x < 128) (hy : y < 128) :
    ∑ σ : Small, factor (hit x) (σ 0) (σ 1) * factor (hit y) (σ 0) (σ 1) =
    120 * (Numeric.affine (↑(7-count x : ℕ)) (↑(7-count y : ℕ))
      (count ((127-x) &&& (127-y))) : ℝ) := by
  rw [pair_average (fun i j => factor (hit x) i j * factor (hit y) i j),
    affine _ _ (idem _) (idem _)]
  simp only [total hx,total hy,both hx hy,Numeric.affine,Int.cast_sub, Int.cast_mul,
    Int.cast_add,Int.cast_ofNat,Int.cast_natCast]

theorem centered_masks {x y : ℕ} (hx : x < 128) (hy : y < 128) :
    (∑ i, (hit x i - (↑(7-count x : ℕ) : ℝ)/7) *
        (hit y i - (↑(7-count y : ℕ) : ℝ)/7)) =
      (count ((127-x) &&& (127-y)) : ℝ) -
        (↑(7-count x : ℕ) : ℝ)*↑(7-count y : ℕ)/7 := by
  simpa only [total hx,total hy,both hx hy] using centered (hit x) (hit y)

#print axioms affine_average

end Comparison.PairMoments
