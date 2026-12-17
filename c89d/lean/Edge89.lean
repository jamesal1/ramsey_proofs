module
public import Sampling
@[expose] public noncomputable section
namespace Comparison.Sampling
open Box89 Forms Data89
variable {α : Type} [Fintype α] {p : α → ℝ} {W : α → α → ℝ}

-- Integrate an ordered pair in one specified colour, including the
-- probability of that colour. The other summand uses the opposite colour.
def edge (W : α → α → ℝ) (p : α → ℝ) (f : α → α → ℝ) :=
  ∑ s, ∑ t, p s*p t*W s t*f s t

theorem edge_mono (w : Kernel W) (hp : Law p) {f g : α → α → ℝ}
    (h : ∀ s t, f s t ≤ g s t) : edge W p f ≤ edge W p g :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (h s t) (mul_nonneg (mul_nonneg (hp.1 s) (hp.1 t)) (w.lo s t))

theorem swap (w : Kernel W) (p : α → ℝ) (f : α → α → ℝ) :
    edge W p (fun s t => f t s) = edge W p f := by
  unfold edge
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [w.symm j i, mul_comm (p j)]

theorem sum_colors (p : α → ℝ) (W : α → α → ℝ) (f : α → α → ℝ) :
    edge W p f + edge (opp W) p f = ∑ s, ∑ t, p s*p t*f s t := by
  simp only [edge,← Finset.sum_add_distrib,opp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_first (p : α → ℝ) (W : α → α → ℝ) (f : α → ℝ) :
    edge W p (fun i _ => f i) = ∑ i, p i * degree W p i * f i := by
  unfold edge degree mass
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pin; ring

theorem total (hp : Law p) (W : α → α → ℝ) :
    edge W p (fun _ _ => 1) + edge (opp W) p (fun _ _ => 1) = 1 := by
  rw [sum_colors]
  simp only [mul_one, ← Finset.mul_sum, hp.2]

-- Exchange the roots in the blue summand, then integrate the two
-- original roots independently conditional on the fresh vertex.
theorem mixed_mean (w : Kernel W) (hp : Law p) :
    edge W p (mixed W p) + edge (opp W) p (mixed (opp W) p) =
      ∑ z, p z * degree W p z * (1-degree W p z) := by
  rw [← swap w.flip p (mixed (opp W) p)]
  simp only [mixed_flip]
  rw [sum_colors]
  have aux (i j : α) : p i * p j * mixed W p i j =
      ∑ z, p z * pin W p z i * pin (opp W) p z j := by
    unfold mixed mass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold cross pin opp
    rw [w.symm z i,w.symm z j]
    ring
  simp only [aux]
  calc
    _ = ∑ i, ∑ z, ∑ j, p z * pin W p z i * pin (opp W) p z j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← deg_flip hp W z]
      simp only [degree,mass,← Finset.mul_sum,← Finset.sum_mul]

def nullMean (W : α → α → ℝ) (p : α → ℝ) :=
  edge W p fun s t => N (degree W p s) (mixed W p s t)

theorem null_split (W : α → α → ℝ) (p : α → ℝ) :
    nullMean W p = (∑ s, p s * degree W p s * N (degree W p s) 0) +
      co nulls 3 * edge W p (mixed W p) := by
  rw [← sum_first p W (fun s => N (degree W p s) 0)]
  simp only [nullMean,edge,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  unfold N; ring

theorem null_mean (w : Kernel W) (hp : Law p) :
    nullMean W p + nullMean (opp W) p = 0 := by
  rw [null_split,null_split,add_add_add_comm,← mul_add,mixed_mean w hp]
  simp only [deg_flip hp,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  generalize degree W p i = d
  unfold N
  ring

def mom (W : α → α → ℝ) (p : α → ℝ) (s t : α) :=
  Q moment0 (degree W p s) (mixed W p s t) +
  Q moment1 (degree W p t) (mixed W p t s)
def M (W : α → α → ℝ) (p : α → ℝ) := edge W p (mom W p)

theorem moment_swap (w : Kernel W) (p : α → ℝ) :
    M W p = edge W p (fun s t => moments (degree W p s) (mixed W p s t)) := by
  have a := swap w p (fun s t => Q moment1 (degree W p s) (mixed W p s t))
  simp only [M,mom,moments,edge,mul_add,Finset.sum_add_distrib] at a ⊢
  rw [a]

def fee (W : α → α → ℝ) (p : α → ℝ) := edge W p (charge W p)

theorem charge_mean (w : Kernel W) (hp : Law p) (h : Inputs W) :
    M W p + nullMean W p - (49/100*margin)*edge W p (fun _ _ => 1)
       ≤ 10^8 * fee W p := by
  rw [moment_swap w]
  have b := edge_mono w hp (f := fun s t => moments (degree W p s) (mixed W p s t) +
    N (degree W p s) (mixed W p s t) - 49/100*margin)
    (g := fun s t => 10^8*charge W p s t) (charged w hp h)
  simp only [nullMean,fee,edge,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply le_trans _ (le_trans b _)
  · unfold edge
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact le_of_eq (by ring)
  · unfold edge
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact le_of_eq (by ring)

theorem ordinary (w : Kernel W) (hp : Law p) (h : Inputs W) (h' : Inputs (opp W)) :
    M W p + M (opp W) p - 49/100*margin ≤ 10^8 * (fee W p + fee (opp W) p) := by
  have a := add_le_add (charge_mean w hp h) (charge_mean w.flip hp h')
  have b := congrArg (fun r => 49/100*margin*r) (total hp W)
  linarith only [a,b,null_mean w hp]

end Comparison.Sampling
