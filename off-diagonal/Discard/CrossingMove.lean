module

public import Discard.RareTuples

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

namespace Sample

variable {q d : ℝ} {p : Law s}

def Transition (G : SimpleGraph V) (s : Finset V) (q d : ℝ) (p : Law s) : Prop :=
  ∀ f, p.E f = f s - d/q * Move G s (rate G s 0 q) f

lemma transition (G : SimpleGraph V) (hq : 1 ≤ q) (hd : 0 ≤ d)
    (small : d*(N s*2) ≤ 1) : ∃ p : Law s, Transition G s q d p := by
  have qp : 0 < q := by linarith
  have hc : d/q * (q * (N s * (2+(0:ℝ)*N s^2))) ≤ 1 := by
    rw [← mul_assoc,div_mul_cancel₀ _ qp.ne']; simpa using small
  refine ⟨(start s).step G hq le_rfl (by positivity) hc,fun f => ?_⟩
  rw [step_E]; rfl

def hit (G : SimpleGraph V) (s : Finset V) (q : ℝ) (w : Finset V) (v : V) :=
  if v ∈ w then 0 else q/(1+deg G s v+rate G s 0 q v)

lemma hit_bounds (G : SimpleGraph V) (s : Finset V) (qp : 0 < q) (w : Finset V) (v : V) :
    0 ≤ hit G s q w v ∧ hit G s q w v ≤ 1 := by
  have h := dp (G:=G) (s:=s) v
  have hr := rate_pos (G:=G) s qp (le_refl 0) v
  unfold hit
  split
  · simp
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by
    simp only [rate,zero_div,zero_mul,add_zero]
    linarith [le_max_left (q-deg G s v) 0])⟩

lemma hit_mean (step : Transition G s q d p) (qp : 0 < q) (v : V) (hv : v ∈ s) :
    p.E (fun w => hit G s q w v) = d := by
  let B := 1+deg G s v+rate G s 0 q v
  have bp : 0 < B := by
    have := dp (G:=G) (s:=s) v
    have := rate_pos (G:=G) s qp (le_refl 0) v
    unfold B; positivity
  have h (i : V) :
      hit G s q s v - hit G s q (drop G s i) v +
      rate G s 0 q i * (hit G s q s v - hit G s q (del s i) v) =
      -(q/B)*a G v i + if i = v then -(q/B)*(1+rate G s 0 q v) else 0 := by
    rw [asymm v i]
    by_cases e : i = v
    · subst i; simp [hit,drop,del,hv,B]; ring
    by_cases adj : G.Adj i v <;> simp [hit,drop,del,hv,B,e,Discard.a,adj]
  rw [step,Move]
  simp only [h,sum_add_distrib,← mul_sum, sum_ite_eq',ite_eq_left hv]
  rw [show hit G s q s v = 0 by simp [hit,hv]]
  change 0 - d/q * (-(q/B)*deg G s v + -(q/B)*(1+rate G s 0 q v)) = d
  rw [← mul_add,show deg G s v + (1+rate G s 0 q v) = B by unfold B; ring]
  field_simp; ring

lemma diffuse_move_small {K D : ℝ} (A : Large t L) (S : RankScale L K D) (lh : 0 ≤ log H) (qp : 0 < q)
    (hd : 0 ≤ d) (step : Transition G s q d p) (ha : α G s ≤ exp L)
    (cap : Links G ⌈K⌉₊ s (q*exp (L + ((⌈K⌉₊:ℝ)-1)*(log H+2-L)))) :
    Diffuse p (hit G s q) (4*exp (log H+10-(L-D))) (d*exp (-3*L)) (exp (-(30*K^2*L))) := by
  intro f hf hm atom
  let z := exp (log H+10-(L-D))
  have zp : 0 < z := exp_pos _
  have atz (v) (hv : v ∈ s) : f v ≤ z := by
    apply (atom v hv).trans
    unfold z
    rw [exp_le_exp]
    linarith [A.pos,S.dn,mul_le_mul_of_nonneg_right (one_le_pow₀
      (show 1 ≤ K by linarith [S.lo]) (n:=2)) A.lp.le]
  let g := fun w => if 4*z < ∑ v ∈ s, f v*hit G s q w v then (1:ℝ) else 0
  let R := s.filter fun i => 3*z ≤ ∑ v ∈ link G s i, f v
  have rare : N R < q*exp (-3*L) :=
    CliqueMoment.few A S lh qp ha cap hf hm atom (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have zero : g s = 0 := by unfold g; rw [sum_eq_zero (fun v hv => by simp [hit,hv])]; exact ite_eq_right (by linarith)
  have loss (i) (hi : i ∈ s) :
      g s - g (drop G s i) + rate G s 0 q i * (g s - g (del s i)) ≥
      -(if 3*z ≤ ∑ v ∈ link G s i, f v then (1:ℝ) else 0) := by
    have single (w : Finset V) (v : V) (hv : v ∈ s) : f v*hit G s q w v ≤ f v :=
      mul_le_of_le_one_right (hf v hv) (hit_bounds G s qp w v).2
    have rem : (∑ v ∈ s, f v * hit G s q (del s i) v) ≤ z := by
      rw [sum_eq_single_of_mem i hi (fun v hv e => by simp [hit,del,hv,Ne.symm e])]
      exact (single _ i hi).trans (atz i hi)
    have gd : g (del s i) = 0 := ite_eq_right (by linarith)
    rw [zero,gd,sub_self,mul_zero,add_zero,zero_sub,ge_iff_le,neg_le_neg_iff]
    split
    · unfold g; split <;> norm_num
    next low =>
      have b : (∑ v ∈ s, f v * hit G s q (drop G s i) v) ≤
          (∑ v ∈ link G s i, f v) + f i := by
        have e : f i = ∑ v ∈ s, if v = i then f v else 0 := by simp [hi]
        rw [link,sum_filter,e,← sum_add_distrib]
        refine sum_le_sum fun v hv => ?_
        by_cases e : v=i
        · subst v; simpa using single (drop G s i) i hi
        by_cases a : G.Adj i v
        · simpa [a,e] using single (drop G s i) v hv
        simp [a,e,hit,drop,hv,Ne.symm e]
      exact le_of_eq (ite_eq_right (by linarith [atz i hi]))
  have bill := sum_le_sum loss
  rw [sum_neg_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at bill
  change -N R ≤ Move G s (rate G s 0 q) g at bill
  change p.E g ≤ _
  rw [step,zero]
  have b := mul_le_mul_of_nonneg_left (show - (q * exp (-3*L)) ≤ Move G s (rate G s 0 q) g by
    linarith only [rare,bill]) (by positivity : 0 ≤ d/q)
  rw [mul_neg,← mul_assoc,div_mul_cancel₀ _ qp.ne'] at b
  linarith only [b]

end Sample
end Discard.Hit
