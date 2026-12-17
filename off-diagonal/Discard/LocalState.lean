module

public import Discard.LocalClean

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 1600000

variable {V : Type} {G : SimpleGraph V} {s u w : Finset V}

namespace Local
variable {P : Plan} {x d q K B t : ℝ} {j r : ℕ} {p : Law s}

/-- Unlike the Ramsey frame, no order bound or global independence cap. -/
structure Input (G : SimpleGraph V) (s : Finset V) (P : Plan) : Prop where
  ns : 0 < N s
  roots : LocalCap G s P.hits (exp P.A)
  margin : Margin P
  cap : Cap G s (exp (P.H+P.h-P.D))
  pad : M G s ≤ N s*exp P.H*(1-exp (-P.g-2))
  tri : T G s ≤ N s*exp (2*P.H+P.h-P.L)

structure Stage (G : SimpleGraph V) (P : Plan) (x : ℝ) (p : Law s) (paid : ℝ) : Prop where
  norm : p.E unit = 1
  n : p.E N ≤ N s*exp (-x)
  a : p.E (α G) + x*(N s/exp P.H) ≤ α G s
  m : N s^2*exp P.H*reserve P x ≤ exp P.H*(p.E N)^2-N s*p.E (M G)+2*N s*exp P.H*paid
  t : p.E (T G) ≤ N s*exp (2*P.H+envelope P x)
  ok : Supported p G (barrier P x)
  nn : 0 ≤ paid
  bill : paid + p.E (debt G P x) ≤ (1+x)*dust P*M G s

lemma init (A : Input G s P) : Stage G P 0 (start s) 0 := by
  have ns := A.ns
  refine ⟨rfl,?_,?_,?_,?_,?_,le_rfl,?_⟩
  · change N s ≤ _; simp
  · change α G s + _ ≤ _; simp
  · change _ ≤ exp P.H*N s^2-N s*M G s+_
    unfold reserve
    rw [mul_zero,exp_zero,one_mul]
    linarith only [mul_le_mul_of_nonneg_left A.pad ns.le,
      mul_le_mul_of_nonneg_left (P.cu (le_refl (0:ℝ))) (show 0 ≤ N s^2 * exp P.H by positivity)]
  · change T G s ≤ _
    apply A.tri.trans
    apply mul_le_mul_of_nonneg_left _ ns.le
    rw [exp_le_exp]; unfold envelope bend
    linarith [exp_pos (min (0-stage P) 0),le_max_right (0-stage P) 0,exp_pos ((0-finish P)/2)]
  · intro F H h
    apply h s Subset.rfl
    intro i hi j hj e
    apply (A.cap _ hi _ hj e).trans
    rw [barrier,exp_le_exp]; linarith [P.baseD]
  · rw [zero_add,add_zero,one_mul]; exact init_debt A.cap

lemma dust_small (P : Plan) : dust P ≤ exp (-5*P.H) := by
  have lo : 7*P.H ≤ (P.power:ℝ) := by
    apply le_trans _ P.rlo
    rw [exp_add,P.scale,mul_comm]
    exact mul_le_mul_of_nonneg_left (numExp (by norm_num)) P.hp.le
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P.rhi
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ exp (-1)^P.power))
  rw [mul_assoc,← exp_nat_mul,← exp_add]
  apply mulExp; apply numExp; linarith [P.big,P.span]

variable {paid : ℝ}

lemma paid_small (A : Input G s P) (S : Stage G P x p paid)
    (hx : x ≤ finish P) :
    2*paid ≤ N s*exp (-2*x)*exp (-P.h-6) := by
  have ns := A.ns
  have md := A.pad.trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le))
  have pay := (le_add_of_nonneg_right (p.pos _ (fun _ _ => debt_nn))).trans S.bill
  have xc : 1+x ≤ exp P.H := numExp (by linarith [hx.trans P.fh])
  have dn : 0 ≤ dust P := by unfold dust; positivity
  have ub := pay.trans (mul_le_mul (mul_le_mul xc (dust_small P) dn (exp_pos _).le)
    md mp (by positivity))
  apply (mul_le_mul_of_nonneg_left ub (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [show 2*(exp P.H*exp (-5*P.H)*(N s*exp P.H)) =
      N s*(2*(exp P.H*exp (-5*P.H)*exp P.H)) by ring,mul_assoc (N s)]
  apply mul_le_mul_of_nonneg_left _ ns.le
  rw [← exp_add,← exp_add,← exp_add]
  apply mulExp; apply numExp; linarith [hx.trans P.fh,P.big,P.span]

lemma target_lower (A : Input G s P) (S : Stage G P x p paid)
    (hx : x ≤ finish P) (eq : q*N s = exp P.H*p.E N) :
    exp (P.H-x-W P.g) ≤ q := by
  have n := A.ns
  have a := p.pos (M G) (fun _ _ => mp)
  have b := p.pos N (fun _ _ => by unfold N; positivity)
  have extra : exp (-2*W P.g) + exp (-P.h-6) ≤ cushion P x := by
    have l : x*exp (-2*P.h-6) ≤ exp (-P.h-6) := by
      apply mulExp; rw [show -P.h-6-(-2*P.h-6)=P.h by ring,P.scale]; exact hx.trans P.fh
    have t : exp (-P.h-6+(x-finish P)/4) ≤ exp (-P.h-6) := exp_le_exp.mpr (by linarith)
    have u : exp (-2*W P.g) ≤ exp (-P.g-6) := exp_le_exp.mpr (by unfold W; linarith)
    have c : exp (-P.h-6) ≤ exp (-P.g-6) := exp_le_exp.mpr (by linarith [P.gh])
    have v : 4*exp (-P.g-6) ≤ exp (-P.g-2) := by apply mulExp; apply numExp; linarith
    unfold cushion; linarith
  have w := mul_le_mul_of_nonneg_left extra (show 0 ≤ N s^2*exp P.H*exp (-2*x) by positivity)
  have bill := mul_le_mul_of_nonneg_left (paid_small A S hx) (show 0 ≤ N s*exp P.H by positivity)
  have h : N s*exp (-x-W P.g) ≤ p.E N := by
    by_contra! h
    have l := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h b (by decide : (2:ℕ) ≠ 0)) (exp_pos P.H)
    rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-x-W P.g) = -2*x + -2*W P.g by push_cast; ring,exp_add] at l
    have m := S.m
    unfold reserve at m
    linarith only [m,w,l,bill,mul_nonneg n.le a]
  apply le_of_mul_le_mul_right _ n
  rw [eq,show P.H-x-W P.g=P.H+(-x-W P.g) by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos P.H).le]

end Local
end Discard.Hit
