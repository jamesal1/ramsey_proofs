module

public import Discard.HitScale

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

namespace Plan
variable (P : Plan) {x d q : ℝ}

lemma classic_edge (old : P.A+20 ≤ P.hits*(P.D-5*P.h-P.g/2-140))
    (hx : x < threshold P) (hq : exp (P.H-x-W P.g) ≤ q) :
    16*exp P.A*barrier P x^P.hits ≤ exp (ell P x)^(2*P.hits)*q^P.hits := by
  have hU : line P x ≤ P.H+P.h-P.D+102-x := by
    have xh : x ≤ P.H := by unfold threshold at hx; linarith [P.lo,P.ds,P.big,P.lp]
    apply (P.top xh).trans; apply max_le le_rfl
    unfold threshold at hx; linarith
  have h1 : -2*P.h-15 ≤ ell P x := le_max_left _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le hq P.hits) (by positivity))
  unfold barrier
  rw [mul_assoc,← exp_nat_mul,← exp_add,← exp_nat_mul,← exp_nat_mul,← exp_add]
  apply mulExp; apply numExp; unfold W
  push_cast
  have jp : (0:ℝ) ≤ P.hits := by positivity
  linarith only [old,jp,mul_le_mul_of_nonneg_left hU jp,mul_le_mul_of_nonneg_left h1 jp]

lemma room (h0 : 0 ≤ x) (hx : x < threshold P) (hd : 0 < d)
    (hsmall : d*P.power ≤ 1/2) (hq : exp (P.H-x-W P.g) ≤ q) :
    ManyRoom P.hits (exp P.A) q (eta P x) (barrier P x) (barrier P (x+d))
      (exp (-1)) d P.power (barrier P x) (exp (ell P x)) := by
  have hlt := hx
  have hx := hx.le
  have big := P.big
  have sl := P.small
  have gp := P.gp
  have hp : 0 < q := lt_of_lt_of_le (exp_pos _) hq
  have r : (P.power:ℝ) ≤ exp (P.h+7) := P.rhi
  have hL : P.H+P.h-P.D+100-x ≤ line P x := by
    unfold line; dsimp only; rw [min_eq_left hx]
    linarith [mul_nonneg h0 (exp_pos (-P.h)).le, exp_pos ((x-threshold P)/P.hits)]
  have hU : line P x ≤ P.H+P.h-P.D+102-x := by
    have xh : x ≤ P.H := by unfold threshold at hx; linarith [P.lo,P.ds,big]
    apply (P.top xh).trans; apply max_le le_rfl
    unfold threshold at hx; linarith
  have ht : x ≤ P.H+P.h-P.D-P.L-P.u := hx
  have h1 := le_max_left (-2*P.h-15) ((x-threshold P)/P.hits-P.h-log P.hits-10)
  have h2 := le_max_right (-2*P.h-15) ((x-threshold P)/P.hits-P.h-log P.hits-10)
  change _ ≤ ell P x at h1 h2
  unfold threshold at h2
  have eight : (8:ℝ) ≤ exp 8 := numExp (by norm_num)
  have low : exp (ell P x-8) ≤ exp (ell P x)/8 := by
    rw [exp_sub]; exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) eight
  refine ⟨exp_pos _,exp_pos _,(exp_pos _).le,by unfold eta; positivity,
    P.eSmall hx,hd,hsmall,?_,exp_pos _,?_,?_,?_,?_⟩
  · unfold barrier
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (P.slide hx hd)
      (Nat.cast_nonneg (α:=ℝ) P.power)]
  · unfold barrier
    rw [← exp_nat_mul,← exp_add,← exp_add]
    apply mulExp; apply numExp
    rcases P.floor with hu|hu
    · have jp : (0:ℝ) < P.hits := by exact_mod_cast P.jp
      have val := mul_le_mul_of_nonneg_left h2 jp.le
      rw [mul_sub,mul_sub,mul_sub,mul_div_cancel₀ _ jp.ne'] at val
      linarith only [hL,hu,val]
    · unfold threshold at hlt; linarith
  · rcases P.edge with old|⟨edge,floor⟩
    · exact Or.inl (P.classic_edge old hlt hq)
    right
    have jp : (0:ℝ) < P.hits := by exact_mod_cast P.jp
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (exp_pos _).le low P.hits) (by unfold barrier; positivity))
      unfold barrier
      rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      have val := mul_le_mul_of_nonneg_left h2 jp.le
      rw [mul_sub,mul_sub,mul_sub,mul_div_cancel₀ _ jp.ne'] at val
      linarith only [hL,floor,val]
    · refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le low P.hits)
        (pow_le_pow_left₀ (exp_pos _).le hq P.hits) (by positivity) (by positivity))
      unfold barrier
      rw [← exp_nat_mul,← exp_add,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
      unfold W
      linarith only [edge,jp,mul_le_mul_of_nonneg_left hU jp.le,mul_le_mul_of_nonneg_left h1 jp.le]
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r
        (show (0:ℝ) ≤ 2 by norm_num)) (exp_pos _).le) ?_
    rw [mul_assoc,← exp_add]
    unfold ell eta
    rcases le_total (-2*P.h-15) ((x-threshold P)/P.hits-P.h-log P.hits-10) with a|a
    · rw [max_eq_right a]
      apply le_add_of_nonneg_of_le (exp_pos _).le; apply mulExp; apply numExp; linarith
    · rw [max_eq_left a]
      apply le_add_of_le_of_nonneg _ (exp_pos _).le; apply mulExp; apply numExp; linarith
  · unfold barrier
    rw [← exp_add,← exp_add,one_le_exp_iff]
    linarith [P.lo]

lemma cap (h0 : 0 ≤ x) (hx : x ≤ finish P) (hq : exp (P.H-x-W P.h) ≤ q) :
    3 * barrier P x ≤ (exp (-P.h)+exp (x-stage P))*q := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity))
  rw [add_mul,← exp_add,← exp_add]
  have h := P.top (hx.trans P.fh)
  unfold barrier
  rcases le_max_iff.mp h with h|h
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    apply mulExp; apply numExp; unfold W; linarith [P.ds,P.big]
  · apply le_add_of_nonneg_of_le (exp_pos _).le
    apply mulExp; apply numExp; unfold stage; linarith

lemma freeze (hx : threshold P ≤ x) (hd : 0 < d) :
    barrier P (x+d) = barrier P x := by
  unfold barrier line; rw [min_eq_right hx,min_eq_right (by linarith : threshold P ≤ x+d)]

end Plan
end Discard.Hit
