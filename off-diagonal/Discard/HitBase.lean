module

public import Discard.HitBound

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

/-- Uniform selection without discards on a triangle-free graph. -/
def raw (G : SimpleGraph V) (s : Finset V) (f : Finset V → ℝ) :=
  Move G s (fun _ => 0) f

lemma raw_lower (G : SimpleGraph V) (s : Finset V) (z : ℝ) (hc : Cap G s 0) :
    4*z*M G s - 2*z^2*N s ≤ raw G s (M G) := by
  have t := initT G s hc
  have l : 4*z*M G s - 2*z^2*N s ≤ raw G s (M G)+T G s := by
    rw [raw,mMove,T,M,mul_sum,show 2*z^2*N s=∑ _ ∈ s, 2*z^2 by simp [N,mul_comm],
      ← sum_sub_distrib,← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (z-deg G s i)]
  linarith

variable {p : Law s} {d x L : ℝ}

lemma raw_update (G : SimpleGraph V) (p : Law s) (hc : Cap G s 0)
    {a δ : ℝ} (ha : 0 ≤ a) (eq : p.E (M G) = a*p.E N)
    (hd : 0 ≤ δ) (hs : δ * N s ≤ 1) :
    ∃ p' : Law s, p'.E N = (1-δ)*p.E N ∧
      p'.E (M G) ≤ (1-2*δ)*p.E (M G)+2*δ*p.E N ∧
      p'.E (α G) ≤ p.E (α G)-δ/(1+a)*p.E N := by
  let τ := δ/(1+a)
  have tp : 0 ≤ τ := by unfold τ; positivity
  let p' : Law s := {
    E := {
      toFun := fun f => p.E (f-τ • (fun u => raw G u f))
      map_add' := by
        intro f g
        rw [← map_add]
        congr 1; ext u; simp [raw,Move,Pi.sub_apply,sum_sub_distrib,sum_add_distrib]; ring
      map_smul' := by
        intro r f
        rw [RingHom.id_apply,← map_smul]
        congr 1; ext u; simp [raw,Move,Pi.sub_apply,← mul_sub,← mul_sum]; ring }
    pos := by
      intro f hf
      apply p.pos
      intro u hu
      change 0 ≤ f u - τ*raw G u f
      have b : raw G u f ≤ N u*f u := by
        unfold raw Move
        rw [show N u*f u=∑ _ ∈ u, f u by simp [N]]
        refine sum_le_sum fun i _ => ?_
        simp only [zero_mul,add_zero]
        exact sub_le_self _ (hf _ ((filter_subset _ _).trans hu))
      have v : τ*N u ≤ 1 := by
        apply le_trans _ hs
        exact mul_le_mul (div_le_self hd (by linarith : 1 ≤ 1+a))
          (Nat.cast_le.mpr (card_le_card hu)) (by unfold N; positivity) hd
      rw [sub_nonneg]
      apply le_trans (mul_le_mul_of_nonneg_left b tp)
      rw [← mul_assoc]; exact mul_le_of_le_one_left (hf _ hu) v }
  have E (f) : p'.E f = p.E f-τ*p.E (fun u => raw G u f) := by
    change p.E (f-τ • (fun u => raw G u f)) = _
    simp
  refine ⟨p',?_,?_,?_⟩
  · have e : (fun u => raw G u N) = N + M G := by
      ext u; simp [raw,nMove,sum_add_distrib,N,M]
    rw [E,e,map_add,eq]
    unfold τ; field_simp
  · have m := p.mono (F:=(4*a) • M G - (2*a^2) • N) (H:=fun u => raw G u (M G))
      (fun u hu => raw_lower _ _ _ (capSub _ _ hc hu))
    simp only [map_sub,map_smul,smul_eq_mul,eq] at m
    rw [E]
    apply sub_le_iff_le_add.mpr
    have hn := p.pos N (fun _ _ => by unfold N; positivity)
    have v := mul_le_mul_of_nonneg_left m tp
    have g : τ*(4*a*(a*p.E N)-2*a^2*p.E N) ≥ 2*δ*(a*p.E N)-2*δ*p.E N := by
      unfold τ; field_simp; linarith only [mul_nonneg hd hn]
    linarith only [v,g,congrArg (fun z => 2*δ*z) eq]
  · rw [E]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (p.mono
      (F:=N) (H:=fun u => raw G u (α G)) (fun u _ => alphaMove G u _ (fun _ => le_rfl))) tp) _

lemma earn {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ exp (L-x)+2) (hd : 0 < d) (hs : d ≤ 1/4) :
    d*(1-d)-3*(exp (x+d-L)-exp (x-L)) ≤ (1-exp (-d))/(1+a)*exp (L-x) := by
  have t := exp_inc (a:=x-L) (b:=x+d-L)
  have e : d*(1-d) ≤ 1-exp (-d) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp d) (exp_pos (-d)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at h
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-d)) hd.le]
  have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e
    (by positivity : (0:ℝ) ≤ 1+a)) (exp_pos (L-x)).le
  apply le_trans _ h
  have s : 1-3*exp (x-L) ≤ exp (L-x)/(1+a) := by
    apply le_trans _ (div_le_div_of_nonneg_left (exp_pos _).le
      (by positivity : 0 < 1+a) (add_le_add le_rfl hu))
    rw [le_div_iff₀ (by positivity)]
    have b : exp (x-L)*exp (L-x)=1 := by rw [← exp_add,show x-L+(L-x)=0 by ring,exp_zero]
    linarith [exp_pos (x-L)]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [t,mul_le_mul_of_nonneg_left s (show 0 ≤ d*(1-d) from mul_nonneg hd.le (by linarith)),
    mul_pos (sq_pos_of_pos hd) (exp_pos (x-L))]

end Discard.Hit
