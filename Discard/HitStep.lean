module

public import Discard.HitStepT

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

variable {P : Plan} {x d q K : ℝ} {p : Law s}

lemma drift_gap {n F a b c l m : ℝ} (hn : 0 < n) (hf : 0 < F)
    (hq : 0 < q) (hd : 0 < d) (eq : q*n = F*a)
    (mom : 2*q*l+2*q*b ≤ m+(2*q^2+3*q)*a+c) :
    (1-2*d)*(F*a^2-n*b)-n*d*(3*a+c/q) ≤
    F*(a-d/q*l)^2-n*(b-d/q*m) := by
  have h := mul_le_mul_of_nonneg_left mom (show 0 ≤ n*(d/q) by positivity)
  rw [show n*(d/q)*(2*q*l+2*q*b) = 2*(d/q)*l*(q*n)+2*n*d*b by field_simp,
      show n*(d/q)*(m+(2*q^2+3*q)*a+c) =
        n*(d/q)*m+2*d*(q*n)*a+n*d*(3*a+c/q) by field_simp; ring,eq] at h
  linarith only [h,mul_nonneg hf.le (sq_nonneg (d/q*l))]

lemma gap_step_debit {c : ℝ} (cc : 0 ≤ c) (ns : 0 < N s)
    (sn : p.E N ≤ N s*exp (-x))
    (sm : N s^2*exp P.H*reserve P x ≤ exp P.H*(p.E N)^2-N s*p.E (M G)+c)
    (st : p.E (T G) ≤ N s*exp (2*P.H+envelope P x)) (h0 : 0 ≤ x)
    (hx : x+d ≤ finish P) (hd : 0 < d) (hs : d ≤ exp (-2*P.h-12))
    (eq : q*N s = exp P.H*p.E N) (hl : exp (P.H-x-W P.g) ≤ q) :
    N s^2*exp P.H*reserve P (x+d) ≤
    exp P.H*(p.E N-d/q*p.E (loss G (price P x) q N))^2-
      N s*(p.E (M G)-d/q*p.E (loss G (price P x) q (M G))) + c := by
  have qp := (exp_pos _).trans_le hl
  have hk := P.kpos x
  have hx' : x ≤ finish P := by linarith
  have c : (1+3*price P x)*p.E (T G)/q ≤
      N s*exp P.H*exp (-2*x)*(charge P x/4) := by
    rw [div_le_iff₀ qp]
    apply le_trans (mul_le_mul_of_nonneg_left st (by positivity))
    have hp := P.cpos x
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
    have a := mul_le_mul_of_nonneg_right (P.triangle_bill hx')
      (show 0 ≤ N s*exp P.H*exp (-2*x)*exp (P.H-x-W P.g) by positivity)
    rw [show (1+3*price P x)*exp (envelope P x)*exp (3*x+W P.g)*
          (N s*exp P.H*exp (-2*x)*exp (P.H-x-W P.g)) =
          (1+3*price P x)*(N s*exp (2*P.H+envelope P x)) by
            rw [show 2*P.H+envelope P x =
              envelope P x+(3*x+W P.g)+P.H+(-2*x)+(P.H-x-W P.g) by ring]
            simp only [exp_add]; ring] at a
    linarith only [a]
  have hM := p.mono (F:=(2*q) • loss G (price P x) q N + (2*q) • M G)
    (H:=loss G (price P x) q (M G) + (2*q^2+3*q) • N + (1+3*price P x) • T G)
    (fun u _ => by
      simpa using boundM G u qp hk.le (le_refl (0:ℝ)) zero_le_one)
  simp only [map_add,map_smul,smul_eq_mul] at hM
  apply le_trans _ (add_le_add (drift_gap ns (exp_pos _) qp hd eq hM) le_rfl)
  have b : 3*p.E N+(1+3*price P x)*p.E (T G)/q ≤
      N s*exp P.H*exp (-2*x)*(charge P x/2) := by
    linarith only [c,sn,mul_le_mul_of_nonneg_left (P.degree_bill hx') ns.le]
  have dd : 0 ≤ 1-2*d := by linarith [P.tiny hs]
  linarith only [mul_le_mul_of_nonneg_left b (mul_pos ns hd).le,
    mul_le_mul_of_nonneg_left sm dd,mul_nonneg hd.le cc,
    mul_le_mul_of_nonneg_left (P.reserve_step h0 hx hd hs)
      (show 0 ≤ N s^2 * exp P.H by positivity)]

lemma gap_step (A : Frame G s P) (S : State G P x p) (h0 : 0 ≤ x)
    (hx : x+d ≤ finish P) (hd : 0 < d) (hs : d ≤ exp (-2*P.h-12))
    (eq : q*N s = exp P.H*p.E N) (hl : exp (P.H-x-W P.g) ≤ q) :
    N s^2*exp P.H*reserve P (x+d) ≤
    exp P.H*(p.E N-d/q*p.E (loss G (price P x) q N))^2-
      N s*(p.E (M G)-d/q*p.E (loss G (price P x) q (M G))) := by
  simpa only [add_zero] using gap_step_debit (c:=0) le_rfl A.ns S.n
    (by simpa using S.m) S.t h0 hx hd hs eq hl

lemma extend (A : Frame G s P) (S : State G P x p) (h0 : 0 ≤ x)
    (hx : x+d ≤ finish P) (hd : 0 < d) (hs : d ≤ exp (-2*P.h-12))
    (hdr : d*P.power ≤ 1/2) (hc : d*(N s*(2+P.H*N s^2)) ≤ 1) :
    ∃ p' : Law s, State G P (x+d) p' := by
  let q := exp P.H*p.E N/N s
  have n := A.ns
  have eq : q*N s = exp P.H*p.E N := div_mul_cancel₀ _ n.ne'
  have hx' : x ≤ finish P := by linarith
  have strong := lowerQ A S hx' eq
  have hl : exp (P.H-x-W P.h) ≤ q :=
    (exp_le_exp.mpr (by unfold W; linarith [P.gh])).trans strong
  have hq := (P.lower hx').trans hl
  have qp := (exp_pos _).trans_le hl
  have hk := (P.kpos x).le
  have hp : 0 ≤ d/q := by positivity
  have hcap : d/q*(q*(N s*(2+price P x*N s^2))) ≤ 1 := by
    rw [← mul_assoc,div_mul_cancel₀ _ qp.ne']
    exact le_trans (by gcongr; exact P.kh x) hc
  refine ⟨p.step G hq hk hp hcap,?_,?_,?_,?_,?_,?_⟩
  · rw [step_unit,S.norm]
  · rw [step_E]
    have b := p.avg (F:=N) (H:=loss G (price P x) q N) (c:=q) (by
      intro u _
      change q*N u ≤ Move G u _ N
      rw [nMove,show q*N u=∑ _ ∈ u, q by simp [N,mul_comm]]
      refine sum_le_sum fun i _ => ?_
      unfold rate
      linarith [le_max_left (q-deg G u i) 0,
        mul_nonneg (div_nonneg hk qp.le) (rp (G:=G) (s:=u) i)])
    have v := mul_le_mul_of_nonneg_left b hp
    rw [← mul_assoc,div_mul_cancel₀ _ qp.ne'] at v
    have hn := p.pos N (fun u _ => by unfold N; positivity)
    rw [neg_add,exp_add,← mul_assoc]
    linarith only [v,mul_le_mul_of_nonneg_right S.n (exp_pos (-d)).le,
      mul_le_mul_of_nonneg_left (add_one_le_exp (-d)) hn]
  · rw [step_E]
    have a := mul_le_mul_of_nonneg_left
      (p.mono (F:=N) (H:=loss G (price P x) q (α G)) (fun u _ =>
        alphaMove G u _ (rate_pos u qp hk))) hp
    rw [show d/q*p.E N = d*(N s/exp P.H) by field_simp; linarith only [eq]] at a
    linarith only [S.a,a]
  · rw [step_E,step_E]; exact gap_step A S h0 hx hd hs eq strong
  · rw [step_E]; exact triangle_step A S h0 hx' hl hd (P.tiny hs)
  · exact risk_step A S h0 hd hdr hq strong hp hcap

end Discard.Hit
