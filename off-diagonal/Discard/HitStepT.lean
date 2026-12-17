module

public import Discard.HitState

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

variable {P : Plan} {x d q : ℝ} {p : Law s}

lemma risk_step (A : Frame G s P) (S : State G P x p) (h0 : 0 ≤ x)
    (hd : 0 < d) (hdr : d*P.power ≤ 1/2) (hq : 1 ≤ q)
    (hl : exp (P.H-x-W P.g) ≤ q)
    (hp : 0 ≤ d/q)
    (hc : d/q*(q*(N s*(2+price P x*N s^2))) ≤ 1) :
    (p.step G hq (P.kpos x).le hp hc).E (riskAt G s P (x+d)) ≤
      (1+(x+d))*exp (-80*P.H) := by
  rcases lt_or_ge x (threshold P) with h|h
  · have z := hit_risk (G:=G) (P.kpos x).le p (A.ha (h0.trans_lt h)) (one_le_exp_iff.mpr P.ap)
      (fun _ hu => rooted hu) (P.room h0 h hd hdr hl) hq hp hc S.norm P.jp
    have hr := S.r
    unfold riskAt at hr ⊢
    linarith only [z,hr,mul_le_mul_of_nonneg_left (small_risk A) hd.le]
  · have hr : riskAt G s P (x+d) = riskAt G s P x := by
      unfold riskAt; rw [P.freeze h hd]
    rw [hr,step_E]
    have qp : 0 < q := by linarith
    have l : 0 ≤ p.E (loss G (price P x) q (riskAt G s P x)) := by
      apply p.pos
      intro u hu
      have m {v : Finset V} (hv : v ⊆ u) : riskAt G s P x v ≤ riskAt G s P x u := by
        apply min_le_min le_rfl
        apply sum_le_sum
        exact fun w _ => mul_le_mul_of_nonneg_left (book_mono w _ hv)
          (by unfold barrier; positivity)
      apply sum_nonneg
      exact fun i _ => add_nonneg (sub_nonneg.mpr (m (filter_subset _ _)))
        (mul_nonneg (rate_pos u qp (P.kpos x).le _) (sub_nonneg.mpr (m (filter_subset _ _))))
    linarith only [S.r,mul_nonneg hp l,mul_pos hd (exp_pos (-80*P.H))]

lemma averagedT (p : Law s) (h0 : 0 ≤ x) (hx : x ≤ finish P)
    (hl : exp (P.H-x-W P.h) ≤ q) :
    burn P x*q*p.E (T G) ≤ p.E (loss G (price P x) q (T G)) +
      3*q*N s^3*p.E (riskAt G s P x) := by
  have qp := (exp_pos _).trans_le hl
  have sp := P.cost_pos x
  have hk : 1 ≤ price P x*tolerance P x := by rw [price,one_div,inv_mul_cancel₀ sp.ne']
  have e : tolerance P x ≤ 1 := by
    have a : exp ((x-finish P)/2-2) ≤ 1/2 := by
      rw [← neg_neg ((x-finish P)/2-2),exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (numExp (by linarith))
    unfold tolerance; split
    · exact le_rfl
    unfold slopeT; linarith [P.invsmall]
  have nn : 0 ≤ N s := by unfold N; positivity
  have h := p.mono (F:=(burn P x*q) • T G)
    (H:=loss G (price P x) q (T G) + (3*q*N s^3) • riskAt G s P x) (by
    intro u hu
    change burn P x*q*T G u ≤ loss G (price P x) q (T G) u + 3*q*N s^3*riskAt G s P x u
    have tp : 0 ≤ T G u := tpos
    by_cases z : riskAt G s P x u < 1
    · have cap : Cap G u (barrier P x) := rooted hu (fun _ hw => risk_cap (exp_pos _) z hw)
      exact le_add_of_le_of_nonneg
        ((mul_le_mul_of_nonneg_right (P.burn_spec h0 hx hl) tp).trans
          (trates _ _ qp (P.kpos x).le sp.le hk cap))
        (mul_nonneg (by positivity) (risk_pos _ _ (exp_pos _) _))
    · have cap : Cap G u (N u) := fun i _ j _ _ => (c_le i j).trans (d_le i)
      have a := trates _ _ qp (P.kpos x).le sp.le hk cap
      have n0 : 0 ≤ loss G (price P x) q (T G) u := le_trans
        (mul_nonneg (le_trans (mul_nonneg (by linarith : 0 ≤ 2-2*tolerance P x) qp.le)
          (le_max_right _ _)) tp) a
      have b : T G u ≤ N s^3 := by
        calc
          _ ≤ ∑ _ ∈ u, N u ^ 2 := sum_le_sum fun i _ => r_le i
          _ = N u ^ 3 := by simp [N];ring
          _ ≤ N s ^ 3 := by unfold N; gcongr
      apply le_add_of_nonneg_of_le n0
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (P.burn_le x) qp.le) b tp
        (by positivity)).trans (le_mul_of_one_le_right (by positivity) (le_of_not_gt z)))
  simpa using h

lemma triangle_step (A : Frame G s P) (S : State G P x p) (h0 : 0 ≤ x) (hx : x ≤ finish P)
    (hl : exp (P.H-x-W P.h) ≤ q) (hd : 0 < d) (hs : d ≤ 1/8) :
    p.E (T G)-d/q*p.E (loss G (price P x) q (T G)) ≤
      N s*exp (2*P.H+envelope P (x+d)) := by
  have ns := A.ns
  have qp := (exp_pos _).trans_le hl
  have h := mul_le_mul_of_nonneg_left (averagedT (G:=G) p h0 hx hl) (show 0 ≤ d/q by positivity)
  rw [mul_add,show d/q*(burn P x*q*p.E (T G))=d*burn P x*p.E (T G) by field_simp,
    show d/q*(3*q*N s^3*p.E (riskAt G s P x))=d*(3*N s^3*p.E (riskAt G s P x)) by field_simp] at h
  have b : 3*N s^3*p.E (riskAt G s P x) ≤
      exp (-P.h)*(N s*exp (2*P.H+envelope P x)) := by
    have u := (mul_le_mul_of_nonneg_left S.r (show 0 ≤ 3*N s^3 by positivity))
    apply u.trans
    rw [show 3*N s^3*((1+x)*exp (-80*P.H))=
      N s*(3*(N s^2*(1+x)*exp (-80*P.H))) by ring,mul_left_comm (exp (-P.h))]
    apply mul_le_mul_of_nonneg_left _ ns.le
    have r : 1+x ≤ exp P.H := numExp (by linarith [hx.trans P.fh])
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ ns.le A.nu 2) r (by positivity) (by positivity))
      (exp_pos _).le) (by norm_num : (0:ℝ) ≤ 3))
    rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add]
    apply mulExp; apply numExp; norm_num; linarith [P.env_floor hx h0,P.big,P.span]
  have bu : 0 ≤ 1-d*burn P x := by linarith [mul_le_mul_of_nonneg_left (P.burn_le x) hd.le]
  have j := mul_le_mul_of_nonneg_left S.t bu
  have f := (P.env_step (x:=x) hd)
  have v := exp_inc (a:=2*P.H+envelope P x) (b:=2*P.H+envelope P (x+d))
  linarith only [h,j,mul_le_mul_of_nonneg_left b hd.le,
    mul_le_mul_of_nonneg_left f (show 0 ≤ N s*exp (2*P.H+envelope P x) by positivity),
    mul_le_mul_of_nonneg_left v ns.le,
    show 0 ≤ d*exp (-P.h)*(N s*exp (2*P.H+envelope P x)) by positivity]

end Discard.Hit
