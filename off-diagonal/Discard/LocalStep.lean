module

public import Discard.LocalState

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

variable {paid : ℝ}

lemma triangle (A : Input G s P) (S : Stage G P x p paid)
    (h0 : 0 ≤ x) (hx : x ≤ finish P) (hl : exp (P.H-x-W P.h) ≤ q)
    (hd : 0 < d) (hs : d ≤ 1/8) :
    p.E (T G)-d/q*p.E (loss G (price P x) q (T G)) ≤
      N s*exp (2*P.H+envelope P (x+d)) := by
  have ns := A.ns
  have qp := (exp_pos _).trans_le hl
  have sp := P.cost_pos x
  have hk : 1 ≤ price P x*tolerance P x := by rw [price,one_div,inv_mul_cancel₀ sp.ne']
  have h := S.ok (F:=(burn P x*q) • T G) (H:=loss G (price P x) q (T G))
    (fun u _ cap => (mul_le_mul_of_nonneg_right (P.burn_spec h0 hx hl) tpos).trans
      (trates _ _ qp (P.kpos x).le sp.le hk cap))
  rw [map_smul,smul_eq_mul] at h
  have l := mul_le_mul_of_nonneg_left h (show 0 ≤ d/q by positivity)
  rw [show d/q*(burn P x*q*p.E (T G))=d*burn P x*p.E (T G) by field_simp] at l
  have bu : 0 ≤ 1-d*burn P x := by linarith [mul_le_mul_of_nonneg_left (P.burn_le x) hd.le]
  have f := P.env_step (x:=x) hd
  have v := exp_inc (a:=2*P.H+envelope P x) (b:=2*P.H+envelope P (x+d))
  linarith only [l,mul_le_mul_of_nonneg_left S.t bu,
    mul_le_mul_of_nonneg_left f (show 0 ≤ N s*exp (2*P.H+envelope P x) by positivity),
    mul_le_mul_of_nonneg_left v ns.le,
    show 0 ≤ d*exp (-P.h)*(N s*exp (2*P.H+envelope P x)) by positivity]

/-- The quadratic loss from cleaning is at most twice the original order
times the order removed. Removed edges can only help. -/
lemma after_clean (l : Law s) (norm : l.E unit = 1)
    (h : N s^2*exp P.H*reserve P x ≤ exp P.H*(l.E N)^2-N s*l.E (M G)+2*N s*exp P.H*paid) :
    let v := clean G (barrier P x) l
    N s^2*exp P.H*reserve P x ≤ exp P.H*(v.E N)^2-N s*v.E (M G)+
      2*N s*exp P.H*(paid+(l.E N-v.E N)) := by
  intro v
  have up : l.E N ≤ N s := by
    have z := l.mono (F:=N) (H:=N s • unit) (fun u hu => by
      change N u ≤ N s * 1; rw [mul_one]; exact Nat.cast_le.mpr (card_le_card hu))
    rwa [map_smul,norm,smul_eq_mul,mul_one] at z
  have less : v.E N ≤ l.E N := clean_le G _ l (fun h => Nat.cast_le.mpr (card_le_card h))
  have edge : v.E (M G) ≤ l.E (M G) := clean_le G _ l (fun h => mmono h)
  have cost := mul_le_mul_of_nonneg_left
    (show 0 ≤ (l.E N-v.E N)*(2*N s-l.E N-v.E N) from
      mul_nonneg (by linarith) (by linarith)) (exp_pos P.H).le
  linarith only [cost,h,mul_le_mul_of_nonneg_left edge (show 0 ≤ N s by unfold N; positivity)]

lemma advance (A : Input G s P) (S : Stage G P x p paid) (h0 : 0 ≤ x)
    (hx : x+d ≤ finish P) (hd : 0 < d) (hs : d ≤ exp (-2*P.h-12))
    (hdr : d*P.power ≤ 1/2) (hc : d*(N s*(2+P.H*N s^2)) ≤ 1) :
    ∃ (p' : Law s) (c : ℝ), Stage G P (x+d) p' c := by
  let q := exp P.H*p.E N/N s
  have n := A.ns
  have eq : q*N s = exp P.H*p.E N := div_mul_cancel₀ _ n.ne'
  have hx' : x ≤ finish P := by linarith
  have strong := target_lower A S hx' eq
  have hl : exp (P.H-x-W P.h) ≤ q :=
    (exp_le_exp.mpr (by unfold W; linarith [P.gh])).trans strong
  have hq := (P.lower hx').trans hl
  have qp := (exp_pos _).trans_le hl
  have hk := (P.kpos x).le
  have hp : 0 ≤ d/q := by positivity
  have hcap : d/q*(q*(N s*(2+price P x*N s^2))) ≤ 1 := by
    rw [← mul_assoc,div_mul_cancel₀ _ qp.ne']
    exact le_trans (by gcongr; exact P.kh x) hc
  let l := p.step G hq hk hp hcap
  have hnorm : l.E unit = 1 := by unfold l; rw [step_unit,S.norm]
  have order : l.E N ≤ N s*exp (-(x+d)) := by
    unfold l; rw [step_E]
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
  have gain : l.E (α G) + (x+d)*(N s/exp P.H) ≤ α G s := by
    unfold l; rw [step_E]
    have a := mul_le_mul_of_nonneg_left
      (p.mono (F:=N) (H:=loss G (price P x) q (α G)) (fun u _ =>
        alphaMove G u _ (rate_pos u qp hk))) hp
    rw [show d/q*p.E N = d*(N s/exp P.H) by field_simp; linarith only [eq]] at a
    linarith only [S.a,a]
  let v := clean G (barrier P (x+d)) l
  have less : v.E N ≤ l.E N := clean_le G _ l (fun h => Nat.cast_le.mpr (card_le_card h))
  have spend : l.E (debt G P (x+d)) ≤ p.E (debt G P x) + d*dust P*M G s :=
    debt_avg A.margin A.roots S.ok h0 hd hdr strong hk hq hp hcap S.norm
  refine ⟨v,paid+(l.E N-v.E N),hnorm,less.trans order,?_,?_,?_,clean_supported _ _ _,
    add_nonneg S.nn (sub_nonneg.mpr less),?_⟩
  · exact (add_le_add (clean_le G _ l (fun h => monoA h)) le_rfl).trans gain
  · apply after_clean l hnorm
    unfold l
    rw [step_E,step_E]
    have nn := S.nn
    exact gap_step_debit (by positivity) n S.n S.m S.t h0 hx hd hs eq strong
  · apply (clean_le G _ l (fun h => t_sub h)).trans
    unfold l
    rw [step_E]
    exact triangle A S h0 hx' hl hd (P.tiny hs)
  · have b : l.E N-v.E N + v.E (debt G P (x+d)) ≤ l.E (debt G P (x+d)) :=
      clean_bill G P (x+d) l
    linarith only [b,spend,S.bill]

end Local
end Discard.Hit
