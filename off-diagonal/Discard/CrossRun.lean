module

public import Discard.CrossGap

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

namespace Info
open Sample

variable {E : Type} [Fintype E] {x y : E → ℝ} {A : V → E → ℝ}
variable {u b D β γ B C d q : ℝ} {k : ℕ} {p : Law s}

namespace Data
variable {P : Data G s E} {z r : ℝ}


lemma next_gap (S : State P z r p) (hz : 0 ≤ z) (hd : 0 < d) (zx : z+d ≤ P.X)
    (ds : d ≤ 1/4) (mesh : d*P.X ≤ 1/1000) (eq : q*N s = P.F*p.E N)
    (qp : 0 < q) {l : Law s}
    (step : ∀ g, l.E g = p.E g - d/q*p.E (loss G 0 q g)) :
    P.F*(P.scaleN (z+d))^2*P.reserve (z+d) r ≤ P.F*(l.E N)^2 - N s*l.E (M G) := by
  have h := p.mono (F:=(2*q) • loss G 0 q N + (2*q) • M G)
    (H:=loss G 0 q (M G) + (2*q^2+3*q) • N + T G)
    (fun u _ => by simpa using boundM G u qp (le_refl 0) (le_refl (0:ℝ)) zero_le_one)
  simp only [map_add,map_smul,smul_eq_mul] at h
  rw [step,step]
  apply le_trans _ (drift_gap P.ns P.fp qp hd eq h)
  have b := bill S hz (by linarith) eq
  have v := slide_reserve S hz hd zx ds mesh
  have e : P.scaleN (z+d) = P.scaleN z * exp (-d) := by
    unfold scaleN; rw [neg_add,exp_add,mul_assoc]
  rw [e,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left b hd.le,
    mul_le_mul_of_nonneg_left v (mul_nonneg P.fp.le (sq_nonneg (P.scaleN z))),
    mul_le_mul_of_nonneg_left S.m (by linarith : 0 ≤ 1-2*d)]

lemma advance (S : State P z r p) (hz : 0 ≤ z) (hd : 0 < d) (zx : z+d ≤ P.X)
    (ds : d ≤ 1/4) (mesh : d*P.X ≤ 1/1000) (ms : d*(N s*2) ≤ 1)
    (xl : 1 ≤ P.X) : ∃ r' p', State P (z+d) r' p' := by
  let q := P.F*p.E N/N s
  have ns := P.ns
  have fp := P.fp
  have rp := P.rp
  have eq : q*N s = P.F*p.E N := div_mul_cancel₀ _ ns.ne'
  have zs : z ≤ P.X := by linarith
  have ql := (guard S hz zs eq).1
  have hq : 1 ≤ q := le_trans (by linarith : 1 ≤ 10000*P.X)
    (P.big.trans ((show P.F*exp (-P.X)*P.R ≤ P.F*exp (-z)*P.R by gcongr).trans ql))
  have qp : 0 < q := by linarith
  have hp : 0 ≤ d/q := by positivity
  have hc : d/q*(q*(N s*(2+(0:ℝ)*N s^2))) ≤ 1 := by
    rw [← mul_assoc,div_mul_cancel₀ _ qp.ne']; simpa using ms
  let l := p.step G hq (le_refl 0) hp hc
  have step (g) : l.E g = p.E g - d/q*p.E (loss G 0 q g) := step_E p G _ _ _ _ g
  let f := Safe P.A (P.B (z+d))
  let a := excess l f
  let m := trim l f
  have mm : l.E unit ≤ 1 := by unfold l; rw [step_unit]; exact S.norm
  have mp := excess_pos l f
  have n : l.E N ≤ P.scaleN (z+d) := by
    rw [step]
    have b := p.avg (F:=N) (H:=loss G 0 q N) (c:=q) (by
      intro u _
      change q*N u ≤ Move G u _ N
      rw [nMove,show q*N u=∑ _ ∈ u, q by simp [N,mul_comm]]
      refine sum_le_sum fun i _ => ?_
      simp only [rate,zero_div,zero_mul,add_zero]
      linarith [le_max_left (q-deg G u i) 0])
    have v := mul_le_mul_of_nonneg_left b hp
    rw [← mul_assoc,div_mul_cancel₀ _ qp.ne'] at v
    have hn := p.pos N (fun u _ => by unfold N; positivity)
    have e : P.scaleN (z+d) = P.scaleN z*exp (-d) := by
      unfold scaleN; rw [neg_add,exp_add,mul_assoc]
    rw [e]
    linarith only [v,mul_le_mul_of_nonneg_right S.n (exp_pos (-d)).le,
      mul_le_mul_of_nonneg_left (add_one_le_exp (-d)) hn]
  refine ⟨r+a,m,(remove (fun _ _ => zero_le_one)).trans mm,trimmed l f,
    add_nonneg S.rn mp,clean_budget (by linarith) zx
      (advance_budget hz hd zx (by linarith) ql S.norm S.safe S.budget step hq ms),
    (remove (fun _ _ => by unfold N; positivity)).trans n,?_,?_⟩
  · have h : m.E (α G) ≤ l.E (α G) := remove fun w _ => apos G w
    rw [step] at h
    have b := mul_le_mul_of_nonneg_left
      (p.mono (F:=N) (H:=loss G 0 q (α G)) (fun u _ =>
        alphaMove G u _ (rate_pos u qp (le_refl 0)))) hp
    rw [show d/q*p.E N = d*(N s/P.F) by field_simp; linarith only [eq]] at b
    linarith only [h,b,S.a]
  · have h : m.E (M G) ≤ l.E (M G) := remove fun _ _ => sum_nonneg fun _ _ => dp _
    have g := next_gap S hz hd zx ds mesh eq qp step
    have cost := order_cost S.safe hz zs step hq hd ms f
    have upper : 4*N s*exp (-z) ≤ 8*P.scaleN (z+d) := by
      unfold scaleN; rw [neg_add,exp_add]
      linarith only [mul_le_mul_of_nonneg_left
        (show 1/2 ≤ exp (-d) by linarith [add_one_le_exp (-d)]) (mul_pos ns (exp_pos (-z))).le]
    have loss : l.E N - m.E N ≤ 8*P.scaleN (z+d)*a :=
      cost.trans (mul_le_mul_of_nonneg_right upper mp)
    have b : (l.E N)^2 - (m.E N)^2 ≤ 16*(P.scaleN (z+d))^2*a := by
      have e := mul_le_mul_of_nonneg_left loss (P.scaled (z+d)).le
      have e' : m.E N ≤ l.E N := remove fun _ _ => by unfold N; positivity
      linarith only [e,mul_nonneg (sub_nonneg.mpr e')
        (sub_nonneg.mpr (show l.E N+m.E N ≤ 2*P.scaleN (z+d) by linarith))]
    unfold reserve at g ⊢
    linarith only [g,mul_le_mul_of_nonneg_left b fp.le,mul_le_mul_of_nonneg_left h ns.le]

theorem run (P : Data G s E) (xl : 1 ≤ P.X) : P.X*(N s/P.F) ≤ α G s := by
  have xp := P.xp
  have ns := P.ns
  have fp := P.fp
  have start0 : State P 0 0 (start s) := by
    refine ⟨le_rfl,?_,le_rfl,?_,?_,?_,?_⟩
    · intro g h a
      exact a s Subset.rfl fun e => (P.top e).trans (by linarith [(P.scale 0 le_rfl xp.le).1])
    · intro Y hy
      change P.value 0 s (Y s)+_ ≤ _
      simpa using P.initial (hy _ Subset.rfl)
    · change N s ≤ _; simp [scaleN]
    · change α G s+_ ≤ _; simp
    · change P.F*(P.scaleN 0)^2*P.reserve 0 0 ≤ P.F*N s^2-N s*M G s
      simp only [scaleN,neg_zero,exp_zero,mul_one,reserve,zero_mul,sub_zero,mul_zero]
      linarith only [mul_le_mul_of_nonneg_left P.init ns.le,
        mul_nonneg (mul_nonneg fp.le (sq_nonneg (N s))) P.rp.le]
  obtain ⟨m,hm⟩ := exists_nat_gt (max (4*P.X)
    (max (1000*P.X^2) (P.X*(N s*2))))
  have a := (le_max_left _ _).trans hm.le
  have b := (le_max_right _ _).trans hm.le
  have mp : 0 < (m:ℝ) := by linarith
  let d := P.X/m
  have hd : 0 < d := by unfold d; positivity
  have ds : d ≤ 1/4 := by unfold d; field_simp; linarith
  have mesh : d*P.X ≤ 1/1000 := by unfold d; field_simp; linarith [max_le_iff.mp b |>.1]
  have ms : d*(N s*2) ≤ 1 := by unfold d; field_simp; linarith [max_le_iff.mp b |>.2]
  have endpt : (m:ℝ)*d=P.X := mul_div_cancel₀ _ mp.ne'
  have iter (i : ℕ) (hi : i ≤ m) : ∃ r p, State P (i*d) r p := by
    induction i with
    | zero => simpa using (show ∃ r p, State P 0 r p from ⟨0,start s,start0⟩)
    | succ i ih =>
      obtain ⟨r,p,S⟩ := ih (by omega)
      have e : ((i:ℝ)+1)*d ≤ P.X := by
        rw [← endpt]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd.le
      push_cast; rw [add_mul,one_mul]
      exact advance S (by positivity) hd (by linarith) ds mesh ms xl
  obtain ⟨r,p,S⟩ := iter m le_rfl
  rw [endpt] at S
  linarith only [S.a,p.pos (α G) (fun w _ => apos G w)]

end Data
end Info
end Discard.Hit
