module

public import Discard.CrossClean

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


def reserve (P : Data G s E) (z r : ℝ) := 3*P.R-z*(P.R/P.X)-16*r
def scaleN (_P : Data G s E) (z : ℝ) := N s * exp (-z)

structure State (P : Data G s E) (z r : ℝ) (p : Law s) : Prop where
  norm : p.E unit ≤ 1
  safe : Supported p (Safe P.A (P.B z))
  rn : 0 ≤ r
  budget : Budget P z r p
  n : p.E N ≤ P.scaleN z
  a : p.E (α G) + z*(N s/P.F) ≤ α G s
  m : P.F*(P.scaleN z)^2*P.reserve z r ≤ P.F*(p.E N)^2 - N s*p.E (M G)

lemma scaled (P : Data G s E) (z : ℝ) : 0 < P.scaleN z := mul_pos P.ns (exp_pos _)

lemma room (S : State P z r p) (hz : 0 ≤ z) (zx : z ≤ P.X) :
    P.R ≤ P.reserve z r ∧ P.reserve z r ≤ 3*P.R := by
  have b := small hz zx S.norm S.budget
  have l := mul_le_mul_of_nonneg_right zx (div_nonneg P.rp.le P.xp.le)
  rw [mul_div_cancel₀ _ P.xp.ne'] at l
  unfold reserve
  constructor <;> linarith only [b,l,S.rn,P.rp,mul_nonneg hz (div_nonneg P.rp.le P.xp.le)]

lemma guard (S : State P z r p) (hz : 0 ≤ z) (zx : z ≤ P.X)
    (eq : q*N s = P.F*p.E N) : P.F*exp (-z)*P.R ≤ q ∧
      N s*p.E (M G) ≤ P.F*(P.scaleN z)^2 := by
  have a := P.scaled z
  have fp := P.fp
  have ns := P.ns
  have rp := P.rp
  have nn := p.pos N fun w _ => by unfold N; positivity
  have mm := mul_nonneg ns.le (p.pos (M G) fun w _ => sum_nonneg fun _ _ => dp _)
  have h := (mul_le_mul_of_nonneg_left (room S hz zx).1
    (show 0 ≤ P.F*(P.scaleN z)^2 by positivity)).trans S.m
  have lo : P.scaleN z * P.R ≤ p.E N := by
    apply le_of_sq_le_sq _ nn
    rw [mul_pow]
    apply le_of_mul_le_mul_left _ fp
    linarith only [h,mm,mul_le_mul_of_nonneg_left (show P.R^2 ≤ P.R by nlinarith [P.r1])
      (show 0 ≤ P.F*(P.scaleN z)^2 by positivity)]
  constructor
  · apply le_of_mul_le_mul_right _ ns
    rw [eq]; unfold scaleN at lo
    linarith only [mul_le_mul_of_nonneg_left lo fp.le]
  · linarith only [h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn S.n 2) fp.le,
      mul_nonneg (mul_nonneg fp.le (sq_nonneg (P.scaleN z))) rp.le]

lemma bill (S : State P z r p) (hz : 0 ≤ z) (zx : z ≤ P.X)
    (eq : q*N s = P.F*p.E N) :
    N s*(3*p.E N+p.E (T G)/q) ≤ P.F*(P.scaleN z)^2*(P.R/(1000*P.X)) := by
  obtain ⟨ql,mu⟩ := guard S hz zx eq
  have fp := P.fp
  have ns := P.ns
  have rp := P.rp
  have xp := P.xp
  have a := P.scaled z
  have qp : 0 < q := lt_of_lt_of_le (by positivity) ql
  have big : 10000*P.X ≤ P.F*exp (-z)*P.R :=
    P.big.trans (by gcongr)
  have l : N s*p.E N ≤ P.F*(P.scaleN z)^2*(P.R/(10000*P.X)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left S.n ns.le) (by positivity))
    have b := mul_le_mul_of_nonneg_left big (mul_pos ns a).le
    unfold scaleN at *
    linarith only [b]
  -- Cancel the selection rate against the expected edge count.
  have c := S.safe (T G) ((P.F*exp (-z)*(P.R/(2000*P.X))) • M G)
    (fun w hw sw => P.edge z hz zx w hw sw)
  rw [map_smul,smul_eq_mul] at c
  have mq : p.E (M G) ≤ q * p.E N := by
    apply le_of_mul_le_mul_left _ ns
    rw [← mul_assoc,mul_comm (N s) q,eq]
    have b := mul_le_mul_of_nonneg_left (room S hz zx).1
      (show 0 ≤ P.F*(P.scaleN z)^2 by positivity)
    linarith only [S.m,b,show 0 ≤ P.F*(P.scaleN z)^2*P.R by positivity]
  have ct : p.E (T G)/q ≤ P.F*exp (-z)*(P.R/(2000*P.X))*p.E N := by
    rw [div_le_iff₀ qp]
    apply c.trans
    rw [mul_assoc _ (p.E N),mul_comm (p.E N)]
    exact mul_le_mul_of_nonneg_left mq (by positivity)
  have h := mul_le_mul_of_nonneg_left
    (ct.trans (mul_le_mul_of_nonneg_left S.n (by positivity))) ns.le
  have eqs : N s * (P.F*exp (-z)*(P.R/(2000*P.X))*P.scaleN z) =
      5*(P.F*(P.scaleN z)^2*(P.R/(10000*P.X))) := by unfold scaleN; ring
  rw [eqs] at h
  rw [show P.R/(1000*P.X)=10*(P.R/(10000*P.X)) by ring]
  linarith only [l,h,show 0 ≤ P.F*(P.scaleN z)^2*(P.R/(10000*P.X)) by positivity]

lemma slide_reserve (S : State P z r p) (hz : 0 ≤ z) (hd : 0 < d) (zx : z+d ≤ P.X)
    (ds : d ≤ 1/4) (mesh : d*P.X ≤ 1/1000) :
    exp (-d)^2*P.reserve (z+d) r ≤
      (1-2*d)*P.reserve z r - d*(P.R/(1000*P.X)) := by
  have xp := P.xp
  have rp := P.rp
  have u : exp (-d)^2 ≤ 1-2*d+4*d^2 := by
    rw [sq,← exp_add,show -d + -d = -(2*d) by ring]
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*d)) (exp_pos (-(2*d))).le
    rw [← exp_add,add_neg_cancel,exp_zero] at h
    apply le_of_mul_le_mul_left _ (show 0 < 2*d+1 by positivity)
    linarith only [h,show 0 ≤ d^3 by positivity]
  have e : P.reserve (z+d) r = P.reserve z r - d*(P.R/P.X) := by unfold reserve; ring
  have l : 1/2 ≤ exp (-d)^2 := by
    rw [sq,← exp_add]; linarith [add_one_le_exp (-d+-d)]
  have b := room S hz (by linarith)
  have sm : 1000*d*P.R ≤ P.R/P.X := by
    rw [le_div_iff₀ xp]; linarith only [mul_le_mul_of_nonneg_right mesh rp.le]
  rw [e,show P.R/(1000*P.X) = (P.R/P.X)/1000 by ring]
  linarith only [mul_le_mul_of_nonneg_right u (rp.le.trans b.1),
    mul_le_mul_of_nonneg_left b.2 (sq_nonneg d),mul_le_mul_of_nonneg_left sm hd.le,
    mul_le_mul_of_nonneg_right l (show 0 ≤ d*(P.R/P.X) by positivity),
    show 0 ≤ d*(P.R/P.X) by positivity]

end Data
end Info
end Discard.Hit
