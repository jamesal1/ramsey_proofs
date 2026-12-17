module

public import Discard.TowerScale

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Factor
open Five Law
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}
variable {L e U x u b d q : ℝ} {r m : ℕ} {p : Law s} {F : Books V}

def cost (F : Books V) (L e : ℝ) (r : ℕ) (x : ℝ) :=
  (F.card:ℝ)*exp (-(e*L))^r*(1+2*x*r)

structure Frame (G : SimpleGraph V) (s : Finset V) (F : Books V) (m : ℕ) (L e b U : ℝ)
    (r : ℕ) : Prop where
  A : Params m L e U b r
  P : Family G s F m (exp L)
  ns : 1 ≤ N s
  size : N s ≤ exp (3*span m L)
  num : (F.card:ℝ) ≤ exp (10*budget m L)
  init : ∀ w ∈ F, N (w.2 ∩ s) ≤ exp (((w.1:ℝ)+1)*L+e*L)
  hd : M G s ≤ N s*U

structure Thin (G : SimpleGraph V) (s : Finset V) (F : Books V) (m : ℕ) (L e b U : ℝ)
    (r : ℕ) (x u : ℝ) (p : Law s) : Prop where
  n : p.E N = N s * exp (-u)
  a : p.E (α G) + (N s/U)*(1-e)*x ≤ α G s
  edges : ∀ θ : ℝ, 0 ≤ θ → θ ≤ e →
    p.E (M G) ≤ N s * U * exp (edgeExp b θ x u)
  time : u ≤ x + 3*e*(span m L)
  prob : p.E unit = 1
  bound : p.E (risk F r (bar m L e x)) ≤ cost F L e r x

variable (D : Frame G s F m L e b U r)
include D
lemma start_thin : Thin G s F m L e b U r 0 0 (start s) := by
  refine ⟨?_,?_,?_,by linarith [D.A.main.large],rfl,?_⟩
  · change N s = _; simp
  · change α G s + _ ≤ _; simp
  · intro θ _ _
    change M G s ≤ _
    simpa [edgeExp] using D.hd
  · have h := risk_init (r:=r) (s:=s) (F:=F) (bp (m:=m) (L:=L) (e:=e) (x:=0))
      (exp_pos (-(e*L))).le (fun w hw => (D.init w hw).trans (by
        unfold bar; rw [← exp_add,exp_le_exp]; unfold line; linarith only [le_max_left (((w.1:ℝ)+1)*L+2*e*L-(1-e)*0) (L+12*((w.1:ℝ)+1)*e*span m L)]))
    change risk F r (bar m L e 0) s ≤ _
    simpa [cost] using h

/-- The same risk budget pays for excess triangles during thinning and
for discarding the exceptional outcomes at restart. -/
lemma cheap (P : Thin G s F m L e b U r x u p) (hx : x ≤ finish m L e) (h0 : 0 ≤ x) :
    (N s)^3*p.E (risk F r (bar m L e x)) ≤ b^3 * p.E N ∧
    2*N s*p.E (risk F r (bar m L e x)) ≤ (50*err m e)*p.E N := by
  have S := D.A.main
  have ep := S.he
  have bpos := S.bp
  have np : 0 < N s := by linarith [D.ns]
  have hxl := D.A.xs hx
  have hl : 1 ≤ span m L := by linarith [D.A.lp,D.A.D]
  have hL : 0 ≤ span m L := by linarith
  have hu : u ≤ 2*span m L := by linarith [P.time,mul_le_mul_of_nonneg_right S.small hL]
  have hr : (r:ℝ) ≤ exp (span m L) := by
    have h : e*exp (e*L) ≤ exp (span m L) :=
      (mul_le_of_le_one_left (exp_pos _).le (by linarith [S.small])).trans
        (exp_le_exp.mpr (by linarith [D.A.el,mul_le_mul_of_nonneg_right S.small hL]))
    linarith [D.A.high,exp_pos (span m L)]
  have hh : 1+2*x*r ≤ exp (4*budget m L) := by
    apply le_trans _ (exp_le_exp.mpr (show 4*span m L ≤ 4*budget m L by linarith [D.A.W]))
    have he : 1 ≤ exp (2*span m L) := one_le_exp_iff.mpr (by linarith)
    have hg : 3 ≤ exp (2*span m L) := by linarith [add_one_le_exp (2*span m L)]
    have hh' : x*r ≤ exp (span m L)*exp (span m L) := mul_le_mul (by linarith [add_one_le_exp (span m L)]) hr
      (by positivity) (exp_pos _).le
    rw [← exp_add,← two_mul] at hh'
    rw [show 4*span m L=2*span m L+2*span m L by ring,exp_add]
    nlinarith
  have ha : exp (-(e*L))^r ≤ exp (-60*budget m L) := by
    rw [← exp_nat_mul,exp_le_exp]
    unfold budget span
    linarith only [mul_le_mul_of_nonneg_right D.A.low (show 0 ≤ L by linarith [D.A.lp])]
  have hb : p.E (risk F r (bar m L e x)) ≤ exp (-46*budget m L) := by
    apply P.bound.trans
    unfold cost
    apply le_trans (mul_le_mul (mul_le_mul D.num ha (by positivity) (exp_pos _).le)
      hh (by positivity) (by positivity))
    rw [← exp_add,← exp_add]; exact le_of_eq (by congr 1; ring)
  have hb' : (N s)^2*p.E (risk F r (bar m L e x)) ≤ b^3*exp (-u) := by
    apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ np.le D.size 2) (exp_pos _).le)
    rw [S.bdef,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
    norm_num
    linarith [D.A.W,S.ee,mul_le_mul_of_nonneg_right S.small hL]
  rw [P.n]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hb' np.le]
  · have he : 2*b^3 ≤ 50*err m e := by
      have h : b^3 ≤ b^1 := pow_le_pow_of_le_one bpos.le S.bu (by decide)
      rw [pow_one] at h
      linarith [S.be,D.A.ltE]
    have hp : 0 ≤ p.E (risk F r (bar m L e x)) :=
      p.pos _ (fun v _ => risk_pos _ _ bp _)
    have hc := mul_le_mul_of_nonneg_right (show 1 ≤ (N s)^2 by nlinarith [D.ns]) hp
    linarith only [mul_le_mul_of_nonneg_left hb' np.le,mul_le_mul_of_nonneg_left hc np.le,
      mul_le_mul_of_nonneg_right he (show 0 ≤ N s*exp (-u) by positivity)]

end Discard.Factor
