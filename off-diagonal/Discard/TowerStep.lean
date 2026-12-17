module

public import Discard.TowerPath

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

/-- Specialize the density update to low-degree discards, keeping the
new risk estimate on the very same law as the selection reward. -/
lemma evolveThin (G : SimpleGraph V) (p : Law s) (P : Family G s F m (exp L))
    (W : ∀ j ≤ m-2, Window (exp L) q e (bar m L e x j) (bar m L e (x+d) j) (exp (-(e*L))) d r
      (bar m L e x (m-2)) (child (bar m L e x) j))
    (h1 : p.E unit = 1) (hcost : p.E (risk F r (bar m L e x)) ≤ cost F L e r x)
    (hq : 1 ≤ q) (hb : 0 < b) (hb' : b ≤ 1)
    (hqb : 1 ≤ b*q)
    (hm : p.E (M G) = q * p.E N) (hn : 0 < p.E N)
    (ht : p.E (T G) ≤ b^2 * (q * p.E (M G)))
    (hd : 0 < d) (hd' : 100*d ≤ b) (hdn : d * (N s * (2+0*N s^2)) ≤ 1) :
    ∃ (p' : Law s) (v : ℝ), 0 ≤ v ∧ v ≤ 1 ∧
      p'.E N = p.E N * exp (-v) ∧
      p'.E (α G) ≤ p.E (α G) - d/q*p.E N ∧
      p'.E unit = 1 ∧
      p'.E (risk F r (bar m L e (x+d))) ≤ cost F L e r (x+d) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        p'.E (M G) ≤ p.E (M G)*exp (-(2+θ)*v + (θ+θ^2+10*b)*d) := by
  let K : ℝ := 0
  have hk : 0 ≤ K := le_rfl
  have hkb : K*b ≤ 1 := by simp [K]
  have hq0 : 0 < q := by linarith
  have mp' : 0 < p.E (M G) := by rw [hm]; positivity
  let R := p.E (loss G K q N) / p.E (M G)
  obtain ⟨h0,hR,h2⟩ := controlM G p hq hk hb hb' hqb hkb hm ht hn
  obtain ⟨r,hr,hr',hrb,er⟩ := tick h0 hR hb hb' hd hd'
  have hc' : d/q*(q*(N s*(2+K*N s^2))) ≤ 1 := by
    rw [← mul_assoc, div_mul_cancel₀ _ hq0.ne']; exact hdn
  refine ⟨p.step G hq hk (show 0 ≤ d/q by positivity) hc', r, hr, hr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [step_E,er,hm]; field_simp
  · rw [step_E]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (p.mono (F:=N) (H:=loss G K q (α G)) (fun t _ => alphaMove G t _ (rate_pos t hq0 hk)))
      (by positivity)) _
  · rw [step_unit,h1]
  · apply (step_risk p P bp (exp_pos _).le hd W hq (by positivity) hc' h1).trans
    unfold cost at *
    linarith only [hcost]
  · intro θ hθ hθ'
    rw [step_E]
    have v := mul_le_mul_of_nonneg_left (h2 θ hθ hθ') (show 0 ≤ d/q by positivity)
    change d/q*(((2+θ)*R-(θ+θ^2+7*b))*(q*p.E (M G))) ≤ _ at v
    rw [show d/q*(((2+θ)*R-(θ+θ^2+7*b))*(q*p.E (M G))) =
        d*((2+θ)*R-(θ+θ^2+7*b))*p.E (M G) by field_simp] at v
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) mp'.le)
    have hj : (2+θ)*r ≤ (2+θ)*d*R + 3*b*d := by
      change r ≤ d*(R+b) at hrb
      linarith only [mul_le_mul_of_nonneg_left hrb (show 0 ≤ 2+θ by positivity),
        mul_le_mul_of_nonneg_right hθ' (show 0 ≤ b*d by positivity)]
    linarith only [v,mul_le_mul_of_nonneg_right hj mp'.le]

variable (D : Frame G s F m L e b U r)
include D

lemma thin_bounds (hyp : α G s < (N s/U)*(1-e)*goal (span m L) e)
    (P : Thin G s F m L e b U r x u p) (hx' : x ≤ finish m L e) (h0 : 0 ≤ x)
    (hm : p.E (M G) = q*p.E N) :
    1 ≤ q ∧ 1 ≤ b*q ∧ (1-e)*q ≤ U * exp (-u) ∧ exp (span m L-x-5*e*span m L) ≤ q := by
  have S := D.A.main
  have ns : 0 < N s := by linarith [D.ns]
  have hx := D.A.xle hx'
  have up := S.up
  have bp := S.bp
  have hn : 0 < p.E N := P.n.symm ▸ mul_pos ns (exp_pos _)
  have hu : u ≤ x+5*e*(span m L) := by linarith [P.time,S.large]
  have heu : 0 ≤ 1-e := by linarith [S.small]
  have ha : p.E (α G) ≤ α G s :=
    le_trans (le_add_of_nonneg_right (show 0 ≤ N s / U * (1-e)*x by positivity)) P.a
  have h := floorM S ns hyp P.n ha hx hu
  rw [hm] at h
  have hq := le_of_mul_le_mul_right h hn
  have hb := (S.qlarge hx hu).trans (mul_le_mul_of_nonneg_left hq bp.le)
  have hqp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hl : x ≤ span m L := by unfold goal at hx; linarith [S.large]
  refine ⟨by nlinarith [S.bu],hb, S.reward hl ?_, D.A.qlow P.time hq⟩
  · have a := P.edges 0 le_rfl S.he.le
    rw [hm,P.n] at a
    apply le_of_mul_le_mul_left _ ns
    linarith only [a]

lemma extendThin (hyp : α G s < (N s/U)*(1-e)*goal (span m L) e)
    (P : Thin G s F m L e b U r x u p) (hx : x+d ≤ finish m L e) (h0 : 0 ≤ x)
    (hd : 0 < d) (hd' : 100*d ≤ b) (hdn : d*(N s*(2+0*N s^2)) ≤ 1)
    (hdr : d*r ≤ 1/2) :
    ∃ u' p', Thin G s F m L e b U r (x+d) u' p' := by
  have S := D.A.main
  have ns : 0 < N s := by linarith [D.ns]
  have up := S.up
  have ep := S.he
  have hn : 0 < p.E N := P.n.symm ▸ mul_pos ns (exp_pos _)
  let q := p.E (M G)/p.E N
  have hm : p.E (M G) = q*p.E N := (div_mul_cancel₀ _ hn.ne').symm
  have hx' : x ≤ finish m L e := by linarith
  obtain ⟨hq,hqb,hrew,hlo⟩ := thin_bounds D hyp P hx' h0 hm
  have W := D.A.win hx' hlo hd hdr
  have ht : p.E (T G) ≤ b^2*(q*p.E (M G)) := by
    apply (controlledT (G:=G) (p:=p) (R:=risk F r (bar m L e x))
      (bp (m:=m) (L:=L) (e:=e) (x:=x) (m-2)) (fun _ _ => risk_pos _ _ bp _)
      (fun u hu h => D.P.cap u hu _ (fun _ hw => risk_cap bp h hw))).trans
    have hp : 0 ≤ p.E (M G) := by rw [hm]; exact mul_nonneg (by linarith) hn.le
    have a := mul_le_mul_of_nonneg_right (D.A.bar_small hx' hlo) hp
    have h := (cheap D P hx' h0).1
    have hN : p.E N ≤ q*p.E (M G) := by
      rw [hm]; nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ q*q by nlinarith) hn.le]
    have hbb : 2*b^3 ≤ b^2 := by
      linarith only [mul_le_mul_of_nonneg_right (show 2*b ≤ 1 by linarith [S.be,S.small]) (sq_nonneg b)]
    have bp := S.bp
    linarith only [a,h,mul_le_mul_of_nonneg_left hN (show 0 ≤ b^3 by positivity),
      mul_le_mul_of_nonneg_right hbb (mul_nonneg (show 0 ≤ q by linarith) hp)]
  obtain ⟨p',v,hv,hv1,hn',ha',hp',hc',hm'⟩ :=
    evolveThin G p D.P (fun j _ => W j) P.prob P.bound hq S.bp S.bu hqb hm hn ht hd hd' hdn
  have hn2 : p'.E N = N s * exp (-(u+v)) := by
    rw [hn',P.n,neg_add,exp_add,mul_assoc]
  have ha : p'.E (α G) + N s / U * (1-e) * (x+d) ≤ α G s := by
    have qp : 0 < q := by linarith
    have h : N s/U*(1-e)*d ≤ d/q * p.E N := by
      rw [P.n]
      field_simp
      nlinarith only [hrew]
    linarith only [P.a,ha',h]
  have hM : ∀ θ : ℝ, 0 ≤ θ → θ ≤ e →
      p'.E (M G) ≤ N s * U * exp (edgeExp b θ (x+d) (u+v)) := by
    intro θ ht0 hte
    apply (hm' θ ht0 (by linarith [S.small])).trans
    apply (mul_le_mul_of_nonneg_right (P.edges θ ht0 hte) (exp_pos _).le).trans
    rw [mul_assoc (N s*U), ← exp_add]
    exact le_of_eq (by congr 2; unfold edgeExp; ring)
  refine ⟨u+v,p',hn2,ha,hM,?_,hp',hc'⟩
  · have hu : u+v ≤ x+d+5*e*(span m L) := by linarith [P.time,S.large]
    have hm1 := floorM S ns hyp hn2 (show p'.E (α G) ≤ α G s from
      ha'.trans (le_trans (sub_le_self _ (mul_nonneg (div_nonneg hd.le (by linarith)) hn.le))
        (le_trans (le_add_of_nonneg_right
           (show 0 ≤ N s/U*(1-e)*x from mul_nonneg (mul_nonneg
             (by positivity) (by linarith [S.small])) h0)) P.a))) (D.A.xle hx) hu
    exact tighten S ns (by linarith [D.A.xs hx]) hn2 hm1 (hM e ep.le le_rfl)

end Discard.Factor
