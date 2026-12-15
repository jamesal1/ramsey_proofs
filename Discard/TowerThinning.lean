module

public import Discard.TowerStep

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
variable {L e U b : ℝ} {r m : ℕ} {F : Books V}

lemma combined (A : Params m L e U b r) :
    span m L*(1-2000*err m e) ≤ (1-e)*finish m L e +
    (1-100*err m e)*(1-e)*(gain (50*err m e)*tailL m L e) := by
  have he := A.main.he
  have hs := A.small
  have hl : 0 < L := by linarith [A.lp]
  have hz := he.trans_le A.ltE
  have hg : 1-2050*err m e ≤ gain (50*err m e) := by linarith only [gain_lower (c:=50*err m e)]
  have h1 : 1-101*err m e ≤ (1-100*err m e)*(1-e) := by nlinarith [A.ltE]
  have h2 : 1-2151*err m e ≤ (1-100*err m e)*(1-e)*gain (50*err m e) := by
    apply le_trans _ (mul_le_mul h1 hg (by linarith) (by linarith))
    nlinarith [sq_nonneg (err m e)]
  have h3 : (1-2151*err m e)*(2*L) ≤ (1-100*err m e)*(1-e)*(gain (50*err m e)*tailL m L e) := by
    rw [← mul_assoc _ (gain _) (tailL _ _ _)]
    exact mul_le_mul h2 (by unfold tailL; nlinarith) (by positivity) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left (A.xs (x:=finish m L e) le_rfl) he.le
  have h5 := mul_le_mul_of_nonneg_left A.D hz.le
  have h6 : e*budget m L = err m e*L := by unfold budget span err;ring
  unfold finish at h4 ⊢
  linarith only [h3,h4,h5,h6,A.ge,show 0 < err m e * L by positivity]

/-- First use low-degree discards to thin the monitored sets, then restart
the independence estimate on each remaining induced graph. -/
theorem thinning (D : Frame G s F m L e b U r) :
    N s/U * (span m L*(1-2000*err m e)) ≤ α G s := by
  have S := D.A.main
  have ns : 0 < N s := by linarith [D.ns]
  have ep := S.he
  have up := S.up
  have bpos := S.bp
  have hl : 0 < L := by linarith [D.A.lp]
  have gp : 0 < finish m L e := D.A.fp
  by_contra! bad
  have hyp : α G s < N s/U*(1-e)*goal (span m L) e := by
    apply bad.trans_le
    rw [mul_assoc (N s/U)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp : 0 < span m L := by linarith [S.lp]
    have hh := mul_le_mul_of_nonneg_right (gain_lower (c:=e)) hp.le
    unfold goal
    unfold gain at hh
    linarith only [hh,mul_le_mul_of_nonneg_right D.A.ltE hp.le,show 0 < e*span m L by positivity]
  let C := N s*(2+0*N s^2)
  obtain ⟨steps,hm⟩ := exists_nat_gt (max (100*finish m L e/b) (max (finish m L e*C) (2*finish m L e*r)))
  have h1 := (le_max_left _ _).trans hm.le
  have h23 := (le_max_right _ _).trans hm.le
  have h2 := (le_max_left _ _).trans h23
  have h3 := (le_max_right _ _).trans h23
  have hm0 : 0 < (steps:ℝ) := lt_of_lt_of_le (by positivity : 0 < 100*finish m L e/b) h1
  let d := finish m L e / steps
  have heq : steps*d = finish m L e := mul_div_cancel₀ _ hm0.ne'
  have hd0 : 0 < d := by unfold d; positivity
  have hsmall : 100*d ≤ b := by
    unfold d; rw [← mul_div_assoc,div_le_iff₀ hm0,mul_comm b]
    exact (div_le_iff₀ bpos).mp h1
  have hcap : d*C ≤ 1 := by
    unfold d; rw [div_mul_eq_mul_div, div_le_iff₀ hm0,one_mul]; exact h2
  have hdr : d*r ≤ 1/2 := by
    unfold d; rw [div_mul_eq_mul_div, div_le_iff₀ hm0]; linarith only [h3]
  have all : ∀ j : ℕ, j ≤ steps → ∃ u p, Thin G s F m L e b U r (j*d) u p := by
    intro j
    induction j with
    | zero =>
      intro; rw [Nat.cast_zero,zero_mul]; exact ⟨_,_,start_thin D⟩
    | succ j ih =>
      intro hj
      obtain ⟨u,p,hp⟩ := ih (by omega)
      rw [Nat.cast_succ,add_mul,one_mul]
      apply extendThin D hyp hp _ (by positivity) hd0 hsmall hcap hdr
      rw [← heq]
      have hl : (j:ℝ)+1 ≤ steps := by exact_mod_cast hj
      nlinarith
  obtain ⟨u,p,hp⟩ := all steps le_rfl

  rw [heq] at hp
  have hn : 0 < p.E N := hp.n.symm ▸ mul_pos ns (exp_pos _)
  let q := p.E (M G)/p.E N
  have hm : p.E (M G) = q*p.E N := (div_mul_cancel₀ _ hn.ne').symm
  obtain ⟨hq,_,hrew,hlo⟩ := thin_bounds D hyp hp le_rfl gp.le hm
  have qp : 0 < q := by linarith
  obtain ⟨St,Hc⟩ := D.A.tail hlo
  have H := controlledRestart (G:=G) (R:=risk F r (bar m L e (finish m L e)))
    (bp (m:=m) (L:=L) (e:=e) (x:=finish m L e) (m-2)) (fun _ _ => risk_pos _ _ bp _)
    (fun u hu h => D.P.cap u hu _ (fun _ hw => risk_cap bp h hw)) qp hm St Hc
    (cheap D hp le_rfl gp.le).2
  have HN : N s/U*(1-e) ≤ p.E N/q := by
    rw [hp.n]
    field_simp
    linarith only [hrew]
  have g := gain_pos St.small
  have htl : 0 < tailL m L e := by linarith [St.lp]
  have H' := mul_le_mul_of_nonneg_left HN
    (show 0 ≤ (1-100*err m e)*(gain (50*err m e)*tailL m L e) from
      mul_nonneg (by linarith [D.A.small]) (by positivity))
  have HH := mul_le_mul_of_nonneg_left (combined D.A) (show 0 ≤ N s/U by positivity)
  rw [mul_div_assoc] at H
  linarith only [H,H',HH,bad,hp.a]

end Discard.Factor
