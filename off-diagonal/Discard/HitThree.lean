module

public import Discard.HitBase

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

theorem three {L : ℝ} (hl : 4 ≤ L) (hc : Cap G s 0) (hu : M G s ≤ N s * exp L) :
    (L-4)*(N s/exp L) ≤ α G s := by
  have ns : 0 ≤ N s := by unfold N; positivity
  rcases ns.eq_or_lt with h|np
  · rw [← h, zero_div,mul_zero]; exact apos _ _
  have lp : 0 < L := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (L*(L+N s))
  have kp : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let d := L/k
  have dp : 0 < d := div_pos lp kp
  have eq : k*d=L := mul_div_cancel₀ _ kp.ne'
  have h : d*(L+N s) ≤ 1 := by
    unfold d; rw [div_mul_eq_mul_div,div_le_iff₀ kp,one_mul]; exact hk.le
  have dd : d ≤ 1/4 := by nlinarith
  let R := N s/exp L
  have rp : 0 < R := by unfold R; positivity
  let f := fun x : ℝ => x*(1-d)-3*exp (x-L)
  let ok := fun (x : ℝ) (p : Law s) =>
    p.E N=N s*exp (-x) ∧ p.E (M G) ≤ p.E N*(exp (L-x)+2) ∧
    p.E (α G)+f x*R ≤ α G s
  have steps (j : ℕ) : ∃ p : Law s, ok (j*d) p := by
    induction j with
    | zero =>
      refine ⟨start s,?_⟩
      change N s = _ ∧ M G s ≤ N s*_ ∧ α G s+_ ≤ α G s
      simp only [Nat.cast_zero,zero_mul,neg_zero,exp_zero,mul_one,sub_zero,f]
      exact ⟨trivial,by linarith,by linarith [mul_pos (exp_pos (0-L)) rp]⟩
    | succ j ih =>
      obtain ⟨p,hN,hM,hA⟩ := ih
      let x := (j:ℝ)*d
      have pn : 0 < p.E N := by rw [hN]; positivity
      let a := p.E (M G)/p.E N
      have ae : p.E (M G) = a*p.E N := (div_mul_cancel₀ _ pn.ne').symm
      have ap : 0 ≤ a := div_nonneg (p.pos _ (fun _ _ => mp)) pn.le
      have au : a ≤ exp (L-x)+2 := by
        apply le_of_mul_le_mul_right _ pn; rw [← ae,mul_comm]; exact hM
      let δ := 1-exp (-d)
      have dl : 0 ≤ δ := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr dp.le))
      have du : δ ≤ d := by unfold δ; linarith [add_one_le_exp (-d)]
      obtain ⟨p',e1,e2,e3⟩ := raw_update G p hc ap ae dl
        (show δ*N s ≤ 1 by nlinarith)
      rw [Nat.cast_succ,add_mul,one_mul]
      refine ⟨p',?_,?_,?_⟩
      · rw [e1,hN,neg_add,exp_add]
        unfold δ; ring
      · apply e2.trans
        rw [e1,show exp (L-(x+d))=exp (L-x)*(1-δ) by
          unfold δ; rw [sub_sub_cancel,← exp_add]; congr 1;ring]
        have t := mul_le_mul_of_nonneg_left hM (show 0 ≤ 1-2*δ by linarith)
        change (1-2*δ)*p.E (M G) ≤ (1-2*δ)*(p.E N*(exp (L-x)+2)) at t
        linarith only [t,show 0 ≤ δ^2*p.E N*exp (L-x) by positivity]
      · have u := mul_le_mul_of_nonneg_right (earn ap au dp dd) rp.le
        have v : exp (L-x)*R=p.E N := by
          rw [hN]; unfold R; rw [sub_eq_add_neg L,exp_add]; unfold x; field_simp
        rw [mul_assoc _ (exp (L-x)),v] at u
        change _ + f (x+d)*R ≤ α G s
        change p.E (α G)+f x*R ≤ α G s at hA
        unfold f at *
        unfold δ at e3
        linarith only [u,hA,e3]
  obtain ⟨p,_,_,hA⟩ := steps k
  rw [eq] at hA
  change (L-4)*R ≤ _
  apply le_trans _ (le_trans (le_add_of_nonneg_left (p.pos (α G) fun u _ => apos G u)) hA)
  apply mul_le_mul_of_nonneg_right _ rp.le
  unfold f; rw [sub_self,exp_zero]; nlinarith

end Discard.Hit
