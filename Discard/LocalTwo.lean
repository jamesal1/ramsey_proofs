module

public import Discard.LocalBound

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 1600000

variable {V : Type} {G : SimpleGraph V} {s u w : Finset V}

/-- Four roots spanning exactly one edge suffice for the original
two-hit estimate. No separate triangle or order assumption is needed. -/
theorem local_two {t U : ℝ} (tu : 0 < t) (up : 0 < U)
    (h : 1 ≤ log U) (big : 5000 ≤ log (log U))
    (range₁ : 3*log t ≤ 2*log U) (range₂ : 12*log (log U) ≤ log t)
    (roots : LocalCap G s 2 t) (hd : M G s ≤ N s*U) (hc : Cap G s (U*log U/t)) :
    (log U-5*log (log U)-1010)*(N s/U) ≤ α G s := by
  let Y := log U
  let L := log t
  have yp : 0 < Y := by unfold Y; linarith
  have ns : 0 ≤ N s := by unfold N; positivity
  rcases ns.eq_or_lt with hz|n
  · rw [← hz,zero_div,mul_zero]; exact apos _ _
  let H := Y+1/Y
  have he : Y ≤ H := by unfold H; linarith [one_div_pos.mpr yp]
  have hp := yp.trans_le he
  have hi : H ≤ Y+1 := by unfold H; linarith [div_le_self zero_le_one h]
  have lo := log_le_log yp he
  have up' : log H ≤ log Y+1 := by
    rw [log_le_iff_le_exp hp,exp_add,exp_log yp]; nlinarith [add_one_le_exp (1:ℝ)]
  have big' : 5000 ≤ log H := big.trans lo
  have sl : 23*log H ≤ 2*L := by unfold L; unfold Y at up'; linarith
  let P := makePlan (H:=H) (L:=L) (u:=2*log H+4) big' hp sl
    (by unfold L; unfold Y at he; linarith) (by linarith) le_rfl (Or.inl rfl)
  have cap : Cap G s (exp (H+log H-L)) := by
    intro i hi j hj e
    apply (hc _ hi _ hj e).trans
    rw [show U*log U/t = exp (Y+log Y-L) by
      rw [exp_sub,exp_add,exp_log yp,show exp Y=U from exp_log up,
        show exp L=t from exp_log tu]]
    rw [exp_le_exp]; linarith
  have E : exp Y = U := exp_log up
  have A : Local.Input G s P := by
    refine ⟨n,?_,?_,cap,?_,?_⟩
    · change LocalCap G s 2 (exp L); rwa [show exp L=t from exp_log tu]
    · change (↑(2:ℕ):ℝ) ≤ H ∧ (2*log H+15)*(↑(2:ℕ):ℝ)+5*log H ≤ L ∧
        L+20 ≤ (↑(2:ℕ):ℝ)*(L-5*log H-log H/2-140)
      norm_num; refine ⟨?_,?_,?_⟩ <;> linarith [show 100*log H ≤ H from P.span]
    · apply hd.trans
      change _ ≤ N s * exp H * (1-exp (-log H-2))
      rw [mul_assoc,← E]
      exact mul_le_mul_of_nonneg_left (padding h) n.le
    · apply (initT G s cap).trans
      have bound := hd.trans (mul_le_mul_of_nonneg_left
        (show U ≤ exp H by rw [← E]; exact exp_le_exp.mpr he) n.le)
      apply (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans
      change _ ≤ N s * exp (2*H+log H-L)
      rw [mul_left_comm,← exp_add,show H+log H-L+H = 2*H+log H-L by ring]
  have z : (Y+1/Y-(2*log H+4+3*log H)-1000)*(N s/exp (Y+1/Y)) ≤ α G s := by
    rw [← sub_sub]; exact Local.run A
  have res := convert_bound n.le h (by linarith : 0 ≤ 2*log H+4+3*log H) z
  rw [exp_log up] at res
  apply le_trans _ res
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold Y at up'; linarith

end Discard.Hit
