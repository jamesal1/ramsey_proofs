module

public import Discard.HitIndependence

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

variable {Y L : ℝ}

/-- A common statement for rows where the cap is static (a = 0) and
for moving caps (a = 2). -/
theorem estimate {a : ℝ} (hY : 1 ≤ Y) (hbig : 5000 ≤ log Y)
    (hL : 12*log Y ≤ L) (hy : 3*L ≤ 2*Y)
    (mode : a=2 ∨ (a=0 ∧ Y+log Y ≤ 2*L+2))
    (ha : α G s ≤ exp L) (hd : M G s ≤ N s*exp Y)
    (hc : Cap G s (exp (Y+log Y-L))) :
    (Y-(a+3)*log Y-1010)*(N s/exp Y) ≤ α G s := by
  have yp : 0 < Y := by linarith
  have ns : 0 ≤ N s := by unfold N; positivity
  rcases ns.eq_or_lt with h|n
  · rw [← h,zero_div,mul_zero]; exact apos _ _
  let H := Y+1/Y
  have iy := one_div_pos.mpr yp
  have he : Y ≤ H := by unfold H; linarith
  have hp := yp.trans_le he
  have hi : H ≤ Y+1 := by unfold H; linarith [div_le_self zero_le_one hY]
  have lo := log_le_log yp he
  have up : log H ≤ log Y+1 := by
    rw [log_le_iff_le_exp hp,exp_add,exp_log yp]; nlinarith [add_one_le_exp (1:ℝ)]
  have big : 5000 ≤ log H := hbig.trans lo
  have h1 : 0 ≤ a := by rcases mode with h|⟨h,_⟩ <;> linarith
  have h2 : a ≤ 2 := by rcases mode with h|⟨h,_⟩ <;> linarith
  let P := makePlan (H:=H) (L:=L) (u:=a*log H+4) big hp (by linarith) (by linarith)
    (by nlinarith) (by nlinarith) (by
      rcases mode with h|⟨h,b⟩
      · left; rw [h]
      · right; rw [h]; linarith)
  have A : Frame G s P := by
    refine ⟨n,order n hY (by linarith) hd ha,fun _ => ha,?_,?_⟩
    · intro i h j k he'
      apply (hc i h j k he').trans
      change exp _ ≤ exp (H+log H-L)
      rw [exp_le_exp]; linarith
    · apply hd.trans
      simpa only [P,makePlan,H,mul_assoc] using mul_le_mul_of_nonneg_left (padding hY) ns
  have hh : (H-(a*log H+4+3*log H)-1000)*(N s/exp H) ≤ α G s := by
    simpa only [finish,P,makePlan,sub_sub] using run A
  apply le_trans _ (convert_bound ns hY (by nlinarith : 0 ≤ a*log H+4+3*log H) hh)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith

/-- Quantitative two-hit independence bound, with real t. The average
degree hypothesis is multiplied through by order to include the empty graph. -/
theorem independence {t U : ℝ} (tu : 0 < t) (up : 0 < U)
    (h : 1 ≤ log U) (big : 5000 ≤ log (log U))
    (range₁ : 3*log t ≤ 2*log U) (range₂ : 12*log (log U) ≤ log t)
    (ha : α G s ≤ t) (hd : M G s ≤ N s*U) (hc : Cap G s (U*log U/t)) :
    (log U-5*log (log U)-1010)*(N s/U) ≤ α G s := by
  have hp : 0 < log U := by linarith
  have eq : exp (log U+log (log U)-log t) = U*log U/t := by
    rw [exp_sub,exp_add,exp_log up,exp_log hp,exp_log tu]
  simpa only [exp_log up,show (2:ℝ)+3=5 by norm_num] using
    estimate (Y:=log U) (L:=log t) (a:=2) h big range₂ range₁ (Or.inl rfl)
      (G:=G) (s:=s) (by rwa [exp_log tu]) (by rwa [exp_log up]) (by rwa [eq])

/-- In this size range the independence cap can be removed. -/
theorem codegree_independence {d : ℝ} (dp : 0 < d) (h : 1 ≤ log d)
    (big : 5000 ≤ log (log d)) (hd : M G s ≤ N s*d)
    (small : d*(log d)^11 ≤ N s)
    (large : N s*log d ≤ exp ((5/3)*log d)) (hc : Cap G s (d^2/N s)) :
    (log d-5*log (log d)-1010)*(N s/d) ≤ α G s := by
  have lp : 0 < log d := by linarith
  have n := lt_of_lt_of_le (by positivity : 0 < d*(log d)^11) small
  let t := N s*log d/d
  have tp : 0 < t := by unfold t; positivity
  by_cases ha : α G s ≤ t
  · apply independence tp dp h big _ _ ha hd
    · rwa [show d*log d/t = d^2/N s by unfold t; field_simp]
    · have h' : log t ≤ 2/3*log d := by
        rw [log_le_iff_le_exp tp]
        unfold t
        rw [div_le_iff₀ dp]
        apply large.trans
        conv_rhs => rhs; rw [← exp_log dp]
        rw [← exp_add,exp_le_exp]; linarith
      linarith
    · rw [le_log_iff_exp_le tp]
      rw [show (12:ℝ)=(↑(12:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log lp]
      unfold t; rw [le_div_iff₀ dp]
      linarith only [mul_le_mul_of_nonneg_right small lp.le]
  · apply le_trans _ (le_of_not_ge ha)
    unfold t
    rw [show N s*log d/d = log d*(N s/d) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity); linarith

end Discard.Hit
