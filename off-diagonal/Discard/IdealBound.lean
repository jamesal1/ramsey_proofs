module

public import Discard.IdealRows

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
open Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H B Y : ℝ}

/-- A uniform comparison with the ideal recurrence. The constant term
is paid once. The per-row charge is quadratic in the height. -/
def idealLoss (t m : ℕ) : ℝ :=
  102400*log t + m*(1280000*(2*((m:ℝ)+102401)*log t)^2/t)

lemma ideal_bound {t m : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (2*((m:ℝ)+102401))^2*(log t)^5*log (log t) ≤ exp (-100)*t) :
    Bound (m+2) t (exp (ideal (log t) m + idealLoss t m)) := by
  let L := log (t:ℝ)
  let Y := 2*((m:ℝ)+102401)*L
  have A : Large t L := big_input ht
  have lp := A.lp
  have tp := A.tp
  have ll : 0 < log L := by linarith [A.big]
  have yp : 0 < Y := by unfold Y; positivity
  have room : Y^2*L^3*log L ≤ exp (-100)*exp L := by
    rw [A.eq]
    unfold Y
    change (2*((m:ℝ)+102401))^2*L^5*log L ≤ exp (-100)*t at hm
    linarith only [hm]
  have W : Info.Half.Window t L Y := ⟨A,by unfold Y; nlinarith [Nat.cast_nonneg (α:=ℝ) m],room⟩
  have weak := W.weak
  rw [A.eq] at weak
  let η := 1280000*Y^2/t
  have ep : 0 ≤ η := by unfold η; positivity
  have cut : η ≤ 1 := by
    apply (div_le_one tp).mpr
    linarith only [weak,sq_nonneg Y,mul_le_mul_of_nonneg_left
      (one_le_pow₀ A.pos (n:=2)) (sq_nonneg Y)]
  have hi : ((m:ℝ)+1)*L+pad (102400*L) η m ≤ Y := by
    unfold pad Y
    nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) m) cut,A.pos,
      Nat.cast_nonneg (α:=ℝ) m]
  have p : 0 ≤ ((m:ℝ)+1)*L+pad (102400*L) η m := by unfold pad; positivity
  have S : Allowance t m L (102400*L) η := by
    refine ⟨A,le_rfl,le_trans ?_ room,ep,cut,?_⟩
    · gcongr
    · unfold η
      rw [div_mul_cancel₀ _ tp.ne']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p hi 2) (by norm_num)
  intro V G s
  exact S.transfer le_rfl G s

theorem ramsey_ideal {t m : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (2*((m:ℝ)+102401))^2*(log t)^5*log (log t) ≤ exp (-100)*t) :
    let n := ⌈exp (ideal (log t) m + idealLoss t m)⌉₊
    Forces (m+2) t n ∧ ramsey (m+2) t ≤ n :=
  Bound.force (@ideal_bound t m ht hm)

/-- Any fixed power of log is eventually absorbed by a positive power of t,
written on the log scale. -/
lemma log_budget (c k : ℝ) {d : ℝ} (dp : 0 < d) :
    ∀ᶠ t : ℕ in Filter.atTop, c + k*log (log t) ≤ d*log t := by
  let M := |c|+|k|+1
  obtain ⟨q,hq⟩ := exists_nat_gt (exp (exp (max 5000 (4*M/d))))
  filter_upwards [Filter.eventually_ge_atTop q] with t ht
  have h := hq.le.trans (Nat.cast_le.mpr ht)
  have h0 : exp (exp 5000) ≤ (t:ℝ) :=
    (exp_le_exp.mpr (exp_le_exp.mpr (le_max_left _ _))).trans h
  have A := big_input h0
  have lp := A.lp
  have tall := (le_max_right _ _).trans
    ((le_log_iff_exp_le lp).mpr ((le_log_iff_exp_le A.tp).mpr h))
  let v := log (log t)
  have vp : 1 ≤ v := le_trans (by norm_num) A.big
  have bound : v^2 ≤ 4*log t := by
    have z := pow_le_pow_left₀ (show 0 ≤ v/2+1 by positivity) (add_one_le_exp (v/2)) 2
    rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(v/2)=log (log t) by unfold v; push_cast; ring,exp_log lp] at z
    change v^2 ≤ _
    nlinarith only [z,vp]
  have u : 4*M ≤ v*d := (div_le_iff₀ dp).mp tall
  have l : c + k*v ≤ M*v := by
    unfold M
    linarith [le_abs_self c,le_mul_of_one_le_right (abs_nonneg c) vp,
      mul_le_mul_of_nonneg_right (le_abs_self k) (by linarith : 0 ≤ v)]
  apply l.trans
  linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ v by linarith),
    mul_le_mul_of_nonneg_left bound dp.le]

lemma log_width {t m : ℕ} {a : ℝ} (A : Large t (log t))
    (ha : 0 ≤ a) (hm : (m:ℝ) ≤ (t:ℝ)^a) :
    log (2*((m:ℝ)+102401)) ≤ log 204804 + a*log t := by
  have tp := A.tp
  have ta : 1 ≤ (t:ℝ)^a := Real.one_le_rpow (by linarith [add_one_le_exp (log t),A.eq,A.pos]) ha
  have le : 2*((m:ℝ)+102401) ≤ 204804*(t:ℝ)^a := by linarith
  have b := log_le_log (by positivity) le
  rw [log_mul (show (204804:ℝ) ≠ 0 by norm_num) (by positivity),Real.log_rpow tp] at b
  exact b

/-- Every fixed power below the square root, simultaneously for all smaller rows. -/
theorem ramsey_ideal_eventually {β : ℝ} (hb : β < 1/2) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ m : ℕ, (m:ℝ) ≤ (t:ℝ)^β →
      let n := ⌈exp (ideal (log t) m + idealLoss t m)⌉₊
      Forces (m+2) t n ∧ ramsey (m+2) t ≤ n := by
  let a := max β 0
  have ep : 0 < 1-2*a := by
    have b : a < 1/2 := max_lt hb (by norm_num)
    linarith
  obtain ⟨q,hq⟩ := exists_nat_gt (exp (exp 5000))
  filter_upwards [Filter.eventually_ge_atTop q,
    log_budget (2*log 204804 + 100) 6 ep] with t ht cut
  intro m hm
  have h := hq.le.trans (Nat.cast_le.mpr ht)
  have A := big_input h
  have lp := A.lp
  have tp := A.tp
  have ll : 0 < log (log t) := by linarith [A.big]
  have ma : (m:ℝ) ≤ (t:ℝ)^a := hm.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith [add_one_le_exp (log t),A.eq,A.pos] : (1:ℝ) ≤ t) (le_max_left β 0))
  apply ramsey_ideal h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) ll.ne',log_mul (by positivity) (by positivity),log_pow,
    log_pow,log_mul (exp_pos _).ne' tp.ne',log_exp]
  push_cast
  linarith only [cut,log_width A (le_max_right β 0) ma,log_le_sub_one_of_pos ll]

lemma slope_bound {t m : ℕ} {a : ℝ} (A : Large t (log t))
    (ha : 0 ≤ a) (hm : (m:ℝ) ≤ (t:ℝ)^a) :
    log (1280000*(2*((m:ℝ)+102401)*log t)^2/t) ≤
      log 1280000 + 2*log 204804 + 2*log (log t) - (1-2*a)*log t := by
  have lp := A.lp
  rw [log_div (by positivity) A.tp.ne',log_mul (by norm_num) (by positivity),
    log_pow,log_mul (by positivity) lp.ne']
  push_cast
  linarith only [log_width A ha hm]

/-- Below the cubic threshold the loss before rounding is at most a polynomial factor. -/
theorem ramsey_ideal_polynomial {β : ℝ} (hb : β < 1/3) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ m : ℕ, (m:ℝ) ≤ (t:ℝ)^β →
      ramsey (m+2) t ≤ ⌈exp (ideal (log t) m + 102400*log t + 1)⌉₊ := by
  let a := max β 0
  have ep : 0 < 1-3*a := by
    have b : a < 1/3 := max_lt hb (by norm_num)
    linarith
  obtain ⟨q,hq⟩ := exists_nat_gt (exp (exp 5000))
  filter_upwards [ramsey_ideal_eventually (show β < 1/2 by linarith),
    Filter.eventually_ge_atTop q,log_budget (log 1280000+2*log 204804) 2 ep] with t r ht cut
  intro m hm
  have A := big_input (hq.le.trans (Nat.cast_le.mpr ht))
  have lp := A.lp
  have tp := A.tp
  have ma : (m:ℝ) ≤ (t:ℝ)^a := hm.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith [add_one_le_exp (log t),A.eq,A.pos] : (1:ℝ) ≤ t) (le_max_left β 0))
  apply (r m hm).2.trans
  apply Nat.ceil_mono
  apply exp_le_exp.mpr
  unfold idealLoss
  rw [← add_assoc]
  apply add_le_add le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right ma (by positivity)) ?_
  apply (log_le_log_iff (by positivity) zero_lt_one).mp
  rw [log_mul (by positivity) (by positivity),log_rpow tp,log_one]
  linarith only [cut,slope_bound A (le_max_right β 0) ma]

/-- The ideal log recurrence with an arbitrarily small coefficient at
every fixed inverse-logarithmic order, uniformly across a band of powers. -/
theorem ramsey_ideal_all_orders {α β ε : ℝ} (ha : 0 < α) (hb : β < 1/2)
    (he : 0 < ε) (k : ℕ) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ m : ℕ, (t:ℝ)^α ≤ m → (m:ℝ) ≤ (t:ℝ)^β →
      ramsey (m+2) t ≤ ⌈exp (ideal (log t) m + ε*m/(log t)^k)⌉₊ := by
  let a := max β 0
  have ep : 0 < 1-2*a := by
    have b : a < 1/2 := max_lt hb (by norm_num)
    linarith
  obtain ⟨q,hq⟩ := exists_nat_gt (exp (exp 5000))
  filter_upwards [ramsey_ideal_eventually hb,Filter.eventually_ge_atTop q,
    log_budget (log 102400-log (ε/2)) (k+1) ha,
    log_budget (log 1280000+2*log 204804-log (ε/2)) (k+2) ep] with t r ht c₁ c₂
  intro m lo hm
  have A := big_input (hq.le.trans (Nat.cast_le.mpr ht))
  have lp := A.lp
  have tp := A.tp
  have ma : (m:ℝ) ≤ (t:ℝ)^a := hm.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith [add_one_le_exp (log t),A.eq,A.pos] : (1:ℝ) ≤ t) (le_max_left β 0))
  apply (r m hm).2.trans
  apply Nat.ceil_mono
  apply exp_le_exp.mpr
  apply add_le_add le_rfl
  have base : 102400*log t*(log t)^k ≤ ε/2*m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) lp.ne',log_pow,
      log_mul (by positivity) (by positivity),log_rpow tp]
    linarith only [c₁]
  have step : 1280000*(2*((m:ℝ)+102401)*log t)^2/t*(log t)^k ≤ ε/2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow]
    linarith only [c₂,slope_bound A (le_max_right β 0) ma]
  unfold idealLoss
  rw [le_div_iff₀ (by positivity)]
  linarith only [base,mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (α:=ℝ) m)]

end Discard
