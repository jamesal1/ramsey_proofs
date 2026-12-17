module

public import Discard.HitStep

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

/-- Finite time discretization. Choose the mesh after the graph and all
parameters have been fixed. No limiting chain is used. -/
theorem run_of {P : Plan} (Inv : ℝ → Law s → Prop)
    (first : Inv 0 (start s))
    (move : ∀ {x d : ℝ} {p : Law s}, Inv x p → 0 ≤ x → x+d ≤ finish P →
      0 < d → d ≤ exp (-2*P.h-12) → d*P.power ≤ 1/2 →
      d*(N s*(2+P.H*N s^2)) ≤ 1 → ∃ p' : Law s, Inv (x+d) p')
    (earn : ∀ {x : ℝ} {p : Law s}, Inv x p →
      p.E (α G) + x*(N s/exp P.H) ≤ α G s) :
    finish P*(N s/exp P.H) ≤ α G s := by
  let C := N s*(2+P.H*N s^2)
  let B := exp (-2*P.h-12)
  have fp := P.fp
  have bp : 0 < B := exp_pos _
  obtain ⟨m,hm⟩ := exists_nat_gt (max (finish P/B)
    (max (finish P*C) (2*finish P*P.power)))
  have h1 := (le_max_left _ _).trans hm.le
  have h2 := (le_max_left _ _).trans ((le_max_right _ _).trans hm.le)
  have h3 := (le_max_right _ _).trans ((le_max_right _ _).trans hm.le)
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (div_pos fp bp) h1
  let d := finish P/m
  have eq : m*d = finish P := mul_div_cancel₀ _ mp.ne'
  have dp : 0 < d := div_pos fp mp
  have ds : d ≤ B := by
    unfold d; rw [div_le_iff₀ mp,mul_comm]; exact (div_le_iff₀ bp).mp h1
  have dc : d*C ≤ 1 := by
    unfold d; rw [div_mul_eq_mul_div,div_le_iff₀ mp,one_mul]; exact h2
  have dr : d*P.power ≤ 1/2 := by
    unfold d; rw [div_mul_eq_mul_div,div_le_iff₀ mp]; linarith only [h3]
  have all : ∀ j : ℕ, j ≤ m → ∃ p : Law s, Inv (j*d) p := by
    intro j
    induction j with
    | zero =>
      intro; rw [Nat.cast_zero,zero_mul]; exact ⟨_,first⟩
    | succ j ih =>
      intro hj
      obtain ⟨p,hp⟩ := ih (by omega)
      rw [Nat.cast_succ,add_mul,one_mul]
      apply move hp (by positivity) _ dp ds dr dc
      have h : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
      rw [← eq]; linarith only [mul_le_mul_of_nonneg_right h dp.le]
  obtain ⟨p,hp⟩ := all m le_rfl
  have h := earn hp
  rw [eq] at h
  linarith only [h,p.pos (α G) fun u _ => apos G u]

theorem run {P : Plan} (A : Frame G s P) :
    finish P*(N s/exp P.H) ≤ α G s := by
  exact run_of (P:=P) (State G P) (initial A) (fun {_ _ _} => extend A)
    (fun {_ _} S => S.a)

variable {H Y L u : ℝ}

lemma large_exp (h : 5000 ≤ H) : 100*H ≤ exp H := by
  have b := add_one_le_exp (H/2)
  rw [show H=H/2+H/2 by ring]
  rw [exp_add]
  nlinarith [exp_pos (H/2)]

def makePlan (h : 5000 ≤ log H) (hp : 0 < H)
    (hl : 23*log H ≤ 2*L) (hb : 5*L ≤ 4*H)
    (lo : 0 ≤ u) (hi : u ≤ 2*log H+4)
    (mode : u=2*log H+4 ∨ H+log H ≤ 2*L+u) : Plan where
  H := H
  h := log H
  L := L
  A := L
  ap := by linarith
  D := L
  dl := le_rfl
  ds := by linarith
  u := u
  g := log H
  hits := 2
  power := ⌈exp (log H+6)⌉₊
  big := h
  scale := exp_log hp
  span := by simpa [exp_log hp] using large_exp h
  small := by linarith
  gp := by linarith
  gh := le_rfl
  jp := by decide
  high := by
    have e : 100 * log H ≤ H := by simpa [exp_log hp] using large_exp h
    linarith
  lo := lo
  hi := by
    have e : 100 * log H ≤ H := by simpa [exp_log hp] using large_exp h
    linarith
  floor := by
    rcases mode with e|e
    · left; norm_num; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    · right; linarith
  edge := Or.inl (by norm_num; linarith)
  rlo := Nat.le_ceil _
  rhi := by
    apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    have a := exp_inc (a:=log H+6) (b:=log H+7)
    linarith [one_le_exp_iff.mpr (by linarith : 0 ≤ log H+6)]

lemma order (hn : 0 < N s) (hY : 1 ≤ Y) (hL : L+5 ≤ Y)
    (hd : M G s ≤ N s*exp Y) (ha : α G s ≤ exp L) :
    N s ≤ exp (2*(Y+1/Y)) := by
  have yp : 0 < Y := by linarith
  have g := greedy G s (show 0 < 2*exp Y by positivity)
  have b := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1/(2*exp Y) by positivity)
  rw [show 1/(2*exp Y)*(N s*exp Y)=N s/2 by field_simp] at b
  have ub : N s ≤ 6*exp Y*exp L := by
    have a := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr yp.le) (exp_pos L).le
    linarith only [a,b,g,mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+2*exp Y by positivity)]
  apply ub.trans
  rw [mul_assoc,← exp_add]
  apply mulExp
  apply numExp; linarith [one_div_pos.mpr yp]

lemma padding (hY : 1 ≤ Y) :
    exp Y ≤ exp (Y+1/Y)*(1-exp (-log (Y+1/Y)-2)) := by
  have yp : 0 < Y := by linarith
  have q : exp (-log (Y+1/Y)-2) ≤ 1/(2*Y) := by
    rw [show -log (Y+1/Y)-2= -(log (Y+1/Y)+2) by ring,exp_neg,exp_add,exp_log (by positivity),inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [add_one_le_exp (2:ℝ),one_div_pos.mpr yp,exp_pos (2:ℝ)]
  rw [exp_add, mul_assoc]
  apply le_mul_of_one_le_right (exp_pos _).le
  have h : 1 ≤ (1/Y+1)*(1-1/(2*Y)) := by field_simp; linarith
  apply h.trans
  have l : 0 ≤ 1-1/(2*Y) := sub_nonneg.mpr (div_le_self zero_le_one (by linarith))
  exact mul_le_mul (add_one_le_exp _) (sub_le_sub_left q _) l (exp_pos _).le

lemma convert_bound (hn : 0 ≤ N s) (hY : 1 ≤ Y) (hc : 0 ≤ u)
    (g : (Y+1/Y-u-1000)*(N s/exp (Y+1/Y)) ≤ α G s) :
    (Y-u-1001)*(N s/exp Y) ≤ α G s := by
  have yp : 0 < Y := by linarith
  apply le_trans _ g
  rw [exp_add]
  have e : Y-u-1001 ≤ (Y+1/Y-u-1000)*exp (-(1/Y)) := by
    by_cases p : 0 ≤ Y+1/Y-u-1000
    · have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-(1/Y))) p
      have b : 0 ≤ (u+1000-1/Y)*(1/Y) :=
        mul_nonneg (by linarith [div_le_self (by norm_num : (0:ℝ)≤1) hY]) (by positivity)
      linarith only [a,b,div_mul_cancel₀ (1:ℝ) yp.ne',one_div_pos.mpr yp]
    · have h := exp_le_one_iff.mpr (show -(1/Y) ≤ 0 by linarith [one_div_pos.mpr yp])
      linarith [one_div_pos.mpr yp,mul_le_mul_of_nonpos_left h (le_of_not_ge p)]
  rw [exp_neg] at e
  convert mul_le_mul_of_nonneg_right e (show 0 ≤ N s/exp Y by positivity) using 1
  ring

end Discard.Hit
