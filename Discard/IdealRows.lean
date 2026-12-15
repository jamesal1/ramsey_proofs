module

public import Discard.IdealWindow

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard

/-- Ideal log order for the recurrence with the previous log order as divisor. -/
def ideal (L : ℝ) : ℕ → ℝ
  | 0 => L
  | i+1 => ideal L i + L - log (ideal L i)

namespace Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H B Y η : ℝ}

/-- Use an affine allowance in log order. The base pays for the last
part of the clock, while the slope pays for the triangle estimate. -/
def pad (B η : ℝ) (i : ℕ) := B + i*η

structure Allowance (t m : ℕ) (L B η : ℝ) : Prop extends Large t L where
  high : 102400*L ≤ B
  room : (((m:ℝ)+1)*L+pad B η m)^2*L^3*log L ≤ exp (-100)*exp L
  slope : 0 ≤ η
  small : η ≤ 1
  bill : 1280000*(((m:ℝ)+1)*L+pad B η m)^2 ≤ η*t

namespace Allowance
variable (A : Allowance t m L B η)
include A

lemma bp : 0 < B := lt_of_lt_of_le (by have := A.lp; positivity) A.high

lemma pad_lo (i : ℕ) : B ≤ pad B η i :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) A.slope)

lemma pad_mono (ij : i ≤ j) : pad B η i ≤ pad B η j :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ij) A.slope)

lemma window (lo : L ≤ H) (hi : H ≤ ((m:ℝ)+1)*L+pad B η m) : Info.Half.Window t L H := by
  have hp := A.lp.trans_le lo
  have lp := A.lp
  have ll : 0 < log L := by linarith [A.big]
  refine ⟨A.toLarge,lo,le_trans ?_ A.room⟩
  gcongr

lemma scale (hj : j ≤ m) :
    ((j:ℝ)+1)*L/2 ≤ ideal L j ∧ ideal L j ≤ ((j:ℝ)+1)*L ∧ L ≤ ideal L j := by
  have lp := A.lp
  induction j with
  | zero => simp [ideal,lp.le]
  | succ j ih =>
    obtain ⟨lo,hi,base⟩ := ih (by omega)
    have jm : (j:ℝ) ≤ m := by exact_mod_cast (show j ≤ m by omega)
    have W := A.window base (hi.trans (by nlinarith [A.bp,A.pad_lo m]))
    rw [ideal,Nat.cast_succ]
    have hl := log_nonneg W.one
    exact ⟨by linarith [W.hu],by linarith,by linarith [W.hu]⟩

lemma ratio (hj : j ≤ m) :
    exp (ideal L (j+1)+pad B η (j+1)) =
      exp (ideal L j+pad B η j)*t/(ideal L j*exp (-η)) := by
  have hp := A.lp.trans_le (A.scale hj).2.2
  rw [ideal,show ideal L j+L-log (ideal L j)+pad B η (j+1) =
    (ideal L j+pad B η j)+L-(log (ideal L j)+ -η) by unfold pad; push_cast; ring,
    exp_sub,exp_add (log _),exp_log hp,exp_add,A.eq]

lemma start (hj : j ≤ m) (small : (j:ℝ) ≤ 2*L ∧ (j:ℝ)*L ≤ pad B η j) :
    Bound (j+2) t (exp (ideal L j+pad B η j)) := by
  have lp := A.lp
  have a : InRange L j := by
    by_contra bad
    nlinarith [A.toLarge.large_index bad,A.pos,small.1]
  have w := small_wide A.toLarge a
  obtain ⟨p,_,hi⟩ := reduced_logs A.toLarge w
  have le : reduced t L j ≤ exp (ideal L j+pad B η j) := by
    rw [← log_le_iff_le_exp p]
    linarith [small.2,(A.scale hj).2.2]
  intro V G s free ind
  exact (reduced_uniform A.toLarge w G s free ind).trans_le le

theorem transfer (hj : j ≤ m) : Bound (j+2) t (exp (ideal L j+pad B η j)) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases small : (j:ℝ) ≤ 2*L ∧ (j:ℝ)*L ≤ pad B η j
    · exact A.start hj small
    have lp := A.lp
    have tp := A.tp
    have bp := A.bp
    match j with
    | 0 => simp [pad,lp.le,bp.le] at small
    | i+1 =>
      have im : i ≤ m := by omega
      have ir : (i:ℝ) ≤ m := by exact_mod_cast im
      obtain ⟨lo,hi,base⟩ := A.scale im
      have dp₀ := lp.trans_le base
      let H := ideal L i+pad B η i
      let C := H-ideal L i*exp (-η)
      have e1 : exp (-η) ≤ 1 := exp_le_one_iff.mpr (by linarith [A.slope])
      have e2 : exp (-η) ≤ 1-η/2 := by
        rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
        apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp η)
          (show 0 ≤ 1-η/2 by linarith [A.small]))
        nlinarith [A.small,A.slope]
      have hb : C ≤ H := sub_le_self _ (by positivity)
      have hl : pad B η i ≤ C := by
        unfold C H
        linarith [mul_le_of_le_one_right dp₀.le e1]
      have bl := (A.pad_lo i).trans hl
      have hu : H ≤ ((m:ℝ)+1)*L+pad B η m := by
        unfold H
        exact add_le_add (hi.trans (by nlinarith)) (A.pad_mono im)
      have W := A.window (show L ≤ H by unfold H; linarith [A.pad_lo i]) hu
      have hp := W.hp
      have bill : 640000*H^3 ≤ C*t := by
        have b := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2)
          (by norm_num : (0:ℝ) ≤ 1280000)).trans A.bill
        have c₀ : H*η ≤ 2*C := by
          unfold C H
          linarith only [mul_le_mul_of_nonneg_left e2 dp₀.le,
            mul_le_of_le_one_right (bp.le.trans (A.pad_lo i)) A.small,bp,A.pad_lo i]
        linarith only [mul_le_mul_of_nonneg_right b hp.le,mul_le_mul_of_nonneg_right c₀ tp.le]
      obtain ⟨K,D,J,_,S,high,jl,width,room⟩ := Info.Half.choose_rank W (A.high.trans bl) bill
      have pk : 0 < K := by linarith [S.lo]
      have il : ⌈K⌉₊ ≤ i := by
        apply Nat.ceil_le.mpr
        by_contra! bad
        apply small
        push_cast
        have h : (i:ℝ)+1 ≤ 2*K := by linarith [S.lo]
        refine ⟨by linarith [S.hi],le_trans (mul_le_mul_of_nonneg_right
          h lp.le) ?_⟩
        have hi₀ := mul_le_mul_of_nonneg_right h lp.le
        have hi₁ := mul_le_mul_of_nonneg_right (show 4*K ≤ 100*K^2 by nlinarith [S.lo]) lp.le
        unfold H at hb
        linarith [A.pad_mono (Nat.le_succ i)]
      have ip : 1 ≤ i := le_trans (Nat.ceil_pos.mpr pk) il
      have old (j : ℕ) (hj : j ≤ i) : Bound (j+2) t (exp (ideal L j+pad B η j)) :=
        ih j (by omega) (by omega)
      have step (j : ℕ) (ji : j < i) :
          exp (ideal L j+pad B η j) ≤ exp (ideal L (j+1)+pad B η (j+1))*(4*H/t) := by
        obtain ⟨_,up,lower⟩ := A.scale (ji.le.trans im)
        have jp := lp.trans_le lower
        have jr : (j:ℝ) ≤ i := by exact_mod_cast ji.le
        rw [A.ratio (ji.le.trans im)]
        field_simp
        unfold H
        nlinarith [mul_le_of_le_one_right jp.le e1,A.pad_lo i]
      rw [A.ratio im]
      intro G s free ind
      by_cases ns : N s < exp H
      · have hlt : ideal L i*exp (-η) < t := by
          apply lt_of_le_of_lt (mul_le_of_le_one_right dp₀.le e1)
          rw [← A.eq,← log_lt_iff_lt_exp dp₀]
          have le : ideal L i ≤ H := by unfold H; linarith [A.pad_lo i]
          linarith [log_le_log dp₀ le,W.hu]
        exact ns.trans (by rw [lt_div_iff₀ (by positivity)]; exact mul_lt_mul_of_pos_left hlt (exp_pos _))
      have caps := links_of_rows (by positivity : 0 ≤ 4*H/t) old step free ind
      have hd : M G s ≤ N s*exp H := by
        apply mean_le
        intro v hv
        rw [dlink]
        exact (old i le_rfl G _ (link_free free hv) ind).le
      have edge := (caps 1 ip).edge
      rw [pow_one] at edge
      have clique := caps (⌈K⌉₊-1) (by omega)
      rw [Nat.sub_add_cancel (Nat.ceil_pos.mpr pk)] at clique
      have al := alpha_lt (s:=s) ind
      have z := (Info.Half.ideal_window W S high jl width room hb bill (le_of_not_gt ns)
        (by rw [A.eq]; exact al.le) hd edge clique).trans_lt al
      rw [show H-C = ideal L i*exp (-η) by unfold C; ring,← mul_div_assoc,div_lt_iff₀ (exp_pos _)] at z
      rw [lt_div_iff₀ (by positivity)]
      change N s * (ideal L i*exp (-η)) < exp H*t
      linarith only [z]

end Allowance
end Hit
end Discard
