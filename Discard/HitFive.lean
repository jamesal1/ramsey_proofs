module

public import Discard.HitGrowing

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

variable {t : ℕ} {L : ℝ}

def D₁ (L : ℝ) := L-4
def D₂ (L : ℝ) := 2*L-4*log L-1020
def D₃ (L : ℝ) := 3*L-7*log L-1030

theorem sharp (A : Large t L) :
    Bound 5 t ((t:ℝ)*((t:ℝ)*((t:ℝ)*t/D₁ L)/D₂ L)/D₃ L) := by
  have lp := A.lp
  have tp := A.tp
  have big := A.big
  have wide := A.wide
  have da : exp 1 ≤ D₁ L := by
    have e : 2*exp 1 ≤ L := by
      have h := exp_le_exp.mpr (by linarith : 1 ≤ log L-1)
      have a := mul_le_mul_of_nonneg_left h (exp_pos 1).le
      rw [← exp_add 1 (log L-1),show 1+(log L-1)=log L by ring,exp_log lp] at a
      nlinarith [add_one_le_exp (1:ℝ)]
    unfold D₁; linarith
  have p1 := (exp_pos _).trans_le da
  have p2 : 1 ≤ D₂ L := by unfold D₂; linarith
  have p3 : 1 ≤ D₃ L := by unfold D₃; linarith
  have lt : log (t:ℝ) = L := by rw [← A.eq,log_exp]
  let U := (t:ℝ)*t/D₁ L
  have up : 0 < U := by unfold U; positivity
  have u : log U = 2*L-log (D₁ L) := by
    unfold U; rw [log_div (by positivity) p1.ne',log_mul tp.ne' tp.ne',lt];ring
  have u0 : 1 ≤ log (D₁ L) := (le_log_iff_exp_le p1).mpr da
  have u1 := log_le_log p1 (show D₁ L ≤ L by unfold D₁; linarith)
  have u2 : L ≤ log U := by linarith
  have u3 := log_le_log lp u2
  have v0 : log (3*L) ≤ log L+2 := by
    rw [log_mul (by norm_num) lp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have u4 : log (log U) ≤ log L+2 :=
    (log_le_log (by linarith : 0 < log U) (by linarith : log U ≤ 3*L)).trans v0
  have u5 : log (log U) ≤ log L + 1 := by
    apply le_trans (log_le_log (by linarith : 0 < log U) (by linarith : log U ≤ 2*L))
    rw [log_mul (by norm_num) lp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have u6 : log L ≤ log (D₁ L) + 1 := by
    rw [log_le_iff_le_exp lp,exp_add,exp_log p1]
    nlinarith [add_one_le_exp (1:ℝ),show L ≤ 2*D₁ L by unfold D₁;linarith]
  have eu : (t:ℝ)*t=U*D₁ L := (div_mul_cancel₀ _ p1.ne').symm
  have b3 : Bound 3 t U := ofThree A.eq (by linarith) p1 le_rfl
  let V := (t:ℝ)*U/D₂ L
  have b4 : Bound 4 t V := by
    intro W G s
    exact stepBound A.eq (by decide : 2 ≤ 2) up (by linarith) (by linarith) (by linarith)
      (by linarith) (a:=0) (Or.inr ⟨rfl,by linarith⟩)
      (V₀:=t) (by rw [eu]; apply mul_le_mul_of_nonneg_left _ up.le; unfold D₁; linarith)
      (R:=D₂ L) (by linarith) (by unfold D₂; linarith) (two t) b3 G s
  have dp : 0 < D₂ L := by linarith
  have vp : 0 < V := by unfold V; positivity
  have v : log V=L+log U-log (D₂ L) := by
    unfold V; rw [log_div (by positivity) dp.ne',log_mul tp.ne' up.ne',lt]
  have v1 := log_nonneg p2
  have v2 := (log_le_log dp (by unfold D₂;linarith : D₂ L ≤ 3*L)).trans v0
  have v3 : L ≤ log V := by linarith
  have v4 := log_le_log lp v3
  have v5 := (log_le_log (by linarith : 0 < log V) (by linarith : log V ≤ 3*L)).trans v0
  have ev : (t:ℝ)*U=V*D₂ L := (div_mul_cancel₀ _ dp.ne').symm
  intro W G s
  exact stepBound A.eq (by decide : 2 ≤ 3) vp (by linarith) (by linarith) (by linarith)
    (by linarith) (a:=2) (Or.inl rfl)
    (V₀:=U) (by rw [ev]; apply mul_le_mul_of_nonneg_left _ vp.le; unfold D₂;linarith)
    (R:=D₃ L) (by linarith) (by unfold D₃;linarith) b3 b4 G s

lemma second_order (A : Large t L) : 100*(log L)^2 ≤ L := by
  have a := A.big
  have h : (log L/3)^3 ≤ L := by
    apply le_trans (pow_le_pow_left₀ (by linarith : 0 ≤ log L/3)
      (show log L/3 ≤ exp (log L/3) by linarith [add_one_le_exp (log L/3)]) 3)
    rw [← exp_nat_mul,show (↑(3:ℕ):ℝ)*(log L/3)=log L by norm_num; ring,exp_log A.lp]
  linarith only [h,mul_le_mul_of_nonneg_right a (sq_nonneg (log L)),sq_nonneg (log L)]

lemma multiply_three {x y z : ℝ} (h : 0 < L)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (zu : z ≤ L) :
    L^2*(L-(x+y+z)) ≤ (L-x)*(L-y)*(L-z) := by
  linarith only [mul_nonneg (mul_nonneg x0 y0) (sub_nonneg.mpr zu),
    mul_nonneg (mul_nonneg h.le z0) (add_nonneg x0 y0)]

lemma expand_five (A : Large t L) :
    let X := (t:ℝ)^4/(6*L^3)
    (ramsey 5 t:ℝ) ≤ (1+((13/3)*log L+1000)/L)*X := by
  intro X
  have big := A.big
  have wide := A.wide
  have lp := A.lp
  have tp := A.tp
  have p1 : 0 < D₁ L := by unfold D₁; linarith
  have p2 : 0 < D₂ L := by unfold D₂; linarith
  have p3 : 0 < D₃ L := by unfold D₃; linarith
  let D := (13/3)*log L+900
  let Z := (t:ℝ)*((t:ℝ)*((t:ℝ)*t/D₁ L)/D₂ L)/D₃ L
  have xp : 0 < X := by unfold X; positivity
  have zp : 0 < Z := by unfold Z; positivity
  have tl : L ≤ (t:ℝ) := by rw [← A.eq];linarith [add_one_le_exp L]
  have xl : L ≤ X := by
    have a := leading_large (m:=3) A (by norm_num;linarith)
    norm_num [Nat.factorial] at a
    exact tl.trans a
  have u : 6*L^2*(L-D) ≤ D₁ L*D₂ L*D₃ L := by
    have h := multiply_three (x:=4) (y:=(4*log L+1020)/2) (z:=(7*log L+1030)/3)
      lp (by norm_num) (by linarith) (by linarith) (by linarith)
    unfold D D₁ D₂ D₃
    linarith only [h,sq_nonneg L]
  have de : D*(D+1) ≤ L := by
    have h := second_order A
    unfold D
    nlinarith [mul_nonneg (by linarith : 0 ≤ log L-5000)
      (by linarith : 0 ≤ log L)]
  have g : Z*(L-D) ≤ X*L := by
    unfold Z X
    field_simp
    linarith only [u]
  have v : Z ≤ (1+(D+1)/L)*X := by
    apply le_of_mul_le_mul_right _ (show 0 < L-D by unfold D;linarith)
    apply g.trans
    rw [mul_right_comm, mul_comm X]
    apply mul_le_mul_of_nonneg_right _ xp.le
    field_simp; linarith only [de]
  have sh : Bound 5 t Z := sharp A
  have hb : ramsey 5 t ≤ ⌈Z⌉₊ := sh.force.2
  apply (Nat.cast_le.mpr hb).trans
  apply (Nat.ceil_lt_add_one zp.le).le.trans
  have b : 1 ≤ 1/L*X := by rw [one_div,inv_mul_eq_div,le_div_iff₀ lp,one_mul];exact xl
  unfold D at v
  have e : ((13/3)*log L+900+1)/L = ((13/3)*log L+1000)/L - 99*(1/L) := by ring
  rw [e] at v
  linarith only [v,b]

end Discard.Hit

namespace Discard
/-- A fully explicit upper correction to the coefficient 1/6. -/
theorem ramsey_five_quantitative {t : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ)) :
    let L := log (t:ℝ)
    (ramsey 5 t:ℝ) ≤ (1+((13/3)*log L+1000)/L)*((t:ℝ)^4/(6*L^3)) :=
  Hit.expand_five (Hit.big_input ht)
end Discard
