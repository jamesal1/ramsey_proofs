module

public import Discard.CrossAverage

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit.Adaptive
open Info
open Five Law Sample

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H B Y : ℝ}

variable {γ d x y a z u C C' B' : ℝ} {p : Law s}

lemma pay (xp : 0 < x) (yn : 0 ≤ y) (gp : 0 < γ) (an : 0 ≤ a)
    (hs : d ≤ 1/2) :
    (x-y)*a/(1-d) ≤ γ*gap x y + (8*x/γ)*a^2 := by
  have h : 0 < 1-d := by linarith
  rcases le_total y x with l|l
  · have b : (x-y)^2 ≤ 8*x*gap x y := by
      rcases yn.eq_or_lt with e|e
      · rw [← e]; unfold gap ent; nlinarith [sq_nonneg x]
      exact quad xp e (by linarith)
    apply le_trans (b:=2*(x-y)*a)
    · rw [div_le_iff₀ h]
      linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg (sub_nonneg.mpr l) an)]
    apply le_of_mul_le_mul_left _ (show 0 < 8*x*γ by positivity)
    rw [show 8*x*γ*(γ*gap x y+8*x/γ*a^2) = 8*x*γ^2*gap x y+64*x^2*a^2 by field_simp; ring]
    nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg γ),sq_nonneg (γ*(x-y)-8*x*a)]
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) an) h.le)
      (add_nonneg (mul_nonneg gp.le (nn xp (xp.trans_le l))) (by positivity))

lemma one_label {Y Z A : Finset V → ℝ} (pn : p.E unit = 1)
    (xp : 0 < x) (yn : ∀ w ⊆ s, 0 ≤ Y w) (mean : p.E Y = x)
    (an : ∀ w ⊆ s, 0 ≤ A w) (drop : ∀ w ⊆ s, (1-d)*Z w ≤ z-A w)
    (hit : d*z ≤ p.E A) (moment : p.E (fun w => A w ^ 2) ≤ u)
    (hs : d ≤ 1/2) (gp : 0 < γ) (slide : 8*u/γ ≤ C'-C) :
    p.E (fun w => Z w*Y w+γ*ent (Y w)-C'*Y w) ≤ z*x+γ*ent x-C*x := by
  have h : 0 < 1-d := by linarith
  have b := p.mono (F:=fun w => Z w*Y w)
    (H:=fun w => z/(1-d)*Y w-x/(1-d)*A w+γ*gap x (Y w)+(8*x/γ)*(A w)^2)
    (by
      intro w hw
      have l := pay xp (yn w hw) gp (an w hw) hs
      have r := mul_le_mul_of_nonneg_right (drop w hw) (yn w hw)
      have k : Z w*Y w ≤ (z-A w)*Y w/(1-d) := by
        rw [le_div_iff₀ h]; linarith
      exact k.trans (by simp only [div_eq_mul_inv] at l ⊢; linarith only [l])
    )
  have g : p.E (fun w => gap x (Y w)) = ent x - p.E (fun w => ent (Y w)) := by
    unfold gap; rw [Esub,Esub,Econst pn,Emul,Esub,mean,Econst pn,sub_self,mul_zero,sub_zero]
  rw [Eadd,Eadd,Esub,Emul,Emul,Emul,Emul,g,mean] at b
  rw [Esub,Eadd,Emul,Emul,mean]
  have r : z/(1-d)*x-x/(1-d)*p.E A ≤ z*x := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left hit xp.le]
  have k : (8*x/γ)*p.E (fun w => A w ^ 2) ≤ (C'-C)*x := by
    apply (mul_le_mul_of_nonneg_left moment (show 0 ≤ 8*x/γ by positivity)).trans
    convert mul_le_mul_of_nonneg_right slide xp.le using 1
    ring
  linarith only [b,r,k]

variable {E : Type} [Fintype E] {A : V → E → ℝ} {X : E → ℝ}
  {Y Z : Finset V → E → ℝ}

def mark (A : V → E → ℝ) (s : Finset V) (B : ℝ) (e : E) := (∑ v ∈ s, A v e)/B

lemma labels (A : V → E → ℝ) (s : Finset V) (B γ C : ℝ) (X : E → ℝ) :
    risk A 0 γ B C s X = ∑ e, (mark A s B e*X e + γ*ent (X e)-C*X e) := by
  simp only [Info.risk,bookSum,page,zero_mul,add_zero,Info.wt,entropy,Info.mass,mark,
    sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  congr 2
  exact sum_congr rfl fun e _ => by rw [← sum_mul]; ring

/-- With page entropy set to zero, a second moment on each mark pays
for the same first-crossing risk used at higher ranks. Z is the
normalized hit, which can be any lower bound on deleted mass. -/
theorem entropy_drift (pn : p.E unit = 1)
    (xp : ∀ e, 0 < X e) (yn : ∀ w ⊆ s, ∀ e, 0 ≤ Y w e)
    (mean : ∀ e, p.E (fun w => Y w e) = X e)
    (zn : ∀ w ⊆ s, ∀ e, 0 ≤ Z w e)
    (drop : ∀ w ⊆ s, ∀ e, (1-d)*mark A w B' e ≤ mark A s B e - Z w e)
    (hit : ∀ e, d*mark A s B e ≤ p.E (fun w => Z w e))
    (moment : ∀ e, p.E (fun w => Z w e ^ 2) ≤ u)
    (hs : d ≤ 1/2) (gp : 0 < γ) (slide : 8*u/γ ≤ C'-C) :
    p.E (fun w => risk A 0 γ B' C' w (Y w)) ≤ risk A 0 γ B C s X := by
  simp only [labels]
  rw [expect_sum p univ (fun e w => mark A w B' e*Y w e + γ*ent (Y w e)-C'*Y w e)]
  exact sum_le_sum fun e _ => one_label (A:=fun w => Z w e) (Z:=fun w => mark A w B' e)
    (Y:=fun w => Y w e) pn (xp e) (fun w hw => yn w hw e) (mean e)
    (fun w hw => zn w hw e) (fun w hw => drop w hw e) (hit e) (moment e) hs gp slide

end Discard.Hit.Adaptive
