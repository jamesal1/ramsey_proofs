module

public import Discard.HitRows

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

variable {t j : ℕ} {L : ℝ}

theorem uniform (A : Large t L) (h : InRange L j) :
    Bound (j+2) t (size t L j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => intro V G s; exact two t G s
    | 1 =>
      rw [size,size]
      obtain ⟨l,_⟩ := A.weights (j:=1) le_rfl h
      apply ofThree A.eq (by linarith [A.big,A.wide]) (by linarith)
      unfold weight; norm_num; linarith [A.big]
    | i+2 =>
      have h₁ := smaller (show i+1 ≤ i+2 by omega) h
      have h₂ := smaller (show i ≤ i+2 by omega) h
      have j1 : 1 ≤ i+1 := by omega
      have j2 : 1 ≤ i+2 := by omega
      obtain ⟨p,b,c⟩ := A.sizes h₁
      obtain ⟨g,r⟩ := A.log_bounds j2 h
      obtain ⟨g',r'⟩ := A.log_bounds j1 h₁
      obtain ⟨w,_⟩ := A.weights j2 h
      have l := A.lp
      have m : log (↑(i+1:ℕ)*L) ≤ log (↑(i+2:ℕ)*L) := by
        apply log_le_log (by positivity)
        gcongr; omega
      have b' : (↑(i+2:ℕ):ℝ)*L - ↑(i+1:ℕ)*log (↑(i+2:ℕ)*L) ≤ log (size t L (i+1)) := by
        apply le_trans _ b
        have k := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) (i+1))
        push_cast at k ⊢; linarith
      have ly : 3*L ≤ 2*log (size t L (i+1)) := by
        have y := mul_le_mul_of_nonneg_left r' (Nat.cast_nonneg (α:=ℝ) (i+1))
        push_cast at b y
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) l.le]
      have y : 1 ≤ log (size t L (i+1)) := by linarith
      have big := A.big.trans (log_le_log l (by linarith : L ≤ log (size t L (i+1))))
      have high : log (log (size t L (i+1))) ≤ log (↑(i+2:ℕ)*L) := by
        apply log_le_log (by linarith)
        push_cast at c ⊢; linarith
      have gap : (t:ℝ)*size t L i ≤ size t L (i+1)*log (size t L (i+1)) := by
        have wp := (A.weights j1 h₁).1
        have eq : (t:ℝ)*size t L i = size t L (i+1)*weight L (i+1) := by
          rw [size,div_mul_cancel₀ _ (by linarith : weight L (i+1) ≠ 0)]
        rw [eq]
        apply mul_le_mul_of_nonneg_left _ p.le
        unfold weight
        linarith
      have z : weight L (i+2) ≤ log (size t L (i+1))-((2:ℝ)+3)*log (log (size t L (i+1)))-1010 := by
        unfold weight
        push_cast at b' high g ⊢
        linarith only [b',high,g]
      rw [size]
      intro V G s
      exact stepBound A.eq (by omega : 2 ≤ i+2) p y big (by linarith) ly
        (Or.inl rfl) gap (by linarith) z (ih i (by omega) h₂) (ih (i+1) (by omega) h₁) G s

def factor (L : ℝ) (i : ℕ) := L - (1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*L)

lemma weight_eq (i : ℕ) (L : ℝ) :
    weight L (i+1) = ((i:ℝ)+1)*factor L i := by
  unfold weight factor; push_cast; field_simp

lemma size_product (t : ℕ) (L : ℝ) (j : ℕ) :
    size t L j = (t:ℝ)^(j+1)/((j.factorial:ℝ)*∏ i ∈ range j, factor L i) := by
  induction j with
  | zero => simp [size]
  | succ i ih =>
    rw [size,ih,weight_eq,prod_range_succ,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,pow_succ (t:ℝ) (i+1)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

lemma big_input (ht : exp (exp 5000) ≤ (t:ℝ)) : Large t (log t) := by
  have tp := (exp_pos _).trans_le ht
  have l := (le_log_iff_exp_le tp).mpr ht
  have y := (exp_pos _).trans_le l
  have b := (le_log_iff_exp_le y).mpr l
  exact ⟨exp_log tp,b,(one_le_exp_iff.mpr (by norm_num)).trans l,
    by simpa [exp_log y] using large_exp b⟩

end Discard.Hit

namespace Discard
open Hit
/-- Uniform product bound. Both the threshold and the range of clique
sizes are explicit. Index i corresponds to row i+1 of the recurrence. -/
theorem ramsey_uniform {t m : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ)) (hm : m^20 ≤ t) :
    let L := log (t:ℝ)
    let n := ⌈(t:ℝ)^(m+1)/((m.factorial:ℝ)*
        ∏ i ∈ range m, (L-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*L)))⌉₊
    Forces (m+2) t n ∧ ramsey (m+2) t ≤ n := by
  have A := big_input ht
  have h : InRange (log t) m := by unfold InRange; rw [A.eq]; exact_mod_cast hm
  have B : Bound (m+2) t (size t (log t) m) := uniform A h
  rw [size_product] at B
  exact B.force

end Discard
