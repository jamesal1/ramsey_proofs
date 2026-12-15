module

public import Discard.WideRows

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 1600000

variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j : ℕ} {H L Y : ℝ}

lemma log_step (lp : 0 < L) (x : ℝ) (xp : 0 < x) :
    x * (log ((x+1)*L) - log (x*L)) ≤ 1 := by
  have z := log_le_sub_one_of_pos (show 0 < ((x+1)*L)/(x*L) by positivity)
  rw [log_div (by positivity) (by positivity),
    show (x+1)*L/(x*L)-1 = 1/x by field_simp; ring] at z
  exact (mul_le_mul_of_nonneg_left z xp.le).trans (by rw [mul_one_div,div_self xp.ne'])

/-- The accumulated improvement in the logarithm of the order ceiling. -/
def saving (L : ℝ) (i : ℕ) := 4 * max ((i:ℝ)-100*L^2) 0 / (5*L)
def reduced (t : ℕ) (L : ℝ) (i : ℕ) := size t L i * exp (-saving L i)
def divisor (L : ℝ) (i : ℕ) :=
  weight L (i+1) * exp (saving L (i+1)-saving L i)

lemma reduced_step (t : ℕ) (L : ℝ) (i : ℕ) :
    reduced t L (i+1) = t * reduced t L i / divisor L i := by
  rw [reduced,reduced,divisor,size,exp_sub,exp_neg,exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

lemma room_divisor (A : Large t L) (h : RowRoom L (i+1)) :
    0 < divisor L i ∧ divisor L i ≤ weight L (i+1)+82/100*((i:ℝ)+1) := by
  obtain ⟨l,u⟩ := A.room_weights (by omega) h
  have wp : 0 < weight L (i+1) := by linarith
  have lp := A.lp
  have inc : saving L (i+1)-saving L i ≤ 4/(5*L) := by
    unfold saving
    rw [← sub_div,div_le_div_iff_of_pos_right (by positivity)]
    push_cast
    have a := le_max_left ((i:ℝ)-100*L^2) 0
    have b := le_max_right ((i:ℝ)-100*L^2) 0
    rcases le_total ((i:ℝ)+1-100*L^2) 0 with r|r
    · rw [max_eq_right r]; linarith
    · rw [max_eq_left r]; linarith
  have cost : exp (4/(5*L)) ≤ 1+82/(100*L) := by
    have a := add_one_le_exp (-(4/(5*L)))
    rw [exp_neg] at a
    have b : 1 ≤ (1+82/(100*L))*(-(4/(5*L))+1) := by
      field_simp
      linarith [A.wide,A.big]
    have c := b.trans (mul_le_mul_of_nonneg_left a (by positivity))
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at c
    exact c
  unfold divisor
  refine ⟨by positivity,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr inc).trans cost) wp.le)
  rw [mul_add,mul_one]
  apply add_le_add le_rfl
  apply le_trans (mul_le_mul_of_nonneg_right u (by positivity))
  push_cast; field_simp; exact le_rfl

lemma room_reduced (A : Large t L) (h : RowRoom L j) :
    0 < reduced t L j ∧
    ((j:ℝ)+1)*L - ((j:ℝ)+1)*log (((j:ℝ)+1)*L) + 99/100*j ≤ log (reduced t L j) ∧
    log (reduced t L j) ≤ ((j:ℝ)+1)*L := by
  obtain ⟨p,b,c⟩ := A.room_sizes h
  have lp := A.lp
  have nn : 0 ≤ saving L j := by unfold saving; positivity
  have small : saving L j ≤ (j:ℝ)/100 := by
    unfold saving
    rw [div_le_iff₀ (by positivity)]
    have a : max ((j:ℝ)-100*L^2) 0 ≤ (j:ℝ) :=
      max_le (by nlinarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (show 80 ≤ L by linarith [A.big,A.wide])
      (Nat.cast_nonneg (α:=ℝ) j)]
  unfold reduced
  rw [log_mul p.ne' (exp_pos _).ne',log_exp]
  exact ⟨by positivity,by linarith,by linarith⟩

lemma divisor_bounds (A : Large t L) (h : Wide L (i+1)) :
    0 < divisor L i ∧ divisor L i ≤ weight L (i+1)+82/100*((i:ℝ)+1) :=
  room_divisor A (h.room A.pos)

lemma reduced_logs (A : Large t L) (h : Wide L j) :
    0 < reduced t L j ∧
    ((j:ℝ)+1)*L - ((j:ℝ)+1)*log (((j:ℝ)+1)*L) + 99/100*j ≤ log (reduced t L j) ∧
    log (reduced t L j) ≤ ((j:ℝ)+1)*L :=
  room_reduced A (h.room A.pos)

/-- From row 100 L² onward part of each logarithmic gain can be
spent on a smaller order, while keeping both link bounds valid. -/
theorem reduced_uniform (A : Large t L) (h : Wide L j) :
    Bound (j+2) t (reduced t L j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases small : (j:ℝ) < 100*L^2
    · have inr : InRange L j := by
        by_contra bad
        exact small.not_ge (A.large_index bad)
      have z : saving L j = 0 := by
        unfold saving; rw [max_eq_right (sub_nonpos.mpr small.le)]; simp
      rw [reduced,z,neg_zero,exp_zero,mul_one]
      intro G s; exact uniform A inr G s
    have idx := le_of_not_gt small
    have lp := A.lp
    have big := A.big
    have wide := A.wide
    match j with
    | 0 => norm_num at idx; nlinarith
    | 1 => norm_num at idx; nlinarith
    | i+2 =>
      have h₁ := h.mono (show i+1 ≤ i+2 by omega)
      have h₂ := h.mono (show i ≤ i+2 by omega)
      obtain ⟨p,b,c⟩ := reduced_logs A h₁
      obtain ⟨g,r⟩ := A.wide_logs (by omega) h
      obtain ⟨g',_⟩ := A.wide_logs (by omega) h₁
      obtain ⟨w,w'⟩ := divisor_bounds A (i:=i+1) h
      obtain ⟨wp,wp'⟩ := divisor_bounds A h₁
      push_cast at b c g r g' idx
      rw [show (i:ℝ)+2=i+1+1 by ring] at g r idx
      have val : 10*L^2 ≤ log (reduced t L (i+1)) := by
        have z : 1 ≤ L-log (((i:ℝ)+1+1)*L) := by linarith
        have d := mul_le_mul_of_nonneg_left z (show 0 ≤ (i:ℝ)+1 by positivity)
        linarith only [d,b,idx,z,g,show 1 ≤ L^2 by nlinarith [A.pos]]
      have pos : 0 < log (reduced t L (i+1)) := lt_of_lt_of_le (by positivity) val
      have range : 3*log (log (reduced t L (i+1))) + log L ≤ L := by
        linarith only [log_le_log pos c,r]
      have gap : (t:ℝ)*reduced t L i ≤ reduced t L (i+1)*log (reduced t L (i+1)) := by
        have eq : (t:ℝ)*reduced t L i = reduced t L (i+1)*divisor L i := by
          rw [reduced_step,div_mul_cancel₀ _ wp.ne']
        rw [eq]
        apply mul_le_mul_of_nonneg_left _ p.le
        apply wp'.trans
        unfold weight
        push_cast
        linarith only [b,r,big,g',idx,show 1 ≤ L^2 by nlinarith [A.pos],lp,log_step lp ((i:ℝ)+1) (by positivity),
          Nat.cast_nonneg (α:=ℝ) i]
      have gain : divisor L (i+1) ≤ log (reduced t L (i+1)) -
          log (reduced t L (i+1))/(10*L) - 2*L^2 := by
        have cost : log (reduced t L (i+1))/(10*L) ≤ ((i:ℝ)+1+1)/10 := by
          rw [div_le_iff₀ (by positivity)]
          linarith only [c]
        apply w'.trans
        unfold weight
        push_cast
        linarith only [b,idx,cost,g,sq_nonneg L]
      rw [reduced_step]
      intro G s
      exact stepBoundOf A.eq (by omega : 2 ≤ i+2) p pos
        (fun {_ _ _} => wide_estimate A val range) gap w gain
        (ih i (by omega) h₂) (ih (i+1) (by omega) h₁) G s

theorem wide_uniform (A : Large t L) (h : Wide L j) :
    Bound (j+2) t (size t L j) := by
  intro V G s hf hi
  apply (reduced_uniform A h G s hf hi).trans_le
  have lp := A.lp
  apply mul_le_of_le_one_right (A.wide_sizes h).1.le
  rw [exp_le_one_iff,neg_nonpos]; unfold saving; positivity

end Discard.Hit

namespace Discard
open Hit

/-- A smaller bound throughout the cubic range, including rounding. -/
theorem ramsey_cubic_saving {t m : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (m:ℝ)^3 * (log t)^4 ≤ t) :
    let L := log (t:ℝ)
    let n := ⌈(t:ℝ)^(m+1)/((m.factorial:ℝ)*
        ∏ i ∈ range m, (L-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*L))) *
        exp (-(4*max ((m:ℝ)-100*L^2) 0/(5*L)))⌉₊
    Forces (m+2) t n ∧ ramsey (m+2) t ≤ n := by
  have A := big_input ht
  have h : Wide (log t) m := by unfold Wide; rw [A.eq]; exact hm
  have B : Bound (m+2) t (reduced t (log t) m) := reduced_uniform A h
  rw [reduced,size_product] at B
  exact B.force

/-- Explicit uniform product for m = k-2 up to t^(1/3)/(log t)^(4/3). -/
theorem ramsey_cubic {t m : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (m:ℝ)^3 * (log t)^4 ≤ t) :
    let L := log (t:ℝ)
    let n := ⌈(t:ℝ)^(m+1)/((m.factorial:ℝ)*
        ∏ i ∈ range m, (L-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*L)))⌉₊
    Forces (m+2) t n ∧ ramsey (m+2) t ≤ n := by
  have A := big_input ht
  have h : Wide (log t) m := by unfold Wide; rw [A.eq]; exact hm
  have B : Bound (m+2) t (size t (log t) m) := wide_uniform A h
  rw [size_product] at B
  exact B.force

/-- Uniform in every integer m up to t^β for each fixed β below 1/3. -/
theorem ramsey_cubic_eventually {β : ℝ} (hb : β < 1/3) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ m : ℕ, (m:ℝ) ≤ (t:ℝ)^β →
      let L := log (t:ℝ)
      let n := ⌈(t:ℝ)^(m+1)/((m.factorial:ℝ)*
          ∏ i ∈ range m, (L-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*L)))⌉₊
      Forces (m+2) t n ∧ ramsey (m+2) t ≤ n := by
  have ep : 0 < 1-3*β := by linarith
  obtain ⟨q,hq⟩ := exists_nat_gt (exp (exp (max 5000 (16/(1-3*β)))))
  filter_upwards [Filter.eventually_ge_atTop q] with t ht
  intro m hm
  have h := hq.le.trans (Nat.cast_le.mpr ht)
  have h0 : exp (exp 5000) ≤ (t:ℝ) :=
    (exp_le_exp.mpr (exp_le_exp.mpr (le_max_left _ _))).trans h
  have A := big_input h0
  have tp := A.tp
  have lp := A.lp
  have tall := (le_max_right _ _).trans
    ((le_log_iff_exp_le lp).mpr ((le_log_iff_exp_le tp).mpr h))
  have cut : 4*log (log t) ≤ (1-3*β)*log t := by
    let v := log (log t)
    have vp : 0 ≤ v := le_trans (by norm_num) A.big
    have bound : v^2 ≤ 4*log t := by
      have z := pow_le_pow_left₀ (show 0 ≤ v/2+1 by positivity) (add_one_le_exp (v/2)) 2
      rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(v/2)=log (log t) by unfold v; push_cast; ring,exp_log lp] at z
      change v^2 ≤ _
      nlinarith only [z,vp]
    have k : 16 ≤ v*(1-3*β) := (div_le_iff₀ ep).mp tall
    change 4*v ≤ _
    linarith only [mul_le_mul_of_nonneg_right k vp,mul_le_mul_of_nonneg_left bound ep.le]
  apply ramsey_cubic h0
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3)
    (by positivity : 0 ≤ log t ^ 4)).trans
  rw [Real.rpow_def_of_pos tp,← exp_nat_mul]
  apply (log_le_log_iff (by positivity) tp).mp
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow]
  push_cast
  linarith only [cut]

lemma cubic_of_wide {t m : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (m:ℝ)^5 * (log t)^6 ≤ t) : (m:ℝ)^3 * (log t)^4 ≤ t := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  exact le_trans (by
    have a : (1:ℝ) ≤ m := by exact_mod_cast h
    have b := (big_input ht).pos
    have c : (1:ℝ) ≤ log t := by linarith
    gcongr <;> norm_num) hm

/-- Explicit uniform product for m = k-2 up to t^(1/5)/(log t)^(6/5). -/
theorem ramsey_wide {t m : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (m:ℝ)^5 * (log t)^6 ≤ t) :
    let L := log (t:ℝ)
    let n := ⌈(t:ℝ)^(m+1)/((m.factorial:ℝ)*
        ∏ i ∈ range m, (L-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*L)))⌉₊
    Forces (m+2) t n ∧ ramsey (m+2) t ≤ n := by
  exact ramsey_cubic ht (cubic_of_wide ht hm)

/-- Uniform in every integer m up to t^β for each fixed β below 1/5. -/
theorem ramsey_wide_eventually {β : ℝ} (hb : β < 1/5) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ m : ℕ, (m:ℝ) ≤ (t:ℝ)^β →
      let L := log (t:ℝ)
      let n := ⌈(t:ℝ)^(m+1)/((m.factorial:ℝ)*
          ∏ i ∈ range m, (L-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*L)))⌉₊
      Forces (m+2) t n ∧ ramsey (m+2) t ≤ n := by
  exact ramsey_cubic_eventually (by linarith : β < 1/3)

end Discard
