module

public import Discard.HitProduct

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

variable {t m : ℕ} {L δ : ℝ}

/-- A lower bound on the normalized scale, also used to absorb rounding. -/
lemma leading_large (A : Large t L) (hm : (m:ℝ) ≤ L) :
    (t:ℝ) ≤ (t:ℝ)^(m+1)/((m.factorial:ℝ)*L^m) := by
  have lp := A.lp
  have tp := A.tp
  have fp : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h : L^2 ≤ (t:ℝ) := by
    rw [← A.eq,← log_le_iff_le_exp (by positivity),log_pow]
    norm_num; linarith [A.big,A.wide]
  have b : (m.factorial:ℝ) ≤ L^m :=
    (show (m.factorial:ℝ) ≤ (m:ℝ)^m by exact_mod_cast Nat.factorial_le_pow m).trans
      (pow_le_pow_left₀ (by positivity) hm m)
  rw [le_div_iff₀ (by positivity),pow_succ,mul_comm _ (t:ℝ)]
  apply mul_le_mul_of_nonneg_left _ tp.le
  apply le_trans (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ L^m))
  rw [← mul_pow,← sq]; exact pow_le_pow_left₀ (sq_nonneg _) h _

lemma factor_floor (A : Large t L) (hm : (m:ℝ) ≤ L) :
    (L-12*log L)^m ≤ ∏ i ∈ range m, factor L i := by
  have b : 0 < L-12*log L := by linarith [A.wide,A.big]
  induction m with
  | zero => simp
  | succ i ih =>
    have im : (i:ℝ)+1 ≤ L := by exact_mod_cast hm
    rw [pow_succ,prod_range_succ]
    have h : L-12*log L ≤ factor L i := by
      have lp := A.lp
      have z : log (((i:ℝ)+1)*L) ≤ 2*log L := by
        rw [log_mul (by positivity) lp.ne']
        linarith [log_le_log (by positivity) im]
      have a : 5/((i:ℝ)+1) ≤ 5 := div_le_self (by norm_num) (by simp)
      have l : 0 ≤ log (((i:ℝ)+1)*L) :=
        log_nonneg (one_le_mul_of_one_le_of_one_le (by simp) A.pos)
      unfold factor; nlinarith
    exact mul_le_mul (ih (by linarith)) h b.le ((pow_nonneg b.le _).trans (ih (by linarith)))

lemma rounding {X z r : ℝ} (hx : (t:ℝ) ≤ X) (hz : 0 ≤ z) (hd : 0 < δ) (ht : 1 ≤ δ*t/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hδ : 4*r ≤ δ)
    (hu : z*(1-r) ≤ X) :
    (↑⌈z⌉₊:ℝ) ≤ (1+δ)*X := by
  have xp : 0 ≤ X := (Nat.cast_nonneg _).trans hx
  have b : z ≤ (1+δ/2)*X := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-r)
    apply hu.trans
    rw [mul_right_comm]
    exact le_mul_of_one_le_left xp (by nlinarith)
  apply (Nat.ceil_lt_add_one hz).le.trans
  linarith [mul_le_mul_of_nonneg_left hx hd.le]

theorem relative (A : Large t L) (hm : (m:ℝ) ≤ L) (hd : 0 < δ)
    (ht : 1 ≤ δ*t/2) (hr : (m:ℝ)*log L/L ≤ min (1/24) (δ/48)) :
    (ramsey (m+2) t:ℝ) ≤ (1+δ)*((t:ℝ)^(m+1)/((m.factorial:ℝ)*L^m)) := by
  have lp := A.lp
  have tp := A.tp
  have b : 0 < L-12*log L := by linarith [A.wide,A.big]
  have ir : InRange L m := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg m) hm 20).trans
    rw [← log_le_iff_le_exp (by positivity),log_pow]; norm_num; linarith [A.wide,A.big]
  have B : Bound (m+2) t (size t L m) := uniform A ir
  have h := B.force.2
  have p := (A.sizes ir).1
  have fp : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  let r := (m:ℝ)*log L/L
  have rp : 0 ≤ r := div_nonneg (mul_nonneg (by positivity) (log_nonneg A.pos)) lp.le
  apply le_trans (Nat.cast_le.mpr h)
  apply rounding (leading_large A hm) p.le hd ht (r:=12*r) (by positivity)
    (by unfold r; linarith [hr.trans (min_le_left _ _)])
    (by unfold r; linarith [hr.trans (min_le_right _ _)])
  have w : -2 ≤ -(12*log L/L) := by
    have v : 12*log L/L ≤ 1 := (div_le_iff₀ lp).mpr (by linarith [A.big,A.wide])
    linarith
  have l : (1-12*r)*L^m ≤ ∏ i ∈ range m, factor L i := by
    apply le_trans _ (factor_floor A hm)
    have e := mul_le_mul_of_nonneg_right (one_add_mul_le_pow w m) (pow_nonneg lp.le m)
    rw [← mul_pow,show (1+ -(12*log L/L))*L = L-12*log L by field_simp; ring] at e
    unfold r
    convert e using 1; ring
  have p' := lt_of_lt_of_le (pow_pos b m) (factor_floor A hm)
  rw [size_product,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ (t:ℝ)^(m+1)*m.factorial by positivity)]

end Discard.Hit

namespace Discard
open Hit Filter Topology

/-- Uniform factorial asymptotics for every growing sequence m=k-2
with m log log t / log t tending to zero. -/
theorem ramsey_growing (m : ℕ → ℕ)
    (hm : Tendsto (fun t : ℕ => (m t:ℝ)*log (log t)/log t) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, (ramsey (m t+2) t:ℝ) ≤
      (1+δ)*((t:ℝ)^(m t+1)/(((m t).factorial:ℝ)*(log t)^(m t))) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max (exp (exp 5000)) (2/δ))
  have ep : 0 < min (1/24) (δ/48) := by positivity
  filter_upwards [eventually_ge_atTop q,(tendsto_order.mp hm).2 _ ep] with t ht hr
  have g := hq.le.trans (Nat.cast_le.mpr ht)
  have A := big_input ((le_max_left _ _).trans g)
  have v := (div_le_iff₀ hd).mp ((le_max_right _ _).trans g)
  have u := (div_lt_iff₀ A.lp).mp (hr.trans_le (min_le_left _ _))
  have p : (m t:ℝ) ≤ log t := by
    nlinarith [A.big,A.lp, Nat.cast_nonneg (α:=ℝ) (m t)]
  exact relative A p hd (by linarith) hr.le

end Discard
