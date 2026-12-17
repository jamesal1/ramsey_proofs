module

public import Discard.HitThree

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

def Bound (k t : ℕ) (U : ℝ) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (s : Finset V), G.CliqueFreeOn s k →
    G.IndepSetFree t → N s < U

variable {t k : ℕ} {U V₀ L R a : ℝ}

lemma Bound.force (h : Bound k t U) :
    Forces k t ⌈U⌉₊ ∧ ramsey k t ≤ ⌈U⌉₊ := by
  have hf : Forces k t ⌈U⌉₊ := by
    intro G
    by_contra! bad
    have hk : G.CliqueFree k := bad.1
    have hi : G.IndepSetFree t := bad.2
    have l := h G univ hk.cliqueFreeOn hi
    rw [N,card_univ,Fintype.card_fin] at l
    exact (Nat.le_ceil U).not_gt l
  exact ⟨hf,Nat.sInf_le (s:={n : ℕ | Forces k t n}) hf⟩

lemma two (t : ℕ) : Bound 2 t t := by
  intro V G s h hi
  apply lt_of_le_of_lt _ (alpha_lt (G:=G) (s:=s) hi)
  apply below Subset.rfl
  intro i a j b he
  exact (SimpleGraph.cliqueFreeOn_two G).mp h a b he.ne he

lemma ofThree (ht : exp L = (t:ℝ)) (hl : 4 ≤ L) (hr : 0 < R) (hu : R ≤ L-4) :
    Bound 3 t ((t:ℝ)*t/R) := by
  intro V G s h hi
  have tp : 0 < (t:ℝ) := ht ▸ exp_pos _
  have hd := mean_le (G:=G) (s:=s) (fun _ hv => tri_degree h hi hv)
  rw [← ht] at hd
  have a := (three hl (tri_cap h le_rfl) hd).trans_lt (alpha_lt (s:=s) hi)
  rw [ht] at a
  have b := (mul_le_mul_of_nonneg_right hu
    (show 0 ≤ N s/(t:ℝ) by unfold N; positivity)).trans_lt a
  rw [lt_div_iff₀ hr]
  rw [← mul_div_assoc,div_lt_iff₀ tp] at b
  linarith

/-- Transfer any independence estimate with the same graph inputs
through the previous two rows. -/
lemma stepBoundOf {b : ℝ} (ht : exp L = (t:ℝ)) (hk : 2 ≤ k)
    (hU : 0 < U) (lp : 0 < log U)
    (estimateAt : ∀ {V : Type} {G : SimpleGraph V} {s : Finset V},
      α G s ≤ exp L → M G s ≤ N s*exp (log U) →
      Cap G s (exp (log U+log (log U)-L)) → b*(N s/exp (log U)) ≤ α G s)
    (gap : (t:ℝ)*V₀ ≤ U*log U) (hr : 0 < R) (gain : R ≤ b)
    (old : Bound k t V₀) (prev : Bound (k+1) t U) :
    Bound (k+2) t ((t:ℝ)*U/R) := by
  intro V G s h hi
  have tp : 0 < (t:ℝ) := ht ▸ exp_pos _
  have hd : M G s ≤ N s*exp (log U) := by
    rw [exp_log hU]
    apply mean_le
    intro i hv; rw [dlink]; exact (prev G _ (link_free h hv) hi).le
  have hc : Cap G s (exp (log U+log (log U)-L)) := by
    rw [exp_sub,exp_add,exp_log hU,exp_log lp,ht]
    intro i hv j hj he
    rw [clink,dlink]
    have b := old G _ (link_free (link_free h hv) (mem_filter.mpr ⟨hj,he⟩)) hi
    exact b.le.trans ((le_div_iff₀ tp).mpr (by linarith))
  have z := estimateAt (G:=G) (s:=s) (by rw [ht];exact (alpha_lt hi).le) hd hc
  rw [exp_log hU] at z
  have b := (mul_le_mul_of_nonneg_right gain
    (show 0 ≤ N s/U by unfold N; positivity)).trans_lt (z.trans_lt (alpha_lt hi))
  rw [lt_div_iff₀ hr]
  rw [← mul_div_assoc,div_lt_iff₀ hU] at b
  linarith

lemma stepBound (ht : exp L = (t:ℝ)) (hk : 2 ≤ k)
    (hU : 0 < U) (hY : 1 ≤ log U) (hbig : 5000 ≤ log (log U))
    (span : 12*log (log U) ≤ L) (hy : 3*L ≤ 2*log U)
    (mode : a=2 ∨ (a=0 ∧ log U+log (log U) ≤ 2*L+2))
    (gap : (t:ℝ)*V₀ ≤ U*log U) (hr : 0 < R) (gain : R ≤ log U-(a+3)*log (log U)-1010)
    (old : Bound k t V₀) (prev : Bound (k+1) t U) :
    Bound (k+2) t ((t:ℝ)*U/R) := by
  intro V G s
  exact stepBoundOf ht hk hU (by linarith)
    (fun {_ _ _} => estimate hY hbig span hy mode) gap hr gain old prev G s

def weight (L : ℝ) (j : ℕ) : ℝ := j*L - ((j:ℝ)+5)*log (j*L)

def size (t : ℕ) (L : ℝ) : ℕ → ℝ
  | 0 => t
  | j+1 => t*size t L j/weight L (j+1)

def InRange (L : ℝ) (j : ℕ) : Prop := (j:ℝ)^20 ≤ exp L

lemma smaller {i j : ℕ} (hi : i ≤ j) (h : InRange L j) : InRange L i :=
  le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hi) 20) h

structure Large (t : ℕ) (L : ℝ) : Prop where
  eq : exp L = t
  big : 5000 ≤ log L
  pos : 1 ≤ L
  wide : 100*log L ≤ L

namespace Large
variable (A : Large t L) {j : ℕ}
include A
lemma tp : 0 < (t:ℝ) := A.eq ▸ exp_pos _
lemma lp : 0 < L := by linarith [A.pos]
lemma log_bounds (hj : 1 ≤ j) (h : InRange L j) :
    5000 ≤ log (j*L) ∧ 12*log (j*L) ≤ L := by
  have jr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have jp : 0 < (j:ℝ) := by linarith
  have lp := A.lp
  have b := log_le_log (show 0 < (j:ℝ)^20 by positivity) h
  rw [log_pow,log_exp] at b; norm_num at b
  rw [log_mul jp.ne' lp.ne']
  constructor <;> linarith [log_nonneg jr,A.big,A.wide]

lemma weights (hj : 1 ≤ j) (h : InRange L j) :
    1 ≤ weight L j ∧ weight L j ≤ j*L := by
  obtain ⟨l,u⟩ := A.log_bounds hj h
  have jr : (1:ℝ) ≤ j := by exact_mod_cast hj
  unfold weight
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) j)]

lemma sizes (h : InRange L j) :
    0 < size t L j ∧
    ((j:ℝ)+1)*L - (j:ℝ)*log (j*L) ≤ log (size t L j) ∧
    log (size t L j) ≤ ((j:ℝ)+1)*L := by
  induction j with
  | zero =>
    rw [size,← A.eq,log_exp]; simp [exp_pos]
  | succ i ih =>
    obtain ⟨ip,lb,ub⟩ := ih (smaller (by omega) h)
    obtain ⟨wl,wu⟩ := A.weights (by omega) h
    have wp : 0 < weight L (i+1) := by linarith
    have tp := A.tp
    have lp := A.lp
    rw [size]
    refine ⟨by positivity,?_⟩
    rw [log_div (by positivity) wp.ne', log_mul tp.ne' ip.ne',
      show log t=L by rw [← A.eq,log_exp]]
    have g : (i:ℝ)*log (i*L) ≤ i*log ((↑(i+1 : ℕ):ℝ)*L) := by
      by_cases z : i = 0
      · simp [z]
      · have jp : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
        apply mul_le_mul_of_nonneg_left _ jp.le
        apply log_le_log (by positivity)
        gcongr; omega
    have s := log_le_log wp wu
    push_cast at g s ⊢
    constructor <;> linarith only [g,s,lb,ub,log_nonneg wl]

end Large
end Discard.Hit
