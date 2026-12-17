module

public import Discard.WideProduct

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

/-- The cap after successively restricting to neighbors of clique vertices. -/
def Links (G : SimpleGraph V) : ℕ → Finset V → ℝ → Prop
  | 0, s, b => N s ≤ b
  | r+1, s, b => ∀ v ∈ s, Links G r (link G s v) b

lemma Links.edge {b : ℝ} (h : Links G 2 s b) : Cap G s b := by
  intro i hi j hj he
  rw [clink,dlink]
  simp only [Links] at h
  exact h i hi j (mem_filter.mpr ⟨hj,he⟩)

def HalfRange (c L : ℝ) (j : ℕ) := (j:ℝ)^2 * L^5 * log L ≤ c * exp L

lemma HalfRange.mono (h : HalfRange c L m) (A : Large t L) (hj : j ≤ m) :
    HalfRange c L j := by
  have lp := A.lp
  have p : 0 ≤ log L := by linarith [A.big]
  apply le_trans _ h
  gcongr

lemma HalfRange.room (h : HalfRange c L m) (A : Large t L) (hc : c ≤ 1) :
    RowRoom L m := by
  have lp := A.lp
  unfold RowRoom
  rw [mul_pow]
  apply le_trans _ (h.trans (mul_le_of_le_one_left (exp_pos _).le hc))
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (by linarith [A.big] : 1 ≤ log L))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ A.pos (by decide : 2 ≤ 5)) (sq_nonneg _)

lemma small_wide (A : Large t L) (h : InRange L j) : Wide L j := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · simp [Wide,(exp_pos L).le]
  have p : 0 < (j:ℝ) := by exact_mod_cast hj
  have lp := A.lp
  have b := log_le_log (pow_pos p 20) h
  rw [log_pow,log_exp] at b
  unfold Wide
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow]
  norm_num at b ⊢
  linarith [A.wide,A.big]

lemma height (A : Large t L) (h : RowRoom L (i+1)) (big : ¬ InRange L (i+1))
    (e : H = log (reduced t L i)) :
    ((i:ℝ)+1)*L/2 ≤ H ∧ H ≤ ((i:ℝ)+1)*L ∧ exp (L/25) ≤ H ∧
    divisor L i ≤ H-H/(8*L) := by
  obtain ⟨_,lb,ub⟩ := room_reduced A (h.mono A.lp.le (show i ≤ i+1 by omega))
  obtain ⟨z,y⟩ := A.room_logs (by omega) h
  have idx := A.large_index big
  obtain ⟨_,d⟩ := room_divisor A h
  unfold weight at d
  push_cast at z y idx d
  have lp := A.lp
  have r : ((i:ℝ)+1)*L/2 ≤ H := by
    linarith only [e,lb,mul_le_mul_of_nonneg_left y (show 0 ≤ (i:ℝ)+1 by positivity),
      Nat.cast_nonneg (α:=ℝ) i]
  refine ⟨r,by linarith,?_,?_⟩
  · have jl : 0 < (i:ℝ)+1 := by positivity
    have cut : exp (L/25) ≤ (i:ℝ)+1 := by
      unfold InRange at big
      push_cast at big
      have u := log_lt_log (exp_pos _) (lt_of_not_ge big)
      rw [log_pow,log_exp] at u
      rw [← le_log_iff_exp_le jl]
      norm_num at u
      linarith
    exact cut.trans ((le_trans (by nlinarith [A.big,A.wide] :
      (i:ℝ)+1 ≤ ((i:ℝ)+1)*L/2) r))
  · have loss : H/(8*L) ≤ ((i:ℝ)+1)/8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [e,ub]
    linarith only [e,lb,z,loss,d,Nat.cast_nonneg (α:=ℝ) i]

lemma all_divisors (A : Large t L) (h : RowRoom L (i+1))
    (low : ((i:ℝ)+1)*L/2 ≤ H) (hj : j ≤ i) :
    0 < divisor L j ∧ divisor L j ≤ 4*H := by
  have hm := h.mono A.lp.le (Nat.succ_le_succ hj)
  obtain ⟨dp,du⟩ := room_divisor A hm
  have b := du.trans (add_le_add (A.room_weights (by omega) hm).2 (le_refl _))
  have lp : 1 ≤ L := A.pos
  have jr : (j:ℝ) ≤ i := by exact_mod_cast hj
  push_cast at b
  exact ⟨dp,by nlinarith [Nat.cast_nonneg (α:=ℝ) j]⟩

/-- Any sequence of row bounds with bounded backward ratios controls
all ranks of common neighborhoods at once. -/
lemma links_of_rows {U : ℕ → ℝ} {p : ℝ} (pp : 0 ≤ p)
    (old : ∀ j ≤ i, Bound (j+2) t (U j))
    (step : ∀ j < i, U j ≤ U (j+1)*p)
    (free : G.CliqueFreeOn s (i+1+2)) (ind : G.IndepSetFree t)
    (r : ℕ) (hr : r ≤ i) : Links G (r+1) s (U i * p^r) := by
  have bound (a : ℕ) (ha : a ≤ i) : U (i-a) ≤ U i * p^a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ,← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) pp)
      rw [show i-a = i-(a+1)+1 by omega]
      exact step _ (by omega)
  have aux (a b : ℕ) (e : a+b = i) (w : Finset V)
      (fw : G.CliqueFreeOn w (b+2)) (hr' : r ≤ b) :
      Links G r w (U (b-r)) := by
    clear bound hr
    induction r generalizing a b w with
    | zero =>
      rw [Links,Nat.sub_zero]
      exact (old b (by omega) G w fw ind).le
    | succ r ih =>
      cases b with
      | zero => omega
      | succ b =>
        rw [Links,Nat.succ_sub_succ_eq_sub]
        intro v hv
        exact ih (a+1) b (by omega) _ (link_free fw hv) (by omega)
  have mono (r : ℕ) (w : Finset V) (x y : ℝ) (le : x ≤ y) (H : Links G r w x) :
      Links G r w y := by
    induction r generalizing w with
    | zero => simp only [Links] at *; exact H.trans le
    | succ r ih =>
      rw [Links] at H ⊢
      exact fun v hv => ih _ (H v hv)
  rw [Links]
  intro v hv
  exact mono r _ _ _ (bound r hr) (aux 0 i (by omega) _ (link_free free hv) hr)

/-- Supply every common neighborhood bound up to the preceding row.
Only the first step uses the unmodified vertex bound. -/
lemma row_links (A : Large t L) (h : RowRoom L (i+1))
    (low : ((i:ℝ)+1)*L/2 ≤ H)
    (old : ∀ j ≤ i, Bound (j+2) t (reduced t L j))
    (free : G.CliqueFreeOn s (i+1+2)) (ind : G.IndepSetFree t)
    (r : ℕ) (hr : r ≤ i) :
    Links G (r+1) s (reduced t L i * (4*H/t)^r) := by
  have lp := A.lp
  have tp := A.tp
  have hp : 0 < H := lt_of_lt_of_le (by positivity) low
  refine links_of_rows (by positivity : 0 ≤ 4*H/t) old ?_ free ind r hr
  intro j hj
  have p := (room_reduced A (h.mono lp.le (show j ≤ i+1 by omega))).1
  obtain ⟨dp,du⟩ := all_divisors A h low hj.le
  rw [reduced_step]
  field_simp
  exact du

end Discard.Hit
