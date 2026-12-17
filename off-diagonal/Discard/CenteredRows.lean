module

public import Discard.AdaptiveBound
public import Discard.CenteredHits

/-! A constant logarithmic allowance for the polynomial comparison.
The graph estimate is isolated as a local, non-recursive proposition. -/
@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Discard.CenteredHits
open Hit
set_option maxHeartbeats 2200000

variable {t m i j : ℕ} {L H γ β : ℝ}

def ceiling (L : ℝ) (j : ℕ) := exp (ideal L j + 102401*L)

/-- Only an independence estimate on a band of large log degrees is needed.
All the clique caps are at the same rate H/t. -/
def Local (t : ℕ) (H : ℝ) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (s : Finset V),
    s.card = ⌈exp H*t/(H-102401*log t)⌉₊ →
    (∀ r : ℕ, 2*((r:ℝ)+1)*log t ≤ H → Links G (r+1) s (exp H*(H/t)^r)) →
    ¬G.IndepSetFree t

def Band (t : ℕ) (γ : ℝ) : Prop :=
  ∀ H : ℝ, exp (log t/5) ≤ H → log H ≤ γ*log t → Local t H

lemma restrict_links {V : Type} {G : SimpleGraph V} {s w : Finset V} {r : ℕ} {B : ℝ}
    (h : Links G r s B) (sub : w ⊆ s) : Links G r w B := by
  induction r generalizing s w with
  | zero =>
    rw [Links] at h ⊢
    exact le_trans (Nat.cast_le.mpr (card_le_card sub)) h
  | succ r ih =>
    rw [Links] at h ⊢
    intro v hv
    exact ih (h v (sub hv)) (filter_subset_filter _ sub)

lemma early (A : Large t L) (room : HalfRange (exp (-100)) L m)
    (jm : j ≤ m) (small : (j:ℝ) ≤ exp (L/4)) :
    Bound (j+2) t (ceiling L j) := by
  have lp := A.lp
  have tp := A.tp
  have cut : (j:ℝ)*(1280000*((j:ℝ)*L)^2/t) ≤ L := by
    rw [← mul_div_assoc,div_le_iff₀ tp,← A.eq]
    refine le_trans (show (j:ℝ)*(1280000*((j:ℝ)*L)^2) ≤
      exp (L/4)*(1280000*(exp (L/4)*L)^2) by gcongr) ?_
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_mul (by positivity) lp.ne',log_mul lp.ne' (by positivity),log_exp,log_exp]
    have c : log 1280000 ≤ 63 := by
      refine le_trans (log_le_log (by norm_num) (show (1280000:ℝ) ≤ 10^7 by norm_num)) ?_
      rw [log_pow]
      norm_num
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
    push_cast
    linarith [A.wide,A.big]
  have z := Adaptive.capped A (room.mono A jm) (le_refl j)
  unfold pad at z
  intro V G s free ind
  exact (Adaptive.transfer A room jm G s free ind).trans_le
    (exp_le_exp.mpr (by linarith))

lemma scales (A : Large t L) (room : HalfRange (exp (-100)) L m) (jm : j ≤ m) :
    ((j:ℝ)+1)*L/2 ≤ ideal L j ∧ ideal L j ≤ ((j:ℝ)+1)*L ∧ L ≤ ideal L j := by
  have lp := A.lp
  induction j with
  | zero => simp [ideal,lp.le]
  | succ j ih =>
    obtain ⟨lo,hi,base⟩ := ih (by omega)
    have w := Adaptive.at_height A room j jm base hi
    rw [ideal,Nat.cast_succ]
    exact ⟨by linarith [w.hu],by linarith [log_nonneg w.one],by linarith [w.hu]⟩

lemma ratio (A : Large t L) (room : HalfRange (exp (-100)) L m) (jm : j ≤ m) :
    ceiling L (j+1) = ceiling L j*t/ideal L j := by
  have p := A.lp.trans_le (scales A room jm).2.2
  unfold ceiling
  rw [ideal,show ideal L j + L - log (ideal L j) + 102401*L =
    (ideal L j + 102401*L)+L-log (ideal L j) by ring,exp_sub,exp_log p,exp_add,A.eq]

lemma mono (A : Large t L) (room : HalfRange (exp (-100)) L m) (ji : j ≤ i) (im : i ≤ m) :
    ideal L j ≤ ideal L i := by
  induction i with
  | zero => simp [Nat.eq_zero_of_le_zero ji]
  | succ i ih =>
    by_cases e : j = i+1
    · rw [e]
    obtain ⟨_,hi,lo⟩ := scales A room (show i ≤ m by omega)
    have w := Adaptive.at_height A room i im lo hi
    apply (ih (by omega) (by omega)).trans
    rw [ideal]
    linarith [w.hu,A.lp]

/-- Every earlier row, including those handled by the old proof, is
available to the new local estimate. -/
theorem transfer (A : Large t (log t)) (room : HalfRange (exp (-100)) (log t) m)
    (top : log (2*((m:ℝ)+102401)*log t) ≤ γ*log t) (localStep : Band t γ)
    (jm : j ≤ m) : Bound (j+2) t (ceiling (log t) j) := by
  let L := log (t:ℝ)
  have lp : 0 < L := A.lp
  have tp := A.tp
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro V
    by_cases small : (j:ℝ) ≤ exp (L/4)
    · exact early A room jm small
    match j with
    | 0 => exact False.elim (small (by simp [le_of_lt (exp_pos _)]))
    | i+1 =>
      have im : i < m := jm
      obtain ⟨lo,hi,base⟩ := scales A room im.le
      let H := ideal L i + 102401*L
      have hp : 0 < H := by unfold H; change L ≤ ideal L i at base; linarith
      have ir : (i:ℝ)+1 ≤ m := by exact_mod_cast im
      push_cast at small
      have many : 102402 ≤ (i:ℝ) := by
        linarith [add_one_le_exp (L/4),A.wide,A.big]
      have hl : exp (L/5) ≤ H := by
        have a := exp_le_exp.mpr (show L/5 ≤ L/4 by linarith)
        have e : (i:ℝ)+1 ≤ ((i:ℝ)+1)*L/2 := by
          nlinarith [A.wide,A.big]
        unfold H
        unfold L at *
        linarith
      have hu : H ≤ 2*((m:ℝ)+102401)*L := by
        unfold H L
        nlinarith [A.lp]
      have loc : Local t H := localStep H hl ((log_le_log hp hu).trans top)
      have old (k : ℕ) (ki : k ≤ i) : Bound (k+2) t (ceiling L k) :=
        ih k (by omega) (by omega)
      have step (k : ℕ) (ki : k < i) :
          ceiling L k ≤ ceiling L (k+1)*(H/t) := by
        have kp := A.lp.trans_le (scales A room (ki.trans im).le).2.2
        have cp : 0 < ceiling L k := exp_pos _
        have le : ideal L k ≤ H := by
          unfold H
          exact (mono A room ki.le im.le).trans (le_add_of_nonneg_right (by positivity))
        rw [ratio A room (ki.trans im).le]
        unfold L at *
        field_simp
        exact le
      rw [ratio A room im.le]
      intro G s free ind
      by_contra! bad
      have size : ⌈exp H*t/(H-102401*log t)⌉₊ ≤ s.card := by
        rw [show H-102401*log t = ideal (log t) i by unfold H L; ring]
        exact Nat.ceil_le.mpr bad
      obtain ⟨w,sub,card⟩ := exists_subset_card_eq size
      refine loc G w card (fun r hr => ?_) ind
      have ri : r ≤ i := by
        by_contra! g
        have h : (i:ℝ)+1 ≤ r := by exact_mod_cast g
        unfold H L at hr
        nlinarith [A.lp]
      exact restrict_links (links_of_rows (by positivity) old step free ind r ri) sub

/-- Uniform reduction to one graph estimate at an arbitrary log degree.
The log budget in its premise is H^(1+2B) L^P ≤ t^B. -/
def RankEstimate (r : ℕ) : Prop :=
  ∃ P : ℝ, ∀ᶠ t : ℕ in atTop, ∀ H : ℝ, exp (log t/5) ≤ H →
    (1+2*exponent r)*log H + P*log (log t) ≤ exponent r * log t → Local t H

lemma exponent_pos (r : ℕ) : 0 < exponent r := by
  induction r with
  | zero => norm_num [exponent]
  | succ r ih => rw [exponent]; positivity

lemma band_of_rank {r : ℕ} (hr : RankEstimate r) (hg : γ < cutoff r) :
    ∀ᶠ t : ℕ in atTop, Band t γ := by
  obtain ⟨P,h⟩ := hr
  have p := exponent_pos r
  have e : 0 < exponent r - γ*(1+2*exponent r) :=
    sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < 1+2*exponent r)).mp hg)
  filter_upwards [h, log_budget 0 P e] with t step pay
  intro H lo hi V
  apply step H lo
  linarith only [pay, mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ 1+2*exponent r)]

def Polynomial (β : ℝ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ (t:ℝ)^β →
    let n := ⌈exp (ideal (log t) m + 102401*log t)⌉₊
    Forces (m+2) t n ∧ ramsey (m+2) t ≤ n

theorem polynomial_of_band (hβ : max β 0 < γ) (hg : γ < 1/2)
    (h : ∀ᶠ t : ℕ in atTop, Band t γ) : Polynomial β := by
  let a := max β 0
  have ep : 0 < 1-2*a := by unfold a; linarith
  have gap : 0 < γ-a := sub_pos.mpr hβ
  obtain ⟨q,hq⟩ := exists_nat_gt (exp (exp 5000))
  filter_upwards [h, Filter.eventually_ge_atTop q, log_budget (log 204804) 1 gap,
    log_budget 100 6 ep] with t band ht width cut
  intro m hm
  have A := big_input (hq.le.trans (Nat.cast_le.mpr ht))
  have lp := A.lp
  have tp := A.tp
  have ll : 0 < log (log t) := by linarith [A.big]
  have ma : (m:ℝ) ≤ (t:ℝ)^a := hm.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith [add_one_le_exp (log t),A.eq,A.pos] : (1:ℝ) ≤ t) (le_max_left β 0))
  have top : log (2*((m:ℝ)+102401)*log t) ≤ γ*log t := by
    rw [log_mul (by positivity) lp.ne']
    linarith only [log_width A (le_max_right β 0) ma,width]
  have room : HalfRange (exp (-100)) (log t) m := by
    unfold HalfRange
    rw [A.eq]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ma 2) (by positivity : 0 ≤ (log t)^5)) ll.le)
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) ll.ne',log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_rpow tp,log_mul (exp_pos _).ne' tp.ne', log_exp]
    push_cast
    linarith only [cut,log_le_sub_one_of_pos ll]
  exact Bound.force (transfer A room top band (le_refl m))

/-- No limiting claim at equality. Only a single fixed rank is used
for the whole band of integer rows. -/
theorem polynomial_of_rank {r : ℕ} (hr : RankEstimate r) (hb : β < cutoff r) :
    Polynomial β := by
  have p := exponent_pos r
  have h : max β 0 < cutoff r := max_lt hb (by unfold cutoff; positivity)
  obtain ⟨γ,lo,hi⟩ := exists_between h
  have half : cutoff r < 1/2 := by
    rw [cutoff,div_lt_iff₀ (by positivity)]
    linarith
  exact polynomial_of_band lo (hi.trans half) (band_of_rank hr hi)

theorem polynomial_of_hierarchy (rows : ∀ r, RankEstimate r) (hb : β < 4/9) :
    Polynomial β := by
  obtain ⟨r,hr⟩ := (cutoff_limit.eventually (lt_mem_nhds hb)).exists
  exact polynomial_of_rank (rows r) hr

end Discard.CenteredHits
