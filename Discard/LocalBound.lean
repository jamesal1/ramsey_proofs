module

public import Discard.LocalStep
public import Discard.HitIndependence

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 1600000

variable {V : Type} {G : SimpleGraph V} {s u w : Finset V}

namespace Local
variable {P : Plan} {x d q K B t : ℝ} {j r : ℕ} {p : Law s}

theorem run (A : Input G s P) : finish P*(N s/exp P.H) ≤ α G s := by
  refine run_of (P:=P) (fun x p => ∃ c, Stage G P x p c) ⟨_,init A⟩ ?_ ?_
  · intro x d p h
    obtain ⟨c,S⟩ := h
    exact advance A S
  · intro x p h
    obtain ⟨c,S⟩ := h
    exact S.a

variable {Y L D H : ℝ}

/-- L controls the independence and triangle bounds, D the edge codegrees.
They may differ by a constant factor or more. -/
def localPlan (hp : 0 < H) (big : 5000 ≤ log H) (hj : 2 ≤ j)
    (dl : D ≤ L) (lo : 40*j*log H ≤ D) (hi : L + 40*j*log H ≤ H)
    (hit : L + 10*j*log H ≤ j*D) : Plan := by
  have jr : (2:ℝ) ≤ j := by exact_mod_cast hj
  have mn : 2*log H ≤ (j:ℝ)*log H := mul_le_mul_of_nonneg_right jr (by linarith)
  have jp : 0 < (j:ℝ) := by linarith
  have jh : (j:ℝ) ≤ H := by linarith [mul_le_mul_of_nonneg_left big jp.le]
  have lower := mul_nonneg jp.le (log_nonneg (show (1:ℝ) ≤ j by linarith))
  have upper := mul_le_mul_of_nonneg_left (log_le_log jp jh) jp.le
  have count := mul_le_mul_of_nonneg_left big jp.le
  refine {
    H := H, h := log H, L := L+log H, A := L, D := D
    ap := by linarith
    u := j*(log H+log j+10)-log H
    g := log H, hits := j
    power := ⌈exp (log H+6)⌉₊
    big := big
    scale := exp_log hp
    span := by simpa [exp_log hp] using large_exp big
    small := by linarith
    gp := by linarith
    gh := le_rfl
    jp := by omega
    high := by linarith
    ds := by linarith
    dl := by linarith
    lo := by linarith
    hi := by linarith
    floor := Or.inl (by linarith)
    edge := Or.inl (by linarith)
    rlo := Nat.le_ceil _
    rhi := ?_ }
  · apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    have a := exp_inc (a:=log H+6) (b:=log H+7)
    linarith [one_le_exp_iff.mpr (by linarith : 0 ≤ log H+6)]

/-- Finite logarithmic form. The number of vertices is unrestricted.
T counts ordered triangles so the triangle hypothesis includes the factor six. -/
theorem estimate_local (hY : 1 ≤ Y) (big : 5000 ≤ log Y) (hj : 2 ≤ j)
    (dl : D ≤ L) (lo : 100*j*log Y ≤ D) (hi : L + 100*j*log Y ≤ Y)
    (hit : L + 20*j*log Y ≤ j*D)
    (roots : LocalCap G s j (exp L))
    (hd : M G s ≤ N s*exp Y) (ht : T G s ≤ N s*exp (2*Y-L))
    (hc : Cap G s (exp (Y-D))) :
    (Y-((j:ℝ)+2)*log Y-j*(log j+11)-1003)*(N s/exp Y) ≤ α G s := by
  have yp : 0 < Y := by linarith
  have ns : 0 ≤ N s := by unfold N; positivity
  rcases ns.eq_or_lt with hz|n
  · rw [← hz,zero_div,mul_zero]; exact apos _ _
  let H := Y+1/Y
  have he : Y ≤ H := by unfold H; linarith [one_div_pos.mpr yp]
  have hp := yp.trans_le he
  have hi' : H ≤ Y+1 := by unfold H; linarith [div_le_self zero_le_one hY]
  have up : log H ≤ log Y+1 := by
    rw [log_le_iff_le_exp hp,exp_add,exp_log yp]; nlinarith [add_one_le_exp (1:ℝ)]
  have high := big.trans (log_le_log yp he)
  have jr : (2:ℝ) ≤ j := by exact_mod_cast hj
  have ub := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α:=ℝ) j)
  have lb := mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α:=ℝ) j)
  have low : 40*j*log H ≤ D := by linarith
  let P := localPlan hp high hj dl low (by linarith) (by linarith)
  have A : Input G s P := by
    refine ⟨n,roots,?_,?_,?_,?_⟩
    · change (j:ℝ) ≤ H ∧ (2*log H+15)*j + 5*log H ≤ D ∧
        L+20 ≤ j*(D-5*log H-log H/2-140)
      have mn := mul_le_mul_of_nonneg_right jr (show 0 ≤ log H by linarith)
      refine ⟨by linarith,by linarith,by linarith⟩
    · intro a ha b hb e
      apply (hc a ha b hb e).trans
      change _ ≤ exp (H+log H-D)
      rw [exp_le_exp]; linarith
    · apply hd.trans
      change _ ≤ N s * exp H * (1-exp (-log H-2))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (padding hY) n.le
    · apply ht.trans
      change _ ≤ N s*exp (2*H+log H-(L+log H))
      apply mul_le_mul_of_nonneg_left _ n.le
      rw [exp_le_exp]; linarith
  let cost := (j:ℝ)*(log H+log j+10)-log H+3*log H
  have cn : 0 ≤ cost := add_nonneg P.lo (by linarith)
  have g : (Y+1/Y-cost-1000)*(N s/exp (Y+1/Y)) ≤ α G s := by
    unfold cost
    rw [← sub_sub]
    exact run A
  apply le_trans _ (convert_bound n.le hY cn g)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold cost; linarith

end Local

/-- Adding isolated roots weakens the hypothesis. Keep the two endpoints
and any desired number of the other roots. -/
lemma LocalCap.more {i j : ℕ} {t : ℝ} (h : LocalCap G s i t) (ij : i ≤ j) :
    LocalCap G s j t := by
  intro R sub cnt e
  obtain ⟨a,ha,b,hb,ab,onlyEdge⟩ := e
  have pair : ({a,b} : Finset V) ⊆ R := insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨U,pairU,ur,sz⟩ := exists_subsuperset_card_eq (n:=i+2) pair
    (by rw [card_pair ab.ne]; omega) (by omega)
  have one : SingleEdge G U := ⟨a,pairU (by simp),b,pairU (by simp),ab,
    fun x hx y hy => onlyEdge x (ur hx) y (ur hy)⟩
  apply le_trans _ (h U (ur.trans sub) sz one)
  apply monoA
  intro z hz
  obtain ⟨hs,adj⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hs,fun v hv => adj v (ur hv)⟩

end Discard.Hit
