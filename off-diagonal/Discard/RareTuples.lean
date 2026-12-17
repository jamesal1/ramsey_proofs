module

public import Discard.MarkSample

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

namespace Sample

variable {E : Type} [Fintype E] {k : ℕ}
variable {p : Law s} {h : Finset V → V → ℝ} {d u ε δ : ℝ}

/-- A diffuse page measure is unlikely to lose more than fraction u. -/
def Diffuse (p : Law s) (h : Finset V → V → ℝ) (u ε δ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v ∈ s, 0 ≤ f v) → (∑ v ∈ s, f v) ≤ 1 →
    (∀ v ∈ s, f v ≤ δ) →
    p.E (fun w => if u < ∑ v ∈ s, f v * h w v then (1:ℝ) else 0) ≤ ε

lemma expect_sum {ι : Type} (p : Law s) (I : Finset ι) (f : ι → Finset V → ℝ) :
    p.E (fun w => ∑ i ∈ I, f i w) = ∑ i ∈ I, p.E (f i) := by
  rw [← map_sum]; congr 1; ext; simp

lemma weighted (p : Law s) (f : V → ℝ) (h : Finset V → V → ℝ)
    (mean : ∀ v ∈ s, p.E (fun w => h w v) = d) :
    p.E (fun w => ∑ v ∈ s, f v * h w v) = (∑ v ∈ s, f v)*d := by
  rw [expect_sum p s (fun v w => f v*h w v),sum_mul]
  refine sum_congr rfl fun v hv => ?_
  change p.E (f v • (fun w => h w v)) = _
  rw [map_smul,mean v hv,smul_eq_mul]

lemma threshold {f : V → ℝ} {b : ℝ}
    (hp : ∀ v ∈ s, 0 ≤ f v) (atom : ∀ v ∈ s, f v ≤ δ*b)
    (bp : 0 ≤ b) (ep : 0 ≤ ε) (dp : 0 ≤ d) (sp : 0 < δ)
    (mean : ∀ v ∈ s, p.E (fun w => h w v) = d)
    (hn : ∀ w ⊆ s, ∀ v ∈ s, 0 ≤ h w v)
    (hu : ∀ w ⊆ s, ∀ v ∈ s, h w v ≤ 1) (test : Diffuse p h u ε δ) :
    p.E (fun w => if u * (∑ v ∈ s, f v) < ∑ v ∈ s, f v*h w v then
      ∑ v ∈ s, f v*h w v else 0) ≤ (∑ v ∈ s, f v)*ε + b*d := by
  let m := ∑ v ∈ s, f v
  have mp : 0 ≤ m := sum_nonneg hp
  rcases le_total m b with small|big
  · refine le_add_of_nonneg_of_le (mul_nonneg mp ep) ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right small dp)
    unfold m
    rw [← weighted p f h mean]
    refine p.mono fun w hw => ?_
    split
    · exact le_rfl
    · exact sum_nonneg fun v hv => mul_nonneg (hp v hv) (hn w hw v hv)
  rcases mp.eq_or_lt with zero|pos
  · apply le_add_of_le_of_nonneg _ (by positivity)
    change _ ≤ m*ε
    rw [← zero,zero_mul]
    apply le_trans (b:=p.E (fun w => ∑ v ∈ s, f v*h w v))
    · refine p.mono fun w hw => ?_
      split
      · exact le_rfl
      · exact sum_nonneg fun v hv => mul_nonneg (hp v hv) (hn w hw v hv)
    rw [weighted p f h mean,show (∑ v ∈ s, f v) = 0 from zero.symm,zero_mul]
  let g := fun v => m⁻¹*f v
  have gp (v) (hv : v ∈ s) := mul_nonneg (inv_nonneg.mpr mp) (hp v hv)
  have gm : (∑ v ∈ s, g v) ≤ 1 := by
    unfold g; rw [← mul_sum]; exact (inv_mul_cancel₀ pos.ne').le
  have gl (v) (hv : v ∈ s) : g v ≤ δ := by
    rw [show g v = f v/m by unfold g; ring,div_le_iff₀ pos]
    exact (atom v hv).trans (mul_le_mul_of_nonneg_left big sp.le)
  apply le_add_of_le_of_nonneg _ (mul_nonneg bp dp)
  apply le_trans _ (mul_le_mul_of_nonneg_left (test g gp gm gl) mp)
  rw [← smul_eq_mul m,← map_smul]
  apply p.mono
  intro w hw
  change (if u*m < ∑ v ∈ s, f v*h w v then _ else _) ≤
    m*(if u < ∑ v ∈ s, g v*h w v then (1:ℝ) else 0)
  have e : (∑ v ∈ s, g v*h w v) = (∑ v ∈ s, f v*h w v)/m := by
    simp only [g,mul_assoc,← mul_sum]; rw [inv_mul_eq_div]
  simp only [e,lt_div_iff₀ pos]
  split
  · rw [mul_one]; exact sum_le_sum fun v hv => mul_le_of_le_one_right (hp v hv) (hu w hw v hv)
  · simp

lemma exceptional {w : V → ℝ} {P : V → E → ℝ} {prior : E → ℝ} {a b : ℝ}
    (hw : ∀ v ∈ s, 0 ≤ w v) (hp : ∀ v ∈ s, ∀ e, 0 ≤ P v e)
    (pn : ∀ v ∈ s, ∑ e, P v e = 1) (pi0 : ∀ e, 0 ≤ prior e) (pi1 : ∑ e, prior e ≤ 1)
    (bp : 0 ≤ b) (ep : 0 ≤ ε) (dp : 0 ≤ d) (sp : 0 < δ)
    (dom : ∀ v ∈ s, ∀ e, P v e ≤ a*prior e)
    (small : ∀ v ∈ s, w v*a^k ≤ δ*b)
    (mean : ∀ v ∈ s, p.E (fun w => h w v) = d)
    (hn : ∀ w ⊆ s, ∀ v ∈ s, 0 ≤ h w v)
    (hu : ∀ w ⊆ s, ∀ v ∈ s, h w v ≤ 1) (test : Diffuse p h u ε δ) :
    p.E (fun z => rare s w P k (h z) u) ≤ (∑ v ∈ s, w v)*ε + b*d := by
  have agg (t : Seq E k) :
      p.E (fun z => if u*mass s w P k t < load s w P k (h z) t then load s w P k (h z) t else 0)
        ≤ mass s w P k t * ε + b*prob prior k t*d := by
    refine threshold (f:=fun v => w v * prob (P v) k t)
      (fun v hv => mul_nonneg (hw v hv) (nn (hp v hv) _ _)) ?_
      (mul_nonneg bp (nn pi0 _ _)) ep dp sp mean hn hu test
    intro v hv
    refine le_trans (mul_le_mul_of_nonneg_left (dominated (hp v hv) (dom v hv) k t) (hw v hv)) ?_
    rw [← mul_assoc,← mul_assoc δ]
    exact mul_le_mul_of_nonneg_right (small v hv) (nn pi0 _ _)
  unfold rare
  rw [expect_sum p univ (fun t z => if u*mass s w P k t < load s w P k (h z) t then
    load s w P k (h z) t else 0)]
  refine le_trans (sum_le_sum fun t _ => agg t) ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,power]
  have e : (∑ t, mass s w P k t) = ∑ v ∈ s, w v := by
    unfold mass; rw [sum_comm]
    exact sum_congr rfl fun v hv => by rw [← mul_sum,norm (pn v hv),mul_one]
  rw [e]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right bp (pow_le_one₀ (sum_nonneg fun e _ => pi0 e) pi1)) dp)

end Sample
end Discard.Hit
