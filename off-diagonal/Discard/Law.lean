module

public import Discard.Alpha

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

/-- Positive linear functional supported on induced subsets of the initial set.
The normalization cancels in ratios, so we need no measure theory. -/
structure Law (s : Finset V) where
  E : (Finset V → ℝ) →ₗ[ℝ] ℝ
  pos : ∀ f, (∀ t ⊆ s, 0 ≤ f t) → 0 ≤ E f

namespace Law
variable {s} (p : Law s)
def start (s : Finset V) : Law s where
  E := LinearMap.proj s
  pos _ hf := hf s Subset.rfl

theorem mono {F H : Finset V → ℝ} (h : ∀ t ⊆ s, F t ≤ H t) : p.E F ≤ p.E H := by
  have := p.pos (H - F) fun t ht => sub_nonneg.mpr (h t ht)
  rwa [map_sub,sub_nonneg] at this

theorem avg {F H : Finset V → ℝ} {c : ℝ} (h : ∀ t ⊆ s, c * F t ≤ H t) :
    c * p.E F ≤ p.E H := by
  simpa using p.mono (F:=c • F) (H:=H) h

def loss (K q : ℝ) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun F t := Move G t (rate G t K q) F
  map_add' F H := by
    funext t; simp only [Pi.add_apply, Move, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  map_smul' c F := by
    funext t; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Move, mul_sum]
    exact sum_congr rfl fun i _ => by ring

variable {G} {q K τ : ℝ}
lemma rate_pos (t : Finset V) (hq : 0 < q) (hk : 0 ≤ K) (i : V) : 0 ≤ rate G t K q i :=
  add_nonneg (le_max_right _ _) (mul_nonneg (by positivity) (rp _))

lemma rate_cap (t : Finset V) (ht : t ⊆ s) (hq : 1 ≤ q) (hk : 0 ≤ K) :
    ∑ i ∈ t, (1 + rate G t K q i) ≤ q * (N s * (2 + K * N s ^ 2)) := by
  have hnt : N t ≤ N s := Nat.cast_le.mpr (card_le_card ht)
  have hns : 0 ≤ N s := by unfold N; positivity
  have hq' : 0 < q := by linarith
  have he : K/q ≤ K := div_le_self hk hq
  calc
    _ ≤ ∑ _ ∈ t, (q * (2 + K * N s ^ 2)) := by
      refine sum_le_sum fun i _ => ?_
      have hd : max (q-deg G t i) 0 ≤ q := max_le (sub_le_self _ (dp i)) hq'.le
      have hr : (K/q)*row G t i ≤ K*N s^2 := by
        apply mul_le_mul he _ (rp i) hk
        exact (r_le i).trans (by gcongr; unfold N; positivity)
      unfold rate
      nlinarith only [hr, hd, hq, mul_le_mul_of_nonneg_right hq (show 0 ≤ K*N s^2 by positivity)]
    _ = N t * (q * (2 + K * N s ^ 2)) := by simp [N]
    _ ≤ _ := by rw [mul_left_comm q]; gcongr

def step (G : SimpleGraph V) (hq : 1 ≤ q) (hk : 0 ≤ K) (hp : 0 ≤ τ)
    (hc : τ * (q * (N s * (2 + K * N s ^ 2))) ≤ 1) : Law s where
  E := p.E.comp (LinearMap.id - τ • loss G K q)
  pos F hF := by
    apply p.pos
    intro t ht
    change 0 ≤ F t - τ * Move G t (rate G t K q) F
    apply sub_nonneg.mpr
    calc
      _ ≤ τ * ∑ i ∈ t, (1 + rate G t K q i) * F t := by
        apply mul_le_mul_of_nonneg_left _ hp
        refine sum_le_sum fun i _ => ?_
        have hr := rate_pos (G:=G) t (show 0 < q by linarith) hk i
        have hd := hF (drop G t i) ((filter_subset _ _).trans ht)
        have he := hF (del t i) ((filter_subset _ _).trans ht)
        nlinarith only [hd, mul_nonneg hr he]
      _ ≤ F t := by
        rw [← sum_mul, ← mul_assoc]
        exact mul_le_of_le_one_left (hF _ ht) ((mul_le_mul_of_nonneg_left
          (rate_cap (G:=G) t ht hq hk) hp).trans hc)

theorem step_E (G : SimpleGraph V) (hq : 1 ≤ q) (hk : 0 ≤ K) (hp : 0 ≤ τ)
    (hc : τ * (q * (N s * (2 + K * N s ^ 2))) ≤ 1) (F : Finset V → ℝ) :
    (p.step G hq hk hp hc).E F = p.E F - τ * p.E (loss G K q F) := by
  change p.E (F - τ • loss G K q F) = _
  simp

theorem turan (G : SimpleGraph V) {c : ℝ} (hc : 0 < c) :
    p.E N ≤ (1+c)*p.E (α G) + (1/c)*p.E (M G) := by
  simpa using p.mono (F:=N) (H:=(1+c) • α G + (1/c) • M G) (fun t _ => greedy G t hc)

end Law
end Discard
