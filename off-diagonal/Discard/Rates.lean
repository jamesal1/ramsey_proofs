module

public import Discard.Triangle

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

/-- After paying for the largest overlap from one endpoint, either
the others are small or products of codegrees pay for their excess. -/
lemma overlap {a b c r t K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hK : 0 ≤ K) (htK : 1 ≤ K*t)
    (h1 : r ≤ a+b) (h2 : r ≤ b+c) (h3 : r ≤ c+a) :
    r ≤ 2*t + K*(a*b + b*c + c*a) := by
  by_cases h : t ≤ a
  · have hka : 1 ≤ K*a := htK.trans (by gcongr)
    nlinarith only [h2, ht, mul_le_mul_of_nonneg_right hka hb, mul_le_mul_of_nonneg_right hka hc,
      show 0 ≤ K*(b*c) by positivity]
  by_cases h' : t ≤ b
  · have hkb : 1 ≤ K*b := htK.trans (by gcongr)
    nlinarith only [h3, ht, mul_le_mul_of_nonneg_right hkb ha, mul_le_mul_of_nonneg_right hkb hc,
      show 0 ≤ K*(c*a) by positivity]
  linarith [show 0 ≤ K*(a*b + b*c + c*a) by positivity]

def rate (K q : ℝ) (i : V) := max (q - deg G s i) 0 + K / q * row G s i
def Cap (A : ℝ) := ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → co G s i j ≤ A

theorem trates {K q ε A : ℝ} (hq : 0 < q) (hk : 0 ≤ K) (he : 0 ≤ ε) (hke : 1 ≤ K*ε)
    (hc : Cap G s A) :
    max (3*q - 3*A) ((2-2*ε)*q) * T G s ≤ Move G s (rate G s K q) (T G) := by
  let F := fun i j k => K/q * (row G s i - co G s i j * co G s i k)
  let b := max (3*q - 3*A) ((2-2*ε)*q)
  have point (i j k : V) (hi : i ∈ s) (hj : j ∈ s) (hl : k ∈ s) :
      tri G i j k * (b + F i j k + F j k i + F k i j) ≤
        tri G i j k * hazard G s (rate G s K q) i j k := by
    by_cases h1 : G.Adj i j
    case neg => simp [tri,a,h1]
    by_cases h2 : G.Adj i k
    case neg => simp [tri,a,h2]
    by_cases h3 : G.Adj j k
    case neg => simp [tri,a,h3]
    apply mul_le_mul_of_nonneg_left _ (tp _ _ _)
    apply le_trans _ (hazard_lb G s _ i j k)
    let D := fun u => deg G s u + max (q - deg G s u) 0
    have hd (u) : q ≤ D u := by unfold D; linarith [le_max_left (q-deg G s u) 0]
    have hd' (u w) : co G s u w ≤ D u :=
      (c_le u w).trans (le_add_of_nonneg_right (le_max_right _ _))
    have hov := overlap (cp (G:=G) (s:=s) i j) (cp (G:=G) (s:=s) j k) (cp (G:=G) (s:=s) k i)
      (r:=2*q - (D i+D j+D k) + (co G s i j + co G s j k + co G s k i))
      (show 0 ≤ ε*q by positivity) (show 0 ≤ K/q by positivity)
      (by rw [show K/q*(ε*q) = K*ε by field_simp]; exact hke)
      (by linarith [hd i,hd j,hd' k i]) (by linarith [hd j,hd k,hd' i j])
      (by linarith [hd k,hd i,hd' j k])
    have hb : b ≤ D i+D j+D k - (co G s i j + co G s j k + co G s k i) +
        K/q*(co G s i j * co G s j k + co G s j k * co G s k i + co G s k i * co G s i j) := by
      apply max_le
      · have hp : 0 ≤ K/q*(co G s i j * co G s j k + co G s j k * co G s k i + co G s k i * co G s i j) :=
          mul_nonneg (by positivity) (add_nonneg (add_nonneg (mul_nonneg (cp _ _) (cp _ _))
            (mul_nonneg (cp _ _) (cp _ _))) (mul_nonneg (cp _ _) (cp _ _)))
        linarith [hd i,hd j,hd k,hc i hi j hj h1,hc j hj k hl h3,hc k hl i hi h2.symm]
      · linarith
    unfold F rate
    rw [csymm i k,csymm j i,csymm k j]
    unfold D at hb
    linarith only [hb]
  rw [tMove]
  have hs : total G s (fun i j k => b + F i j k + F j k i + F k i j) ≤
      total G s (hazard G s (rate G s K q)) :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hl => point i j k hi hj hl
  have hh : 0 ≤ total G s F := charge G s K q hk hq
  have h0 : total G s (fun _ _ _ => b) = b*T G s := by
    unfold total T; simp only [row_eq, ← sum_mul]; ring
  have hcy := cyclic G s F
  have hc2 := cyclic G s (fun i j k => F j k i)
  have heq : total G s (fun i j k => b + F i j k + F j k i + F k i j) =
      total G s (fun _ _ _ => b) + total G s F + total G s (fun i j k => F j k i) +
      total G s (fun i j k => F k i j) := by simp only [total,mul_add,sum_add_distrib]
  change b * T G s ≤ _
  rw [heq,h0,hc2,hcy] at hs
  linarith only [hh,hs]
end Discard
