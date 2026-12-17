module

public import Discard.CliqueHierarchy
public import Discard.CrossEntropy

/-! Finite estimates for the signed posterior calculation. The process and
the Ramsey comparison in centered-hits.md are still mathematical drafts. -/

@[expose] public section
noncomputable section
open Finset Real Filter

namespace Discard.CenteredHits
variable {ι : Type} (s : Finset ι) (w F : ι → ℝ) {q u : ℝ}

/-- Conditional hit variance. The error is the first moment above the cap,
which suffices since a hit fraction is at most one. -/
theorem variance (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (mean : ∑ i ∈ s, w i * F i = q) (hn : ∀ i ∈ s, 0 ≤ F i) (hu : ∀ i ∈ s, F i ≤ 1) :
    ∑ i ∈ s, w i * (F i - q)^2 ≤ q * (u - q) +
      ∑ i ∈ s, w i * max (F i - u) 0 := by
  have point (i : ι) (hi : i ∈ s) :
      w i * (F i - q)^2 ≤ (u - 2*q)*(w i*F i) + q^2*w i +
        w i * max (F i - u) 0 := by
    have b : F i * (F i - u) ≤ max (F i - u) 0 := by
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hn i hi)).trans
        (mul_le_of_le_one_left (le_max_right _ _) (hu i hi))
    linarith only [mul_le_mul_of_nonneg_left b (hw i hi)]
  have h := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, mass, mean] at h
  linarith

/-- The signed empirical mean preserves the centering identity. The mean
of its clipping bias is charged only at rate q. -/
theorem center (g tail : ι → ℝ)
    (mean : ∑ i ∈ s, w i * (g i - tail i) = 0) :
    ∑ i ∈ s, w i * F i * g i =
      (∑ i ∈ s, w i * (F i - q) * g i) + q * ∑ i ∈ s, w i * tail i := by
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ i ∈ s, (w i * (F i - q) * g i + q * (w i * tail i)) +
        q * ∑ i ∈ s, w i * (g i - tail i) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [mean, mul_zero, add_zero]

/-- The centered hit on a deleted page costs u*f. On the surviving
fraction we can use the quadratic gap of the concave page potential. -/
theorem page {c g f y z δ : ℝ} (hc : |c| ≤ u) (hg : |g| ≤ 1)
    (hm : |g| ≤ y + z) (hz : 0 ≤ z) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hd : 0 < δ) :
    c*g ≤ u*(f+z) + (1-f)*(δ*y^2 + u^2/(4*δ)) := by
  have hp := (abs_nonneg c).trans hc
  have clip : c*g ≤ u*|g| := by
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have young : u*y ≤ δ*y^2 + u^2/(4*δ) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4*δ)]
    linarith only [sq_nonneg (2*δ*y-u)]
  have a : c*g ≤ u := clip.trans (mul_le_of_le_one_right hp hg)
  have b := clip.trans (mul_le_mul_of_nonneg_left hm hp)
  linarith only [mul_le_mul_of_nonneg_left a hf,
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hf'),
    mul_le_mul_of_nonneg_left young (sub_nonneg.mpr hf'),
    mul_nonneg (mul_nonneg hp hf) hz]

open Discard.Hit.Info

/-- Shift by τ to allow a zero posterior after the move. The absolute
change is clipped on both sides before using the entropy gap. -/
theorem shifted_gap {x y τ : ℝ} (ht : 0 < τ) (hx : τ ≤ x) (hy : 0 ≤ y) :
    x * min 1 |1-y/x| ^ 2 ≤ 64 * gap (x+τ) (y+τ) := by
  have xp := ht.trans_le hx
  have hp : 0 < x+τ := by positivity
  have d : min 1 |1-y/x| ≤ 2 * |clip (x+τ) (y+τ)| := by
    unfold clip
    rcases le_total ((y+τ)/(x+τ)) 2 with h|h
    · rw [min_eq_left h]
      refine (min_le_right _ _).trans ?_
      rw [show 1-y/x = (x-y)/x by field_simp,
          show 1-(y+τ)/(x+τ) = (x-y)/(x+τ) by field_simp; ring,
          abs_div,abs_div,abs_of_pos xp,abs_of_pos hp]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg (x-y))]
    · rw [min_eq_right h]
      exact (min_le_left _ _).trans (by norm_num)
  have sq := pow_le_pow_left₀ (le_min zero_le_one (abs_nonneg _)) d 2
  rw [mul_pow,sq_abs] at sq
  have t : 0 ≤ tail (x+τ) (y+τ) := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left sq xp.le, score hp (add_pos_of_nonneg_of_pos hy ht),
    mul_nonneg hp.le t, mul_nonneg ht.le (sq_nonneg (clip (x+τ) (y+τ)))]

/-- Powers of A = Hp, with n additional ranks beyond two. -/
def exponent : ℕ → ℝ
  | 0 => 2
  | n+1 => (4 + 2*exponent n)/3

def cutoff (n : ℕ) : ℝ := exponent n / (1+2*exponent n)

theorem exponent_formula (n : ℕ) : exponent n = 4 - 2*(2/3)^n := by
  induction n with
  | zero => norm_num [exponent]
  | succ n ih => rw [exponent,ih,pow_succ]; ring

theorem rank_six : cutoff 4 = 292/665 ∧ 7/16 < cutoff 4 := by
  norm_num [cutoff,exponent]

theorem cutoff_limit : Tendsto cutoff atTop (nhds (4/9)) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  have e : Tendsto exponent atTop (nhds 4) := by
    simp only [funext exponent_formula]
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).sub (a.const_mul 2)
  unfold cutoff
  convert e.div ((tendsto_const_nhds (x:=(1:ℝ))).add (e.const_mul 2))
    (by norm_num) using 2
  norm_num

end Discard.CenteredHits
