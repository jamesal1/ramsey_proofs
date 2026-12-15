module

public import Discard.Moments

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

open Law
variable {s} (p : Law s) {q K θ A ε b d : ℝ}

/-- Bounds for a clock step, before specializing the exponential estimates. -/
lemma controlM (hq : 1 ≤ q) (hk : 0 ≤ K) (hb : 0 < b) (hb' : b ≤ 1)
    (hqb : 1 ≤ b*q) (hkb : K*b ≤ 1)
    (hm : p.E (M G) = q * p.E N)
    (ht : p.E (T G) ≤ b^2 * (q * p.E (M G))) :
    let R := p.E (loss G K q N) / p.E (M G)
    0 < p.E N → 0 ≤ R ∧ R ≤ 4 ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ((2+θ)*R-(θ+θ^2+7*b)) * (q*p.E (M G)) ≤ p.E (loss G K q (M G)) := by
  intro R hn
  have hq0 : 0 < q := by linarith
  have mp' : 0 < p.E (M G) := hm.symm ▸ mul_pos hq0 hn
  have eq : R * p.E (M G) = p.E (loss G K q N) := div_mul_cancel₀ _ mp'.ne'
  have hn1 : p.E N ≤ b*p.E (M G) := by
    rw [hm]; nlinarith only [mul_le_mul_of_nonneg_right hqb hn.le]
  have hr : K*b^2 ≤ b := by nlinarith only [mul_le_mul_of_nonneg_right hkb hb.le]
  refine ⟨div_nonneg (p.pos _ fun t _ => ?_) mp'.le, ?_, ?_⟩
  · change 0 ≤ Move G t _ _
    rw [nMove]
    exact sum_nonneg fun i _ => add_nonneg (add_nonneg zero_le_one (dp i)) (rate_pos t hq0 hk i)
  · apply le_of_mul_le_mul_right _ mp'
    rw [eq]
    have hh : K/q * p.E (T G) ≤ b * p.E (M G) := by
      calc
        _ ≤ K/q * (b^2 * (q * p.E (M G))) := by gcongr
        _ = K*b^2*p.E (M G) := by field_simp
        _ ≤ _ := by gcongr
    linarith only [p.meanN G hq0 hk, hh, hm, hn1, mul_le_mul_of_nonneg_right hb' mp'.le]
  · intro θ ht0 ht1
    have hh : (1+3*K)*p.E (T G) ≤ (4*b)*(q*p.E (M G)) := by
      have u : (1+3*K)*b^2 ≤ 4*b := by nlinarith
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+3*K)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right u (by positivity))
    have u := p.meanM G hq0 hk ht0 ht1 hm
    rw [← eq] at u
    have v := mul_le_mul_of_nonneg_right hqb mp'.le
    rw [hm] at u v hh ⊢
    linarith only [u,v,hh]

lemma tick {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 4) (_hb : 0 < b) (hb' : b ≤ 1)
    (hd : 0 < d) (hd' : 100*d ≤ b) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r ≤ d*(R+b) ∧ exp (-r) = 1-d*R := by
  have hu : 0 < 1-d*R := by nlinarith
  refine ⟨-log (1-d*R), neg_nonneg.mpr (log_nonpos hu.le (by nlinarith)), ?_, ?_,
    by rw [neg_neg,exp_log hu]⟩
  · have h := log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [log_inv] at h
    linarith [show (1-d*R)⁻¹ ≤ 2 from (inv_le_iff_one_le_mul₀ hu).mpr (by nlinarith)]
  · have h := log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [log_inv] at h
    apply h.trans
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hu]
    have h2 : d*(R+b)*R ≤ b := by
      calc
        _ ≤ d*(4+1)*4 := by gcongr
        _ ≤ b := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h2 hd.le]

lemma evolve (hq : 1 ≤ q) (hk : 0 ≤ K) (hb : 0 < b) (hb' : b ≤ 1)
    (hqb : 1 ≤ b*q) (hkb : K*b ≤ 1)
    (hm : p.E (M G) = q * p.E N) (hn : 0 < p.E N)
    (ht : p.E (T G) ≤ b^2 * (q * p.E (M G)))
    (hd : 0 < d) (hd' : 100*d ≤ b) (hdn : d * (N s * (2+K*N s^2)) ≤ 1)
    (he : 0 ≤ ε) (hke : 1 ≤ K*ε) (hc : Cap G s A)
    {g : ℝ} (hg : g*q ≤ max (3*q-3*A) ((2-2*ε)*q)) :
    ∃ (p' : Law s) (r : ℝ), 0 ≤ r ∧ r ≤ 1 ∧
      p'.E N = p.E N * exp (-r) ∧
      p'.E (α G) ≤ p.E (α G) - d/q*p.E N ∧
      p'.E (T G) ≤ p.E (T G) * exp (-g*d) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        p'.E (M G) ≤ p.E (M G)*exp (-(2+θ)*r + (θ+θ^2+10*b)*d) := by
  have hq0 : 0 < q := by linarith
  have mp' : 0 < p.E (M G) := by rw [hm]; positivity
  let R := p.E (loss G K q N) / p.E (M G)
  obtain ⟨h0,h1,h2⟩ := controlM G p hq hk hb hb' hqb hkb hm ht hn
  obtain ⟨r,hr,hr',hrb,er⟩ := tick h0 h1 hb hb' hd hd'
  have hc' : d/q*(q*(N s*(2+K*N s^2))) ≤ 1 := by
    rw [← mul_assoc, div_mul_cancel₀ _ hq0.ne']; exact hdn
  refine ⟨p.step G hq hk (show 0 ≤ d/q by positivity) hc', r, hr, hr', ?_, ?_, ?_, ?_⟩
  · rw [step_E,er,hm]; field_simp
  · rw [step_E]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (p.mono (F:=N) (H:=loss G K q (α G)) (fun t _ => alphaMove G t _ (rate_pos t hq0 hk)))
      (by positivity)) _
  · rw [step_E]
    have hp : 0 ≤ p.E (T G) := p.pos _ fun _ _ => tpos
    have u := (mul_le_mul_of_nonneg_right hg hp).trans (p.meanT G hq0 hk he hke hc)
    have v := mul_le_mul_of_nonneg_left u (show 0 ≤ d/q by positivity)
    rw [show d/q*(g*q*p.E (T G)) = g*d*p.E (T G) by field_simp] at v
    linarith only [v,mul_le_mul_of_nonneg_left (add_one_le_exp (-g*d)) hp]
  · intro θ hθ hθ'
    rw [step_E]
    have v := mul_le_mul_of_nonneg_left (h2 θ hθ hθ') (show 0 ≤ d/q by positivity)
    change d/q*(((2+θ)*R-(θ+θ^2+7*b))*(q*p.E (M G))) ≤ _ at v
    rw [show d/q*(((2+θ)*R-(θ+θ^2+7*b))*(q*p.E (M G))) =
        d*((2+θ)*R-(θ+θ^2+7*b))*p.E (M G) by field_simp] at v
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) mp'.le)
    have hj : (2+θ)*r ≤ (2+θ)*d*R + 3*b*d := by
      change r ≤ d*(R+b) at hrb
      linarith only [mul_le_mul_of_nonneg_left hrb (show 0 ≤ 2+θ by positivity),
        mul_le_mul_of_nonneg_right hθ' (show 0 ≤ b*d by positivity)]
    linarith only [v,mul_le_mul_of_nonneg_right hj mp'.le]
end Discard
