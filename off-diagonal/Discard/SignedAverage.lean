module

public import Discard.SignedDrift

/-! Average the signed estimate under an arbitrary law of subsets.
The hit only has to vanish on survivors, so forced cleanup is allowed. -/
@[expose] public section
noncomputable section
open Finset Real Discard.Hit Discard.Hit.Sample Discard.Hit.Info
open scoped Classical
namespace Discard.CenteredHits
open Five Law
set_option maxHeartbeats 2600000
variable {V E : Type} [Fintype E] {s : Finset V} {k : ℕ}
variable {q u β D B γ ε δ a B' C C' : ℝ} {x : E → ℝ} {A : V → E → ℝ}
variable {h : Finset V → V → ℝ} {p : Law s} {Y : Finset V → E → ℝ}

lemma fee_avg (pn : p.E unit = 1) (he : ∀ v ∈ s, p.E (fun w => h w v) = q)
    (f : V → ℝ) (u b D : ℝ) :
    p.E (fun w => ∑ v ∈ s, f v * fee q u b D (h w v)) =
      (∑ v ∈ s, f v)*fee q u b D q := by
  rw [expect_sum p s (fun v w => f v*fee q u b D (h w v)),sum_mul]
  refine sum_congr rfl fun v hv => ?_
  unfold fee
  rw [Emul,Eadd,Eadd,Emul,he v hv,Econst pn,E_div,Eadd,Emul,he v hv,Econst pn]

/-- The sampling part of the price is proportional to q*(u-q), where
u is the diffuse hit cap. At u = q the variance charge vanishes. -/
theorem signed_drift (pn : p.E unit = 1)
    (he : ∀ v ∈ s, p.E (fun w => h w v) = q)
    (hn : ∀ w ⊆ s, ∀ v ∈ s, 0 ≤ h w v) (hu : ∀ w ⊆ s, ∀ v ∈ s, h w v ≤ 1)
    (hz : ∀ w ⊆ s, ∀ v ∈ w, h w v = 0)
    (mean : ∀ e, p.E (fun w => Y w e) = x e)
    (xp : ∀ e, 0 < x e) (yp : ∀ w ⊆ s, ∀ e, 0 < Y w e)
    (xu : Info.mass x ≤ 1) (yu : ∀ w ⊆ s, Info.mass (Y w) ≤ 1)
    (an : ∀ v ∈ s, ∀ e, 0 ≤ A v e) (au : ∀ v ∈ s, ∀ e, A v e ≤ 1)
    (cap : ∀ e, ∑ v ∈ s, A v e ≤ 2*B)
    (xw : ∀ v ∈ s, 0 < wt (A v) x)
    (yw : ∀ w ⊆ s, ∀ v ∈ s, 0 < wt (A v) (Y w))
    (bound : ∀ v ∈ s, -β*log (wt (A v) x) ≤ 1/10)
    (bp : 0 < β) (bu : β ≤ 1/10) (hk : 0 < k) (qn : 0 ≤ q) (qs : q ≤ 1/2)
    (qu : q ≤ u) (dp : 0 < D) (qd : q ≤ D) (ud : u+q ≤ D/k)
    (sp : 0 < δ) (ep : 0 ≤ ε)
    (test : Diffuse p h u (q*ε) δ)
    (dom : ∀ v ∈ s, (wt (A v) x)⁻¹ ≤ a) (small : 2*a^k ≤ δ*(B*ε))
    (bl : 0 < B) (next : (1-q)*B ≤ B') (price : 128*(D/k) ≤ γ)
    (slide : 8*fee q u (β/32) D q ≤ C'-C) :
    p.E (fun w => Info.risk A β γ B' C' w (Y w)) ≤ Info.risk A β γ B C s x + 20*q*ε := by
  have dn (v) (hv : v ∈ s) :=
    deriv_bound (xw v hv) (bounded _ (au v hv) xp xu) bp bu (bound v hv)
  have wn (v) (hv : v ∈ s) : 0 ≤ weightsAt A β x v :=
    mul_nonneg (dn v hv).1 (xw v hv).le
  have wu (v) (hv : v ∈ s) : weightsAt A β x v ≤ 2*wt (A v) x :=
    mul_le_mul_of_nonneg_right (dn v hv).2 (xw v hv).le
  have exc := exceptional (w:=weightsAt A β x) (P:=draws A x) (prior:=x)
    wn
    (fun v hv e => mul_nonneg (inv_nonneg.mpr (xw v hv).le) (mul_nonneg (an v hv e) (xp e).le))
    (fun v hv => draw_sum (xw v hv)) (fun e => (xp e).le) xu
    (by positivity : 0 ≤ B*ε) (mul_nonneg qn ep) qn sp
    (a:=a) (k:=k) (fun v hv e => mul_le_mul (dom v hv)
      (mul_le_of_le_one_left (xp e).le (au v hv e)) (mul_nonneg (an v hv e) (xp e).le)
      ((inv_nonneg.mpr (xw v hv).le).trans (dom v hv)))
    (fun v hv => le_trans (mul_le_mul_of_nonneg_right
      ((wu v hv).trans (mul_le_of_le_one_right (by norm_num) (bounded _ (au v hv) xp xu)))
      (pow_nonneg ((inv_nonneg.mpr (xw v hv).le).trans (dom v hv)) k)) small)
    he hn hu test
  have ms : (∑ v ∈ s, weightsAt A β x v) ≤ 4*B*Info.mass x := by
    have z := sum_le_sum wu
    rw [← mul_sum] at z
    linarith only [z,Info.total cap (fun e => (xp e).le)]
  have ms' := ms.trans (mul_le_of_le_one_right (by positivity) xu)
  have z := p.mono (F:=fun w => bookSum A β w (Y w))
    (H:=fun w => bookSum A β s x - (∑ v ∈ s, Info.page β (wt (A v) x)*h w v)
      + (1-q)*Info.slope A s β x (Y w)
      + (∑ v ∈ s, weightsAt A β x v * fee q u (β/32) D (h w v))
      + 64*(D/k)*B*(∑ e, gap (x e) (Y w e)) +
      2*rare s (weightsAt A β x) (draws A x) k (h w) u)
    (fun w hw => signed_move hw (hn w hw) (hu w hw) (hz w hw)
      xp (yp w hw) xu (yu w hw) an au cap xw (yw w hw) bound bp bu hk qn qu dp qd ud)
  rw [Eadd,Eadd,Eadd,Eadd,Esub,Econst pn,weighted p (fun v => Info.page β (wt (A v) x)) h he,
    Emul,Eslope pn mean,fee_avg pn he,Emul,Egap pn mean,Emul] at z
  have entp : 0 ≤ entropy x - p.E (fun w => entropy (Y w)) := by
    rw [← Egap pn mean]
    exact p.pos _ fun w hw => sum_nonneg fun e _ => Info.nn (xp e) (yp w hw e)
  have pos : 0 ≤ bookSum A β s x := sum_nonneg fun v hv =>
    (xw v hv).le.trans (page_lo bp.le (xw v hv) (bounded _ (au v hv) xp xu))
  have b2 : B ≤ 2*B' := by nlinarith
  have b' : 0 < B' := by linarith
  have mpos : 0 ≤ Info.mass x := sum_nonneg fun e _ => (xp e).le
  have coef : 64*(D/k)*B ≤ B'*γ := by
    linarith only [mul_le_mul_of_nonneg_right b2 (show 0 ≤ D/k by positivity),
      mul_le_mul_of_nonneg_left price b'.le]
  have fp : 0 ≤ fee q u (β/32) D q := by
    rw [fee_mean]
    have := qn.trans qu
    have := sub_nonneg.mpr qu
    positivity
  have l : 4*fee q u (β/32) D q * B ≤ B'*(C'-C) := by
    linarith only [mul_le_mul_of_nonneg_left slide b'.le,
      mul_le_mul_of_nonneg_right b2 fp]
  have q1 : (1-q)*bookSum A β s x ≤ B'*(bookSum A β s x/B) := by
    have v := mul_le_mul_of_nonneg_right next (div_nonneg pos bl.le)
    rwa [mul_assoc,mul_div_cancel₀ _ bl.ne'] at v
  unfold Info.risk
  rw [Esub,Eadd,E_div,Emul,Emul,Emass mean]
  apply le_of_mul_le_mul_left _ b'
  rw [mul_sub,mul_add,mul_div_cancel₀ _ b'.ne']
  unfold bookSum at z q1 ⊢
  linarith only [z,exc,q1,mul_le_mul_of_nonneg_right ms' (mul_nonneg qn ep),
    mul_le_mul_of_nonneg_right coef entp,mul_le_mul_of_nonneg_right l mpos,
    mul_le_mul_of_nonneg_right ms fp, mul_le_mul_of_nonneg_right b2 (mul_nonneg qn ep)]

end Discard.CenteredHits
