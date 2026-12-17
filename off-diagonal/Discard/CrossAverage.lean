module

public import Discard.CrossDrift

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

namespace Info
open Sample

variable {E : Type} [Fintype E] {x y : E → ℝ} {A : V → E → ℝ}
variable {u b D β γ B C d q : ℝ} {k : ℕ} {p : Law s}

variable {Y : Finset V → E → ℝ} {ε δ a B' C' : ℝ}

lemma E_div (p : Law s) (f : Finset V → ℝ) (a : ℝ) :
    p.E (fun w => f w/a) = p.E f/a := by
  simp only [div_eq_inv_mul,Emul]

lemma Emass (mean : ∀ e, p.E (fun w => Y w e) = x e) :
    p.E (fun w => mass (Y w)) = mass x := by
  unfold mass
  rw [expect_sum p univ (fun e w => Y w e)]
  exact sum_congr rfl fun e _ => mean e

lemma Ewt (mean : ∀ e, p.E (fun w => Y w e) = x e) (a : E → ℝ) :
    p.E (fun w => wt a (Y w)) = wt a x := by
  unfold wt
  rw [expect_sum p univ (fun e w => a e * Y w e)]
  exact sum_congr rfl fun e _ => by rw [Emul,mean]

lemma drift (pn : p.E unit = 1) (step : Transition G s q d p) (qp : 0 < q)
    (mean : ∀ e, p.E (fun w => Y w e) = x e)
    (xp : ∀ e, 0 < x e) (yp : ∀ w ⊆ s, ∀ e, 0 < Y w e)
    (xu : mass x ≤ 1) (yu : ∀ w ⊆ s, mass (Y w) ≤ 1)
    (an : ∀ v ∈ s, ∀ e, 0 ≤ A v e) (au : ∀ v ∈ s, ∀ e, A v e ≤ 1)
    (cap : ∀ e, ∑ v ∈ s, A v e ≤ 2*B)
    (xw : ∀ v ∈ s, 0 < wt (A v) x)
    (yw : ∀ w ⊆ s, ∀ v ∈ s, 0 < wt (A v) (Y w))
    (bound : ∀ v ∈ s, -β*log (wt (A v) x) ≤ 1/10)
    (bp : 0 < β) (bu : β ≤ 1/10) (hk : 0 < k) (up : 0 ≤ u)
    (dp : 0 < D) (ud : u ≤ D/k)
    (sp : 0 < δ) (ep : 0 ≤ ε) (hp : 0 ≤ d) (hs : d ≤ 1/2)
    (test : Diffuse p (Sample.hit G s q) u (d*ε) δ)
    (dom : ∀ v ∈ s, (wt (A v) x)⁻¹ ≤ a) (small : a^k ≤ δ*(B*ε))
    (bl : 0 < B) (next : (1-d)*B ≤ B') (price : 128*(D/k) ≤ γ)
    (slide : 8*d*(u/(β/16)+u/D) ≤ C'-C) :
    p.E (fun w => risk A β γ B' C' w (Y w)) ≤ risk A β γ B C s x + 12*d*ε := by
  let h := Sample.hit G s q
  have hn (w : Finset V) (_ : w ⊆ s) (v : V) (_ : v ∈ s) : 0 ≤ h w v :=
    (hit_bounds G s qp w v).1
  have hu (w : Finset V) (_ : w ⊆ s) (v : V) (_ : v ∈ s) : h w v ≤ 1 :=
    (hit_bounds G s qp w v).2
  have he := hit_mean step qp
  have exc := exceptional (w:=weights A x) (P:=draws A x) (prior:=x)
    (fun v hv => (xw v hv).le)
    (fun v hv e => mul_nonneg (inv_nonneg.mpr (xw v hv).le) (mul_nonneg (an v hv e) (xp e).le))
    (fun v hv => draw_sum (xw v hv)) (fun e => (xp e).le) xu
    (by positivity : 0 ≤ B*ε) (mul_nonneg hp ep) hp sp
    (a:=a) (k:=k) (fun v hv e => mul_le_mul (dom v hv)
      (mul_le_of_le_one_left (xp e).le (au v hv e)) (mul_nonneg (an v hv e) (xp e).le)
      ((inv_nonneg.mpr (xw v hv).le).trans (dom v hv)))
    (fun v hv => (mul_le_of_le_one_left (pow_nonneg
      ((inv_nonneg.mpr (xw v hv).le).trans (dom v hv)) k)
      (bounded _ (au v hv) xp xu)).trans small)
    he hn hu test
  have ms := total cap (fun e => (xp e).le)
  have ms' := ms.trans (mul_le_of_le_one_right (by positivity) xu)
  unfold weights at exc
  have z := p.mono (F:=fun w => bookSum A β w (Y w))
    (H:=fun w => bookSum A β s x - (∑ v ∈ s, page β (wt (A v) x)*h w v)
      + slope A s β x (Y w) + 2*(u/(β/16)+u/D)*(∑ v ∈ s, wt (A v) x*h w v)
      + 64*(D/k)*B*(∑ e, gap (x e) (Y w e)) +
      2*rare s (weights A x) (draws A x) k (h w) u)
    (fun w hw => move hw (hn w hw) (hu w hw) (fun v hv => by simp [h,Sample.hit,hv])
      xp (yp w hw) xu (yu w hw) an au cap xw (yw w hw) bound bp bu hk up dp ud)
  rw [Eadd,Eadd,Eadd,Eadd,Esub,Econst pn,weighted p (fun v => page β (wt (A v) x)) h he,
    Eslope pn mean,Emul,weighted p (fun v => wt (A v) x) h he,Emul,Egap pn mean,Emul] at z
  have entp : 0 ≤ entropy x - p.E (fun w => entropy (Y w)) := by
    rw [← Egap pn mean]; exact p.pos _ fun w hw => sum_nonneg fun e _ => nn (xp e) (yp w hw e)
  have pos : 0 ≤ bookSum A β s x := sum_nonneg fun v hv =>
    (xw v hv).le.trans (page_lo bp.le (xw v hv) (bounded _ (au v hv) xp xu))
  have b2 : B ≤ 2*B' := by nlinarith
  have b' : 0 < B' := by linarith
  have mpos : 0 ≤ mass x := sum_nonneg fun e _ => (xp e).le
  have coef : 64*(D/k)*B ≤ B'*γ := by
    linarith only [mul_le_mul_of_nonneg_right b2 (show 0 ≤ D/k by positivity),
      mul_le_mul_of_nonneg_left price b'.le]
  have l : 4*(u/(β/16)+u/D)*d*B ≤ B'*(C'-C) := by
    linarith only [mul_le_mul_of_nonneg_left slide b'.le,
      mul_le_mul_of_nonneg_left b2 (show 0 ≤ (u/(β/16)+u/D)*d by positivity)]
  have q1 : (1-d)*bookSum A β s x ≤ B'*(bookSum A β s x/B) := by
    have v := mul_le_mul_of_nonneg_right next (div_nonneg pos bl.le)
    rwa [mul_assoc,mul_div_cancel₀ _ bl.ne'] at v
  unfold risk
  rw [Esub,Eadd,E_div,Emul,Emul,Emass mean]
  apply le_of_mul_le_mul_left _ b'
  rw [mul_sub,mul_add,mul_div_cancel₀ _ b'.ne']
  unfold bookSum at z q1 ⊢
  unfold weights h at z
  linarith only [z,exc,q1,mul_le_mul_of_nonneg_right ms' (mul_nonneg hp ep),
    mul_le_mul_of_nonneg_right coef entp,mul_le_mul_of_nonneg_right l mpos,
    mul_le_mul_of_nonneg_right ms (show 0 ≤ (u/(β/16)+u/D)*d by positivity),
    mul_le_mul_of_nonneg_right b2 (mul_nonneg hp ep)]

end Info
end Discard.Hit
