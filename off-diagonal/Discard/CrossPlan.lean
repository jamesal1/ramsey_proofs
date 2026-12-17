module

public import Discard.CrossAverage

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

variable {ρ η x₀ : ℝ}

/-- Strictly positive label scores with a small floor on their total mass.
The floor gives a uniform lower bound on every page weight. -/
def Good (ρ : ℝ) (x : E → ℝ) := (∀ e, 0 < x e) ∧ ρ ≤ mass x ∧ mass x ≤ 1

def Safe (A : V → E → ℝ) (B : ℝ) (s : Finset V) :=
  ∀ e, ∑ v ∈ s, A v e ≤ 2*B

structure Data (G : SimpleGraph V) (s : Finset V) (E : Type) [Fintype E] where
  A : V → E → ℝ
  β : ℝ
  γ : ℝ
  ρ : ℝ
  ε : ℝ
  B : ℝ → ℝ
  C : ℝ → ℝ
  F : ℝ
  X : ℝ
  R : ℝ
  fp : 0 < F
  xp : 0 < X
  rp : 0 < R
  r1 : R ≤ 1
  pos : 0 < ρ
  tiny : 10000*ρ ≤ R
  ep : 0 ≤ ε
  es : 100000*X*ε ≤ R
  ns : 0 < N s
  init : M G s ≤ N s * F * (1-4*R)
  big : 10000*X ≤ F * exp (-X) * R
  bp : 0 < β
  bu : β ≤ 1/10
  gp : 0 ≤ γ
  an : ∀ v ∈ s, ∀ e, 0 ≤ A v e
  au : ∀ v ∈ s, ∀ e, A v e ≤ 1
  top : ∀ e, ∑ v ∈ s, A v e ≤ B 0
  constant : ∃ y : E → ℝ, Good ρ y ∧ mass y = ρ
  base : ∀ e : E, ∃ y : E → ℝ, Good ρ y ∧ 99/100 ≤ y e
  pages : ∀ x : E → ℝ, Good ρ x → ∀ v ∈ s, 0 < wt (A v) x ∧ -β*log (wt (A v) x) ≤ 1/10
  labels : ∀ x : E → ℝ, Good ρ x → γ * entropy x ≤ mass x/10
  scale : ∀ z, 0 ≤ z → z ≤ X → 0 < B z ∧ 13/10 ≤ C z ∧ C z ≤ 3/2
  order : ∀ z, 0 ≤ z → z ≤ X → ∀ w ⊆ s, Safe A (B z) w → N w ≤ 4*N s*exp (-z)
  edge : ∀ z, 0 ≤ z → z ≤ X → ∀ w ⊆ s, Safe A (B z) w →
    T G w ≤ (F * exp (-z)) * (R/(2000*X)) * M G w
  slide : ∀ z d q, 0 ≤ z → 0 < d → z+d ≤ X → d ≤ 1/2 → F*exp (-z)*R ≤ q →
    (1-d)*B z ≤ B (z+d) ∧
    ∃ k : ℕ, ∃ u D a δ : ℝ, 0 < k ∧ 0 ≤ u ∧ 0 < D ∧ u ≤ D/k ∧
      0 < δ ∧ 128*(D/k) ≤ γ ∧ 8*d*(u/(β/16)+u/D) ≤ C (z+d)-C z ∧
      a^k ≤ δ*(B z*ε) ∧ (∀ x : E → ℝ, Good ρ x → ∀ v ∈ s, (wt (A v) x)⁻¹ ≤ a) ∧
      ∀ w ⊆ s, Safe A (B z) w → ∀ p : Law w, Transition G w q d p →
        Diffuse p (Sample.hit G w q) u (d*ε) δ

namespace Data
variable (P : Data G s E) {z : ℝ} {w : Finset V}
def value (z : ℝ) := risk P.A P.β P.γ (P.B z) (P.C z)

lemma lower (hz : 0 ≤ z) (zx : z ≤ P.X) (sub : w ⊆ s) (gx : Good P.ρ x) :
    -(3/2)*mass x ≤ P.value z w x := by
  obtain ⟨bp,_,cu⟩ := P.scale z hz zx
  have u : 0 ≤ bookSum P.A P.β w x := sum_nonneg fun v hv =>
    have p := (P.pages x gx v (sub hv)).1
    p.le.trans (page_lo P.bp.le p (bounded _ (P.au v (sub hv)) gx.1 gx.2.2))
  have en : 0 ≤ entropy x := sum_nonneg fun e _ =>
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (gx.1 e).le)
      (log_nonpos (gx.1 e).le ((single_le_sum (f:=x) (fun j _ => (gx.1 j).le)
        (mem_univ e)).trans gx.2.2))
  unfold value risk
  linarith only [div_nonneg u bp.le,mul_nonneg P.gp en,
    mul_le_mul_of_nonneg_right cu (P.pos.le.trans gx.2.1)]

lemma alarm (hz : 0 ≤ z) (zx : z ≤ P.X) (sub : w ⊆ s)
    (bad : ¬ Safe P.A (P.B z) w) :
    ∃ x : E → ℝ, Good P.ρ x ∧ 1/4 ≤ P.value z w x := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨e,he⟩ := bad
  obtain ⟨x,gx,hx⟩ := P.base e
  obtain ⟨bp,_,cu⟩ := P.scale z hz zx
  have u : 19/10 ≤ bookSum P.A P.β w x / P.B z := by
    rw [le_div_iff₀ bp]
    have l : 19/10 * P.B z ≤ (∑ v ∈ w, P.A v e)*x e := by
      linarith only [bp,mul_le_mul he.le hx (by norm_num) (by linarith)]
    rw [sum_mul] at l
    refine le_trans l (sum_le_sum fun v hv => ?_)
    have p := (P.pages x gx v (sub hv)).1
    exact le_trans (single_le_sum (f:=fun i => P.A v i*x i)
      (fun j _ => mul_nonneg (P.an v (sub hv) j) (gx.1 j).le) (mem_univ e))
      (page_lo P.bp.le p (bounded _ (P.au v (sub hv)) gx.1 gx.2.2))
  have en : 0 ≤ entropy x := sum_nonneg fun i _ =>
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (gx.1 i).le)
      (log_nonpos (gx.1 i).le ((single_le_sum (f:=x) (fun j _ => (gx.1 j).le)
        (mem_univ i)).trans gx.2.2))
  refine ⟨x,gx,?_⟩
  unfold value risk
  linarith only [u,mul_nonneg P.gp en,mul_le_mul cu gx.2.2 (P.pos.le.trans gx.2.1) (by norm_num)]

lemma initial (gx : Good P.ρ x) : P.value 0 s x ≤ 0 := by
  obtain ⟨bp,cl,_⟩ := P.scale 0 le_rfl P.xp.le
  have u : bookSum P.A P.β s x/P.B 0 ≤ 11/10*mass x := by
    rw [div_le_iff₀ bp]
    have h := sum_le_sum (s:=s) fun v hv =>
      page_hi (P.pages x gx v hv).1 (P.pages x gx v hv).2
    rw [← mul_sum] at h
    unfold bookSum
    linarith only [h,total P.top (fun e => (gx.1 e).le)]
  unfold value risk
  linarith only [u,P.labels x gx,mul_le_mul_of_nonneg_right cl (P.pos.le.trans gx.2.1),
    P.pos,gx.2.1]

lemma update (hz : 0 ≤ z) (hd : 0 < d) (zx : z+d ≤ P.X) (ds : d ≤ 1/2)
    (ql : P.F*exp (-z)*P.R ≤ q) (sub : w ⊆ s) (safe : Safe P.A (P.B z) w)
    (l : Law w) (step : Transition G w q d l) (Y : Finset V → E → ℝ)
    (gy : ∀ a ⊆ s, Good P.ρ (Y a)) :
    ∃ x, Good P.ρ x ∧
      l.E (fun a => P.value (z+d) a (Y a)) ≤ P.value z w x + 12*d*P.ε := by
  have qp := lt_of_lt_of_le (mul_pos (mul_pos P.fp (exp_pos _)) P.rp) ql
  have pn : l.E unit = 1 := by rw [step]; simp [unit,Move]
  let x := fun e => l.E (fun a => Y a e)
  have mean (e) : l.E (fun a => Y a e) = x e := rfl
  have gx : Good P.ρ x := by
    refine ⟨fun e => ?_,?_,?_⟩
    · obtain ⟨a,ha,amin⟩ := exists_min_image w.powerset (fun b => Y b e)
        (powerset_nonempty w)
      apply lt_of_lt_of_le ((gy a ((mem_powerset.mp ha).trans sub)).1 e)
      rw [← Econst pn (Y a e)]
      exact l.mono fun b hb => amin b (mem_powerset.mpr hb)
    · rw [← Emass mean,← Econst pn P.ρ]
      exact l.mono fun b hb => (gy b (hb.trans sub)).2.1
    · rw [← Emass mean,← Econst pn 1]
      exact l.mono fun b hb => (gy b (hb.trans sub)).2.2
  obtain ⟨next,k,u,D,a,δ,hk,up,dp,ud,sp,price,slide,sm,dom,diff⟩ :=
    P.slide z d q hz hd zx ds ql
  refine ⟨x,gx,?_⟩
  exact drift pn step qp mean gx.1 (fun b hb => (gy b (hb.trans sub)).1) gx.2.2
    (fun b hb => (gy b (hb.trans sub)).2.2) (fun v hv => P.an v (sub hv))
    (fun v hv => P.au v (sub hv)) safe (fun v hv => (P.pages x gx v (sub hv)).1)
    (fun b hb v hv => (P.pages _ (gy b (hb.trans sub)) v (sub hv)).1)
    (fun v hv => (P.pages x gx v (sub hv)).2) P.bp P.bu hk up dp ud sp P.ep hd.le ds
    (diff w sub safe l step) (fun v hv => dom x gx v (sub hv)) sm
    (P.scale z hz (by linarith)).1 next price slide

end Data
end Info
end Discard.Hit
