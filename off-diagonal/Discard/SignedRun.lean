module

public import Discard.SignedAverage
public import Discard.CrossPlan

/-! Adaptive monitoring with signed sampling. Each branch may stop, delete
extra vertices or sample a fresh subset with a history-dependent law. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Discard.Hit.Info
open Five Law Sample CenteredHits
set_option maxHeartbeats 2400000
variable {V E : Type} [Fintype E] {s w : Finset V} {x : E → ℝ}

structure Monitor (s : Finset V) (E : Type) [Fintype E] where
  A : V → E → ℝ
  β : ℝ
  γ : ℝ
  ρ : ℝ
  ε : ℝ
  B : ℕ → ℝ
  C : ℕ → ℝ
  K : ℕ
  q : ℝ
  qn : 0 ≤ q
  qs : q ≤ 1/2
  pos : 0 < ρ
  ep : 0 ≤ ε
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
  scale : ∀ z ≤ K, 0 < B z ∧ 13/10 ≤ C z ∧ C z ≤ 3/2

namespace Monitor
variable (P : Monitor s E) {z : ℕ}

def value (z : ℕ) := risk P.A P.β P.γ (P.B z) (P.C z)

lemma lower (zx : z ≤ P.K) (sub : w ⊆ s) (gx : Good P.ρ x) :
    -(3/2)*mass x ≤ P.value z w x := by
  obtain ⟨bp,_,cu⟩ := P.scale z zx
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

lemma alarm (zx : z ≤ P.K) (sub : w ⊆ s)
    (bad : ¬ Safe P.A (P.B z) w) :
    ∃ x : E → ℝ, Good P.ρ x ∧ 1/4 ≤ P.value z w x := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨e,he⟩ := bad
  obtain ⟨x,gx,hx⟩ := P.base e
  obtain ⟨bp,_,cu⟩ := P.scale z zx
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
  obtain ⟨bp,cl,_⟩ := P.scale 0 (Nat.zero_le _)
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

structure Admissible (z : ℕ) (w : Finset V) (l : Law w) where
  h : Finset V → V → ℝ
  k : ℕ
  u : ℝ
  D : ℝ
  a : ℝ
  δ : ℝ
  pn : l.E unit = 1
  he : ∀ v ∈ w, l.E (fun a => h a v) = P.q
  hn : ∀ a ⊆ w, ∀ v ∈ w, 0 ≤ h a v
  hu : ∀ a ⊆ w, ∀ v ∈ w, h a v ≤ 1
  hz : ∀ a ⊆ w, ∀ v ∈ a, h a v = 0
  hk : 0 < k
  qu : P.q ≤ u
  dp : 0 < D
  qd : P.q ≤ D
  ud : u+P.q ≤ D/k
  sp : 0 < δ
  test : Diffuse l h u (P.q*P.ε) δ
  dom : ∀ x, Good P.ρ x → ∀ v ∈ w, (wt (P.A v) x)⁻¹ ≤ a
  small : 2*a^k ≤ δ*(P.B z*P.ε)
  next : (1-P.q)*P.B z ≤ P.B (z+1)
  price : 128*(D/k) ≤ P.γ
  slide : 8*fee P.q u (P.β/32) D P.q ≤ P.C (z+1)-P.C z

lemma update (zx : z < P.K) (sub : w ⊆ s) (safe : Safe P.A (P.B z) w)
    (l : Law w) (step : P.Admissible z w l) (Y : Finset V → E → ℝ)
    (gy : ∀ a ⊆ w, Good P.ρ (Y a)) :
    ∃ x, Good P.ρ x ∧
      l.E (fun a => P.value (z+1) a (Y a)) ≤ P.value z w x + 20*P.q*P.ε := by
  have pn := step.pn
  let x := fun e => l.E (fun a => Y a e)
  have mean (e) : l.E (fun a => Y a e) = x e := rfl
  have gx : Good P.ρ x := by
    refine ⟨fun e => ?_,?_,?_⟩
    · obtain ⟨a,ha,amin⟩ := exists_min_image w.powerset (fun b => Y b e)
        (powerset_nonempty w)
      apply lt_of_lt_of_le ((gy a (mem_powerset.mp ha)).1 e)
      rw [← Econst pn (Y a e)]
      exact l.mono fun b hb => amin b (mem_powerset.mpr hb)
    · rw [← Emass mean,← Econst pn P.ρ]
      exact l.mono fun b hb => (gy b hb).2.1
    · rw [← Emass mean,← Econst pn 1]
      exact l.mono fun b hb => (gy b hb).2.2
  refine ⟨x,gx,?_⟩
  exact signed_drift pn step.he step.hn step.hu step.hz mean gx.1
    (fun b hb => (gy b hb).1) gx.2.2 (fun b hb => (gy b hb).2.2)
    (fun v hv => P.an v (sub hv)) (fun v hv => P.au v (sub hv)) safe
    (fun v hv => (P.pages x gx v (sub hv)).1)
    (fun b hb v hv => (P.pages _ (gy b hb) v (sub hv)).1)
    (fun v hv => (P.pages x gx v (sub hv)).2) P.bp P.bu step.hk P.qn P.qs
    step.qu step.dp step.qd step.ud step.sp P.ep step.test (step.dom x gx)
    step.small (P.scale z zx.le).1 step.next step.price step.slide

/-- The last coordinate is the probability of recording an alarm.
The continuation is required on all subsets, including null outcomes.
Such branches may always stop immediately. -/
inductive Run : ℕ → Finset V → ℝ → Prop
  | stop {j a} (sub : a ⊆ s) (le : j ≤ P.K) : Run j a 0
  | record {j a} (sub : a ⊆ s) (le : j ≤ P.K)
      (bad : ¬ Safe P.A (P.B j) a) : Run j a 1
  | trim {j a b r} (sub : a ⊆ s) (le : j ≤ P.K) (cut : b ⊆ a)
      (rest : Run j b r) : Run j a r
  | move {j a} (sub : a ⊆ s) (lt : j < P.K) (safe : Safe P.A (P.B j) a)
      (l : Law a) (step : P.Admissible j a l) (r : Finset V → ℝ)
      (rest : ∀ b ⊆ a, Run (j+1) b (r b)) : Run j a (l.E r)

lemma budget (le : z ≤ P.K) :
    0 ≤ ((P.K:ℝ)-z)*(20*P.q*P.ε) := by
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr le))
    (mul_nonneg (mul_nonneg (by norm_num) P.qn) P.ep)

lemma backward {r : ℝ} (tree : P.Run z w r) :
    ∃ x, Good P.ρ x ∧
      r/4 ≤ P.value z w x + 3/2*P.ρ + ((P.K:ℝ)-z)*(20*P.q*P.ε) := by
  induction tree with
  | stop sub le =>
    obtain ⟨y,gy,my⟩ := P.constant
    have h := P.lower le sub gy
    rw [my] at h
    exact ⟨y,gy,by linarith only [h,P.budget le]⟩
  | record sub le bad =>
    obtain ⟨y,gy,hy⟩ := P.alarm le sub bad
    exact ⟨y,gy,by linarith only [hy,P.pos,P.budget le]⟩
  | @trim j a b r sub le cut _ ih =>
    obtain ⟨y,gy,hy⟩ := ih
    refine ⟨y,gy,hy.trans ?_⟩
    have cmp : bookSum P.A P.β b y ≤ bookSum P.A P.β a y := by
      refine sum_le_sum_of_subset_of_nonneg cut fun v hv _ => ?_
      have p := (P.pages y gy v (sub hv)).1
      exact p.le.trans (page_lo P.bp.le p (bounded _ (P.au v (sub hv)) gy.1 gy.2.2))
    exact add_le_add_left (add_le_add_left (sub_le_sub_right
      (add_le_add_left (div_le_div_of_nonneg_right cmp (P.scale j le).1.le) _) _) _) _
  | @move j a sub lt safe l step r _ ih =>
    have pick (b : Finset V) : ∃ y, b ⊆ a → Good P.ρ y ∧
        r b/4 ≤ P.value (j+1) b y + 3/2*P.ρ +
          ((P.K:ℝ)-((j+1:ℕ):ℝ))*(20*P.q*P.ε) := by
      by_cases hb : b ⊆ a
      · obtain ⟨y,h⟩ := ih b hb
        exact ⟨y,fun _ => h⟩
      · exact ⟨0,fun h => (hb h).elim⟩
    choose Y hY using pick
    obtain ⟨x,gx,hx⟩ := P.update lt sub safe l step Y (fun b hb => (hY b hb).1)
    refine ⟨x,gx,?_⟩
    have h := l.mono (F:=fun b => r b / 4) (H:=fun b => P.value (j+1) b (Y b) +
      3/2*P.ρ + ((P.K:ℝ)-((j+1:ℕ):ℝ))*(20*P.q*P.ε)) (fun b hb => (hY b hb).2)
    rw [E_div,Eadd,Eadd,Econst step.pn,Econst step.pn,Nat.cast_succ] at h
    linarith only [h,hx]

theorem crossing {r : ℝ} (tree : P.Run 0 s r) :
    r ≤ 6*P.ρ + 80*P.K*P.q*P.ε := by
  obtain ⟨x,gx,h⟩ := P.backward tree
  rw [Nat.cast_zero] at h
  linarith only [h,P.initial gx]

end Monitor
end Discard.Hit.Info
