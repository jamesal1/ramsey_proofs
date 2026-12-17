module

public import Discard.CenteredGraph
public import Discard.CrossLabels

/-! A concrete monitor for the order and the links of cliques. -/
@[expose] public section
noncomputable section
open Finset Real Discard.Hit Discard.Hit.Sample Discard.Hit.Info
open scoped Classical
namespace Discard.CenteredHits
open Five Law
set_option maxHeartbeats 2000000
variable {V : Type} {s w : Finset V} {G : SimpleGraph V} {F : Finset (Finset V)}
variable {S : Schedule} {j r : ℕ} {D : ℝ}

/-- F is the set of pages to be monitored. A page is the common
neighborhood of a clique in the original graph. -/
structure Books (s : Finset V) (F : Finset (Finset V)) (S : Schedule) where
  b : ℝ
  ρ : ℝ
  ε : ℝ
  L : ℝ
  ne : F.Nonempty
  bp : 0 < b
  bn : b ≤ N s
  pos : 0 < ρ
  tiny : ρ ≤ 1/100
  ep : 0 ≤ ε
  qs : S.q ≤ 1/2
  bu : S.β ≤ 1/10
  pages : -S.β*log (b/(2*N s)*ρ) ≤ 1/10
  count : (F.card:ℝ)*exp (-L) ≤ ρ
  entropy : 128*S.μ*(L+1) ≤ 1/10

namespace Books
variable (W : Books s F S) {x : ↥F → ℝ}

lemma floor (gx : Good W.ρ x) (v : V) :
    W.b/(2*N s)*W.ρ ≤ wt (Half.matrix s F W.b v) x := by
  have bp := W.bp
  have ns := W.bp.trans_le W.bn
  apply le_trans (mul_le_mul_of_nonneg_left gx.2.1 (by positivity))
  rw [Info.mass,mul_sum]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (Half.limits bp W.bn v e).1 (gx.1 e).le

lemma labels (gx : Good W.ρ x) : 128*S.μ*Info.entropy x ≤ Info.mass x/10 := by
  have h (e : ↥F) : ent (x e) ≤ W.L*x e + exp (-W.L) := by
    have xp := gx.1 e
    have z := log_le_sub_one_of_pos (div_pos (exp_pos (-W.L)) xp)
    rw [log_div (exp_pos _).ne' xp.ne',log_exp] at z
    have m := mul_le_mul_of_nonneg_right z xp.le
    rw [sub_mul (exp (-W.L)/x e),div_mul_cancel₀ _ xp.ne'] at m
    unfold ent; linarith
  have a := sum_le_sum (s:=univ) fun e _ => h e
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at a
  have b : Info.entropy x ≤ (W.L+1)*Info.mass x := by
    unfold Info.entropy Info.mass
    linarith only [a,W.count,show W.ρ ≤ ∑ e, x e from gx.2.1]
  have mp := S.mp
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 128*S.μ by positivity),
    mul_le_mul_of_nonneg_right W.entropy (W.pos.le.trans gx.2.1)]

def monitor : Monitor s ↥F := by
  haveI : Nonempty ↥F := W.ne.to_subtype
  have bp := W.bp
  have ns := bp.trans_le W.bn
  have rp := W.pos
  have mp := S.mp
  exact {
    A := Half.matrix s F W.b
    β := S.β
    γ := 128*S.μ
    ρ := W.ρ
    ε := W.ε
    B := fun j => W.b*exp (-(j*S.q))
    C := S.C
    K := S.K
    q := S.q
    qn := S.qn
    qs := W.qs
    pos := W.pos
    ep := W.ep
    bp := S.bp
    bu := W.bu
    gp := by positivity
    an := fun v _ e => le_trans (by positivity) (Half.limits bp W.bn v e).1
    au := fun v _ e => (Half.limits bp W.bn v e).2
    top := fun e => by simpa using Half.matrix_top bp W.bn e
    constant := (Half.init_vectors ↥F W.pos W.tiny).1
    base := (Half.init_vectors ↥F W.pos W.tiny).2
    pages := fun x gx v _ => by
      have hp : 0 < W.b/(2*N s)*W.ρ := by positivity
      exact ⟨hp.trans_le (W.floor gx v),le_trans (mul_le_mul_of_nonpos_left
        (log_le_log hp (W.floor gx v)) (neg_nonpos.mpr S.bp.le)) W.pages⟩
    labels := fun x gx => W.labels gx
    scale := fun j hj => ⟨by positivity,S.scale hj⟩ }

lemma next (j : ℕ) : (1-S.q)*W.monitor.B j ≤ W.monitor.B (j+1) := by
  change (1-S.q)*(W.b*exp (-(j*S.q))) ≤ W.b*exp (-(((j+1:ℕ):ℝ)*S.q))
  rw [Nat.cast_succ,add_mul,one_mul,neg_add,exp_add]
  have z : 1-S.q ≤ exp (-S.q) := by linarith only [add_one_le_exp (-S.q)]
  linarith only [mul_le_mul_of_nonneg_right z (mul_pos W.bp (exp_pos (-(j*S.q)))).le]

lemma dom (gx : Good W.ρ x) (v : V) :
    (wt (W.monitor.A v) x)⁻¹ ≤ (W.b/(2*N s)*W.ρ)⁻¹ := by
  have bp := W.bp
  have ns := bp.trans_le W.bn
  have rp := W.pos
  exact inv_anti₀ (by positivity) (W.floor gx v)

lemma links (sub : w ⊆ s) (marks : Half.level G r s ⊆ F)
    (cap : Links G r s D) (le : W.b ≤ D)
    (ok : Safe W.monitor.A (W.monitor.B j) w) :
    Links G r w (4*D*exp (-(j*S.q))) :=
  Half.matrix_links W.bp W.bn ok sub marks cap le le_rfl

theorem record (sub : w ⊆ s) (hj : j ≤ S.K) (marks : Half.level G r s ⊆ F)
    (cap : Links G r s D) (le : W.b ≤ D)
    (bad : ¬ Links G r w (4*D*exp (-(j*S.q)))) :
    W.monitor.Run j w 1 :=
  Monitor.Run.record sub hj (fun ok => bad (W.links sub marks cap le ok))

theorem crossing {p : ℝ} (tree : W.monitor.Run 0 s p) :
    p ≤ 6*W.ρ + 80*S.K*S.q*W.ε :=
  W.monitor.crossing tree

end Books
end Discard.CenteredHits
