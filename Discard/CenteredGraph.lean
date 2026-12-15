module

public import Discard.CenteredSchedule

/-! Concrete graph steps for the adaptive crossing theorem. Only
deterministic inequalities are required of the graph and the schedule. -/
@[expose] public section
noncomputable section
open Finset Real Discard.Hit Discard.Hit.Sample Discard.Hit.Info
open scoped Classical
namespace Discard.CenteredHits
open Five Law
set_option maxHeartbeats 2200000
variable {V E : Type} [Fintype E] {s w X : Finset V} {p : Law w}
variable {G : SimpleGraph V} {j : ℕ} {P : Monitor s E} {S : Schedule}

structure Step (G : SimpleGraph V) (w X : Finset V) (P : Monitor s E)
    (S : Schedule) (j : ℕ) where
  qeq : P.q = S.q
  beq : P.β = S.β
  ceq : P.C = S.C
  time : j < S.K
  ns : 0 < N w
  ds : S.d ≤ 1
  trim : ∀ v ∈ w, 1+deg G w v ≤ P.q*N w
  reg : ∀ v ∈ w, v ∉ X → (P.q-S.d/2)*N w ≤ 1+deg G w v
  r : ℕ
  l : ℕ
  D : ℝ
  T : ℝ
  η : ℝ
  δ : ℝ
  a : ℝ
  k : ℕ
  ep : 0 < η
  sp : 0 < δ
  atom : δ ≤ η
  floor : δ ≤ S.d
  rare : δ ≤ S.d^2*(P.q*P.ε/2)
  ht : 1 ≤ T
  ha : α G w ≤ T
  cap : Links G r w D
  hd : 0 ≤ D
  small : (4*T)^r * η ≤ S.d/4*(P.q+S.d/2)^l
  room : D^(l+1) < (P.q*P.ε/2*N w)^(l+1)*(S.d/4*(P.q+S.d/2)^l)*η^r
  hk : 0 < k
  draws : S.clock j ≤ k*S.M
  dom : ∀ x, Good P.ρ x → ∀ v ∈ w, (wt (P.A v) x)⁻¹ ≤ a
  tuples : 2*a^k ≤ δ*(P.B j*P.ε)
  next : (1-P.q)*P.B j ≤ P.B (j+1)
  price : 128*S.μ ≤ P.γ
  low : P.q+4*S.d+P.q ≤ S.μ

namespace Step
variable (h : Step G w X P S j)
include h

lemma exists_flags : ∃ p : Law w, Flags p (flagRate G w X P.q) := by
  have b := flag_bounds h.ns P.qs S.dp.le h.trim h.reg
  exact flags_exist (fun v hv => (b v hv).1) (fun v hv => (b v hv).2.trans h.ds)

lemma diffuse (hp : Flags p (flagRate G w X P.q)) :
    Diffuse (select G X p) (charge X P.q) (P.q+4*S.d) (P.q*P.ε) h.δ := by
  have ep : 0 ≤ P.q*P.ε/2 := div_nonneg (mul_nonneg P.qn P.ep) (by norm_num)
  have l := light_of_links P.qn S.dp ep h.ep h.atom h.ht h.ha h.cap h.hd h.small h.room
  have b := flag_bounds h.ns P.qs S.dp.le h.trim h.reg
  have z := diffuse_select h.ns P.qn S.dp h.sp.le h.floor h.rare l hp
    (fun v hv => (b v hv).2)
  rwa [add_halves] at z

def admissible (hp : Flags p (flagRate G w X P.q)) :
    P.Admissible j w (select G X p) where
  h := charge X P.q
  k := h.k
  u := P.q+4*S.d
  D := h.k*S.μ
  a := h.a
  δ := h.δ
  pn := norm_select h.ns hp.norm
  he := charge_mean h.ns P.qs h.trim hp
  hn := by intro a _ v _; unfold charge; split_ifs <;> linarith only [P.qn]
  hu := by intro a _ v _; unfold charge; split_ifs <;> linarith only [P.qs]
  hz := by intro a _ v hv; simp [charge,hv]
  hk := h.hk
  qu := by linarith only [S.dp]
  dp := mul_pos (Nat.cast_pos.mpr h.hk) S.mp
  qd := le_trans (by linarith only [h.low,S.dp,P.qn] : P.q ≤ S.μ)
    (le_mul_of_one_le_left S.mp.le (by exact_mod_cast h.hk))
  ud := by rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr h.hk : 0 < (h.k:ℝ)).ne']; exact h.low
  sp := h.sp
  test := h.diffuse hp
  dom := h.dom
  small := h.tuples
  next := h.next
  price := by rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr h.hk : 0 < (h.k:ℝ)).ne']; exact h.price
  slide := by rw [h.qeq,h.beq,h.ceq]; exact S.slide h.time h.hk h.draws

theorem move (sub : w ⊆ s) (lt : j < P.K) (safe : Safe P.A (P.B j) w)
    (hp : Flags p (flagRate G w X P.q)) (r : Finset V → ℝ)
    (rest : ∀ b ⊆ w, P.Run (j+1) b (r b)) :
    P.Run j w ((∑ i ∈ w, p.E (fun a => r (residual G w X i a)))/N w) :=
  Monitor.Run.move sub lt safe (select G X p) (h.admissible hp) r rest

end Step
end Discard.CenteredHits
