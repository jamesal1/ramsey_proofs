module

public import Discard.CenteredParameters

/-! A complete single-rank crossing estimate, expressed on graph trials.
There are no diffuse-law or information assumptions on a trial. -/
@[expose] public section
noncomputable section
open Finset Real Discard.Hit Discard.Hit.Info
open scoped Classical
namespace Discard.CenteredHits
set_option maxHeartbeats 2600000
variable {V : Type} {s w X : Finset V} {G : SimpleGraph V} {W : Scale} {j r : ℕ}
variable {F : Finset (Finset V)}

structure Setup (G : SimpleGraph V) (s : Finset V) (r : ℕ) (F : Finset (Finset V))
    (W : Scale) where
  b : ℝ
  tall : 20 ≤ W.L
  q : exp (-W.L) ≤ W.q
  rank : (r:ℝ) ≤ W.s
  size : W.s ≤ exp W.L
  ns : N s ≤ exp (W.H+2*W.L)
  bl : exp (W.H-10*W.s*W.L) ≤ b
  bn : b ≤ N s
  marks : F.Nonempty
  count : (F.card:ℝ) ≤ exp (9*W.H*W.s)
  level : Half.level G r s ⊆ F
  cap : Links G r s b

namespace Setup
variable (U : Setup G s r F W)

def err (W : Scale) := exp (-(5*W.L))

lemma floor : exp (-(20*W.s*W.L)) ≤ U.b/(2*N s)*err W := by
  have ns := (exp_pos _).trans_le (U.bl.trans U.bn)
  have two : (2:ℝ) ≤ exp W.L := by linarith [add_one_le_exp W.L,U.tall]
  have h := mul_le_mul two U.ns ns.le (exp_pos _).le
  unfold err
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_left (exp_pos _).le (by positivity) h).trans
      (div_le_div_of_nonneg_right U.bl (by positivity))) (exp_pos _).le)
  rw [← exp_add,← exp_sub,← exp_add,exp_le_exp]
  linarith only [le_mul_of_one_le_left W.lp.le (W.logSize.trans W.rank),W.lp]

def books : Books s F W.schedule where
  b := U.b
  ρ := err W
  ε := err W
  L := 9*W.H*W.s+5*W.L
  ne := U.marks
  bp := (exp_pos _).trans_le U.bl
  bn := U.bn
  pos := exp_pos _
  tiny := by
    unfold err
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ) < 100)]
    linarith [U.tall,add_one_le_exp (5*W.L)]
  ep := (exp_pos _).le
  qs := W.rates.1
  bu := by
    change 1/(200*W.s*W.L) ≤ (1:ℝ)/10
    have a := one_le_mul_of_one_le_of_one_le (W.logSize.trans W.rank) W.logSize
    rw [div_le_div_iff₀ (by linarith : 0 < 200*W.s*W.L) (by norm_num)]
    linarith
  pages := by
    have h := log_le_log (exp_pos _) U.floor
    rw [log_exp,div_mul_eq_mul_div] at h
    change -(1/(200*W.s*W.L))*_ ≤ (1:ℝ)/10
    have sp := W.sp
    have lp := W.lp
    field_simp
    linarith
  count := by
    refine (mul_le_mul_of_nonneg_right U.count (exp_pos _).le).trans ?_
    unfold err
    rw [← exp_add,exp_le_exp]
    linarith
  entropy := by
    change 128*(1/(100000*W.H*W.s))*(9*W.H*W.s+5*W.L+1) ≤ (1:ℝ)/10
    have hs := W.rank.trans (le_mul_of_one_le_left W.sp.le W.hp)
    have hp := zero_lt_one.trans_le W.hp
    have sp := W.sp
    field_simp
    linarith only [hs,W.logSize]

def safe (j : ℕ) (w : Finset V) :=
  Safe (Half.matrix s F U.b) (U.b*exp (-(j*W.q))) w

structure Ready (j : ℕ) (w X : Finset V) : Prop where
  sub : w ⊆ s
  live : j < W.K
  ok : U.safe j w
  active : 1000*W.s^2*W.L ≤ W.H-j*W.q
  large : 4*U.b*exp (-(j*W.q)) ≤ N w*W.threshold^r*exp (-(20*W.L))
  indep : α G w ≤ exp W.L
  trim : ∀ v ∈ w, 1+deg G w v ≤ W.q*N w
  regular : ∀ v ∈ w, v ∉ X → (W.q-W.excess/2)*N w ≤ 1+deg G w v

variable {U}

def Ready.step (h : U.Ready j w X) : Step G w X U.books.monitor W.schedule j := by
  have bp := U.books.bp
  have ns : 0 < N w := by
    have p : 0 < U.b := bp
    have a := lt_of_lt_of_le (by positivity : 0 < 4*U.b*exp (-(j*W.q))) h.large
    have tp := W.threshold_pos
    exact pos_of_mul_pos_left (pos_of_mul_pos_left a (exp_pos _).le) (by positivity)
  have bl : exp (W.schedule.clock j-20*W.s*W.L) ≤ U.books.monitor.B j := by
    change exp (W.H-j*W.q-20*W.s*W.L) ≤ U.b*exp (-(j*W.q))
    apply le_trans _ (mul_le_mul_of_nonneg_right U.bl (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [mul_pos W.sp W.lp]
  have caps : Links G r w (4*U.b*exp (-(j*W.q))) :=
    U.books.links h.sub U.level U.cap le_rfl h.ok
  have dn : 0 ≤ 4*U.b*exp (-(j*W.q)) := by have p : 0 < U.b := bp; positivity
  have er : exp (-(5*W.L)) ≤ U.books.ε := le_rfl
  exact {
    qeq := rfl
    beq := rfl
    ceq := rfl
    time := h.live
    ns := ns
    ds := W.rates.2.1
    trim := h.trim
    reg := h.regular
    r := r
    l := W.draws
    D := 4*U.b*exp (-(j*W.q))
    T := exp W.L
    η := W.η
    δ := W.atom
    a := exp (20*W.s*W.L)
    k := W.sample j
    ep := (exp_pos _).trans_le (W.atom_le U.q)
    sp := exp_pos _
    atom := W.atom_le U.q
    floor := (W.rare U.q U.size er).1
    rare := (W.rare U.q U.size er).2
    ht := one_le_exp_iff.mpr W.lp.le
    ha := h.indep
    cap := caps
    hd := dn
    small := W.small U.q U.size U.rank (exp_pos _).le le_rfl
    room := W.link_room U.q U.size er U.rank ns dn h.large
    hk := (W.sample_size h.live).1
    draws := (W.sample_size h.live).2.1
    dom := fun x gx v _ => by
      have h₁ := (U.books.dom gx v).trans (inv_anti₀ (exp_pos _) U.floor)
      rwa [exp_neg,inv_inv] at h₁
    tuples := W.tuple_cost h.live er h.active (exp_pos _).le le_rfl bl
    next := U.books.next j
    price := le_rfl
    low := W.low }

lemma Ready.flags (h : U.Ready j w X) :
    ∃ p : Law w, Flags p (flagRate G w X W.q) := h.step.exists_flags

/-- Trial records the probability of an alarm for the specified family
of common neighborhoods. The exception set can be history dependent.
For impossible subsets the continuation can simply use stop. -/
inductive Trial (U : Setup G s r F W) : ℕ → Finset V → ℝ → Prop
  | stop {j a} (sub : a ⊆ s) (hj : j ≤ W.K) : Trial U j a 0
  | alarm {j a} (sub : a ⊆ s) (hj : j ≤ W.K) (bad : ¬ U.safe j a) : Trial U j a 1
  | trim {j a b z} (sub : a ⊆ s) (hj : j ≤ W.K) (cut : b ⊆ a)
      (rest : Trial U j b z) : Trial U j a z
  | choose {j a X} (h : U.Ready j a X)
      (p : Law a) (hp : Flags p (flagRate G a X W.q)) (f : Finset V → ℝ)
      (rest : ∀ b ⊆ a, Trial U (j+1) b (f b)) :
      Trial U j a ((∑ i ∈ a, p.E (fun z => f (residual G a X i z)))/N a)

lemma link_alarm (sub : w ⊆ s) (hj : j ≤ W.K)
    (bad : ¬ Links G r w (4*U.b*exp (-(j*W.q)))) :
    U.Trial j w 1 :=
  Trial.alarm sub hj (fun ok => bad (U.books.links sub U.level U.cap le_rfl ok))

lemma order_alarm (sub : w ⊆ s) (hj : j ≤ W.K)
    (bad : 4*N s*exp (-(j*W.q)) < N w) : U.Trial j w 1 := by
  obtain ⟨a,ha⟩ := U.marks
  exact Trial.alarm sub hj (fun ok => bad.not_ge (Half.matrix_limit
    (show 0 < U.b from U.books.bp) U.bn ok a ha).1)

lemma compile {z : ℝ} (tree : U.Trial j w z) : U.books.monitor.Run j w z := by
  induction tree with
  | stop sub hj => exact Monitor.Run.stop sub hj
  | alarm sub hj bad => exact Monitor.Run.record sub hj bad
  | trim sub hj cut _ ih => exact Monitor.Run.trim sub hj cut ih
  | choose h p hp f _ ih => exact h.step.move h.sub h.live h.ok hp f ih

theorem crossing {z : ℝ} (tree : U.Trial 0 s z) :
    z ≤ (6+80*W.H)*exp (-(5*W.L)) := by
  have h : z ≤ 6*err W + 80*W.K*W.q*err W := U.books.crossing (compile tree)
  have t : W.K*W.q ≤ W.H := by linarith only [W.time]
  unfold err at h
  linarith only [h,mul_le_mul_of_nonneg_right t (exp_pos (-(5*W.L))).le]

theorem rare_crossing {z : ℝ} (tree : U.Trial 0 s z) :
    z ≤ exp (-(2*W.L)) := by
  have a : W.H ≤ exp W.L := (log_le_iff_le_exp (zero_lt_one.trans_le W.hp)).mp W.height
  have b : 86 ≤ exp W.L * exp W.L := by
    have h : 10 ≤ exp W.L := by linarith [U.tall,add_one_le_exp W.L]
    nlinarith
  have c : 6+80*W.H ≤ exp (3*W.L) := by
    rw [show 3*W.L = W.L+W.L+W.L by ring,exp_add,exp_add]
    linarith only [a,W.hp,mul_le_mul_of_nonneg_right b (exp_pos W.L).le]
  refine (crossing tree).trans ((mul_le_mul_of_nonneg_right c (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]; linarith

end Setup
end Discard.CenteredHits
