module

public import Discard.TwoHit
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Arbitrarily many independent hits in one fixed graph.
The move family is an arbitrary subprobability law. Its missing mass can
be interpreted as an empty hit. All edge sums count both orientations. -/

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

variable {V ι : Type} {G : SimpleGraph V} {s w : Finset V}

/-- Linear form of the random-order independence inequality. Removing
a minimum-degree closed neighborhood pays for one independent vertex. -/
lemma order_tangent (G : SimpleGraph V) (s : Finset V) (z : ℝ) :
    (2*z-1)*N s ≤ z^2*α G s + M G s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simpa [N,M] using mul_nonneg (sq_nonneg z) (apos G (∅ : Finset V))
    obtain ⟨i,hi,hmin⟩ := exists_min_image s (deg G s) h
    let u := drop G s i
    have sub : u ⊆ s := filter_subset _ _
    have ss : u ⊂ s := ⟨sub,fun bad => by simpa [u,drop] using bad hi⟩
    have rem : M G u ≤ ∑ v ∈ u, deg G s v :=
      sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => ap _ _
    have lost : (N s - N u)*deg G s i ≤ ∑ v ∈ s \ u, deg G s v := by
      have e : N s - N u = N (s \ u) := by
        rw [N,N,N,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
      rw [e]
      simpa [N] using sum_le_sum (s:=s \ u) (fun v hv => hmin v (mem_sdiff.mp hv).1)
    have d : N s - N u = 1 + deg G s i := nDrop (G:=G) i hi
    rw [d] at lost
    have pay : (2*z-1)*(N s-N u) ≤ z^2 + (1+deg G s i)*deg G s i := by
      rw [d]; nlinarith only [sq_nonneg (z-(1+deg G s i))]
    have eq : (∑ v ∈ s \ u, deg G s v) + (∑ v ∈ u, deg G s v) = M G s :=
      sum_sdiff sub
    linarith only [ih u ss,rem,lost,pay,eq,
      mul_le_mul_of_nonneg_left (takeA (G:=G) hi) (sq_nonneg z)]

variable (I : Finset ι) (p : ι → ℝ) (hit : ι → V → Prop)

/-- Probability that a draw hits a specified vertex. -/
def vertexProb (v : V) : ℝ := ∑ i ∈ I, if hit i v then p i else 0

/-- Probability that a draw hits both specified vertices. -/
def pairProb (v u : V) : ℝ := ∑ i ∈ I, if hit i v ∧ hit i u then p i else 0

def vertexMoment (w : Finset V) (j : ℕ) : ℝ :=
  ∑ v ∈ w, vertexProb I p hit v ^ j

def edgeMoment (G : SimpleGraph V) (w : Finset V) (j : ℕ) : ℝ :=
  ∑ v ∈ w, ∑ u ∈ w, a G v u * pairProb I p hit v u ^ j

lemma vertex_step (w : Finset V) (j : ℕ) :
    vertexMoment I p hit w (j+1) =
      ∑ i ∈ I, p i * vertexMoment I p hit (w.filter (hit i)) j := by
  simp only [vertexMoment,sum_filter,mul_sum]
  rw [sum_comm (s:=I)]
  refine sum_congr rfl fun v _ => ?_
  rw [pow_succ',vertexProb,sum_mul]
  exact sum_congr rfl fun i _ => by split <;> simp_all

lemma edge_step (G : SimpleGraph V) (w : Finset V) (j : ℕ) :
    edgeMoment I p hit G w (j+1) =
      ∑ i ∈ I, p i * edgeMoment I p hit G (w.filter (hit i)) j := by
  simp only [edgeMoment,sum_filter,ite_sum_zero,mul_sum]
  rw [sum_comm (s:=I)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s:=I)]
  refine sum_congr rfl fun u _ => ?_
  rw [pow_succ',pairProb,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : hit i v <;> by_cases k : hit i u <;> simp [h,k]; ring

variable {I p hit} {t δ : ℝ}

/-- Expected number of vertices in intersections where the local
independence cap fails. Each recursion uses the same move law. -/
def exceptionCost (I : Finset ι) (p : ι → ℝ) (hit : ι → V → Prop)
    (G : SimpleGraph V) (t : ℝ) : ℕ → Finset V → ℝ
  | 0, w => if α G w ≤ t then 0 else N w
  | j+1, w => ∑ i ∈ I, p i * exceptionCost I p hit G t j (w.filter (hit i))

lemma exceptionCost_zero (I : Finset ι) (p : ι → ℝ) (hit : ι → V → Prop)
    (ha : α G w ≤ t) (j : ℕ) : exceptionCost I p hit G t j w = 0 := by
  induction j generalizing w with
  | zero => simp [exceptionCost,ha]
  | succ j ih =>
    rw [exceptionCost]
    exact sum_eq_zero fun i _ => by
      rw [ih ((monoA (filter_subset (hit i) w)).trans ha),mul_zero]

/-- Iterate the tangent inequality without enumerating tuples of moves. -/
lemma moment_tangent (hp : ∀ i ∈ I, 0 ≤ p i) (mass : ∑ i ∈ I, p i ≤ 1)
    (ht : 0 ≤ t) (G : SimpleGraph V) (w : Finset V)
    (hit : ι → V → Prop) (j : ℕ) (z : ℝ) :
    (2*z-1)*(vertexMoment I p hit w j - exceptionCost I p hit G t j w) ≤
      z^2*t + edgeMoment I p hit G w j := by
  induction j generalizing w with
  | zero =>
    by_cases ha : α G w ≤ t
    · simpa [vertexMoment,edgeMoment,exceptionCost,ha,N,M,deg] using
        (order_tangent G w z).trans (add_le_add (mul_le_mul_of_nonneg_left ha
          (sq_nonneg z)) le_rfl)
    · simpa [vertexMoment,edgeMoment,exceptionCost,ha,N,M,deg] using
        add_nonneg (mul_nonneg (sq_nonneg z) ht) (mp (G:=G) (s:=w))
  | succ j ih =>
    rw [vertex_step,edge_step,exceptionCost,← sum_sub_distrib,mul_sum]
    have step := sum_le_sum (s:=I) fun i hi =>
      mul_le_mul_of_nonneg_left (ih (w.filter (hit i))) (hp i hi)
    simp only [mul_add,sum_add_distrib,← sum_mul] at step
    simp only [← mul_sub,mul_left_comm (2*z-1) (p _)]
    exact step.trans (add_le_add (mul_le_of_le_one_left (by positivity) mass) le_rfl)

/-- Local second-moment inequality. Only the intersections exceeding
the cap incur an exception cost. -/
theorem moment_square_local (hp : ∀ i ∈ I, 0 ≤ p i) (mass : ∑ i ∈ I, p i ≤ 1)
    (ht : 0 < t) (G : SimpleGraph V) (w : Finset V) (hit : ι → V → Prop) (j : ℕ) :
    let Z := vertexMoment I p hit w j - exceptionCost I p hit G t j w
    Z ^ 2 ≤ t * (Z + edgeMoment I p hit G w j) := by
  intro Z
  have h := moment_tangent hp mass ht.le G w hit j (Z / t)
  change (2*(Z/t)-1)*Z ≤ (Z/t)^2*t + edgeMoment I p hit G w j at h
  field_simp at h
  linarith only [h]

/-- The exact second-moment constraint, retaining the individual edge probabilities. -/
theorem moment_square (hp : ∀ i ∈ I, 0 ≤ p i) (mass : ∑ i ∈ I, p i ≤ 1)
    (ht : 0 < t) (ha : α G w ≤ t) (hit : ι → V → Prop) (j : ℕ) :
    vertexMoment I p hit w j ^ 2 ≤
      t * (vertexMoment I p hit w j + edgeMoment I p hit G w j) := by
  simpa only [exceptionCost_zero I p hit ha j,sub_zero] using
    moment_square_local hp mass ht G w hit j

/-- The normalized first moment of one hit, as a fraction of the target set. -/
def fraction (I : Finset ι) (p : ι → ℝ) (hit : ι → V → Prop) (w : Finset V) : ℝ :=
  (∑ v ∈ w, vertexProb I p hit v) / N w

lemma fraction_eq (I : Finset ι) (p : ι → ℝ) (hit : ι → V → Prop) (w : Finset V) :
    fraction I p hit w = (∑ i ∈ I, p i * N (w.filter (hit i))) / N w := by
  unfold fraction vertexProb
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  simp [N,mul_comm]

lemma fraction_lower (hp : ∀ i ∈ I, 0 ≤ p i) (hit : ι → V → Prop)
    (hw : 0 < N w) {j : ℕ} (hj : 0 < j) :
    N w * fraction I p hit w ^ j ≤ vertexMoment I p hit w j := by
  obtain _ | j := j
  · omega
  have hv (v : V) (_ : v ∈ w) : 0 ≤ vertexProb I p hit v :=
    sum_nonneg fun i hi => by split; exact hp i hi; exact le_rfl
  have h : (∑ v ∈ w, vertexProb I p hit v) ^ (j+1) ≤
      N w ^ j * vertexMoment I p hit w (j+1) := pow_sum_le_card_mul_sum_pow hv j
  rw [fraction,div_pow,pow_succ (N w)]
  field_simp
  exact h

lemma edge_moment_le (hp : ∀ i ∈ I, 0 ≤ p i)
    (hc : ∀ v ∈ w, ∀ u ∈ w, G.Adj v u → pairProb I p hit v u ≤ δ) (j : ℕ) :
    edgeMoment I p hit G w j ≤ M G w * δ^j := by
  simp only [edgeMoment,M,deg,sum_mul]
  refine sum_le_sum fun v hv => sum_le_sum fun u hu => ?_
  by_cases e : G.Adj v u
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun i hi => by split; exact hp i hi; exact le_rfl)
      (hc v hv u hu e) _) (ap _ _)
  · simp [a,e]

/-- A local bound with no independence assumption on w. -/
theorem many_hit_local (hp : ∀ i ∈ I, 0 ≤ p i) (mass : ∑ i ∈ I, p i ≤ 1)
    (ht : 0 < t) (hw : 0 < N w)
    (hc : ∀ v ∈ w, ∀ u ∈ w, G.Adj v u → pairProb I p hit v u ≤ δ)
    {j : ℕ} (hj : 0 < j) :
    N w * fraction I p hit w ^ j ≤ exceptionCost I p hit G t j w + (t + √(t * (M G w * δ^j))) := by
  apply (fraction_lower hp hit hw hj).trans
  rw [add_comm,← sub_le_iff_le_add]
  have hs := (moment_square_local hp mass ht G w hit j).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (edge_moment_le hp hc j)) ht.le)
  rcases le_total (vertexMoment I p hit w j - exceptionCost I p hit G t j w) t with h|h
  · exact h.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  rw [add_comm,← sub_le_iff_le_add]
  apply le_sqrt_of_sq_le
  nlinarith only [hs,mul_le_mul_of_nonneg_left h ht.le]

/-- The j-hit bound in power form, with the actual edge density.
Divide by the order of w to obtain t/|w| + √(t ρ δ^j). -/
theorem many_hit (hp : ∀ i ∈ I, 0 ≤ p i) (mass : ∑ i ∈ I, p i ≤ 1)
    (ht : 0 < t) (ha : α G w ≤ t) (hw : 0 < N w)
    (hc : ∀ v ∈ w, ∀ u ∈ w, G.Adj v u → pairProb I p hit v u ≤ δ)
    {j : ℕ} (hj : 0 < j) :
    N w * fraction I p hit w ^ j ≤ t + √(t * (M G w * δ^j)) := by
  simpa only [exceptionCost_zero I p hit ha j,zero_add] using
    many_hit_local hp mass ht hw hc hj

/-- The root form with the actual density M / N² of the target. -/
theorem many_hit_root (hp : ∀ i ∈ I, 0 ≤ p i) (mass : ∑ i ∈ I, p i ≤ 1)
    (ht : 0 < t) (ha : α G w ≤ t) (hw : 0 < N w) (hd : 0 ≤ δ)
    (hc : ∀ v ∈ w, ∀ u ∈ w, G.Adj v u → pairProb I p hit v u ≤ δ)
    {j : ℕ} (hj : 0 < j) :
    fraction I p hit w ≤ (t/N w) ^ (1/(j:ℝ)) +
      (t * (M G w / N w ^ 2)) ^ (1/(2*(j:ℝ))) * √δ := by
  let x := (t/N w) ^ (1/(j:ℝ))
  let y := (t * (M G w / N w ^ 2)) ^ (1/(2*(j:ℝ))) * √δ
  have hm : 0 ≤ M G w := mp
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hxj : N w * x^j = t := by
    unfold x
    rw [one_div,rpow_inv_natCast_pow (by positivity) hj.ne',mul_div_cancel₀ _ hw.ne']
  have hyj : √(t * (M G w * δ^j)) ≤ N w * y^j := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have jp : (0:ℝ) < j := by positivity
    unfold y
    rw [mul_pow,← pow_mul,mul_comm j 2,pow_mul,mul_pow,sq_sqrt hd,
      ← rpow_mul_natCast (by positivity),Nat.cast_ofNat,
      show (1:ℝ)/(2*j)*2 = (j:ℝ)⁻¹ by field_simp,mul_pow,
      rpow_inv_natCast_pow (by positivity) hj.ne']
    exact le_of_eq (by field_simp)
  have add : x^j + y^j ≤ (x+y)^j := by
    obtain _ | k := j
    · omega
    rw [pow_succ,pow_succ,pow_succ,mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) k) hx)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy (le_add_of_nonneg_left hx) k) hy)
  have hn : 0 ≤ fraction I p hit w := by
    rw [fraction_eq]
    exact div_nonneg (sum_nonneg fun i hi => mul_nonneg (hp i hi)
      (by unfold N; positivity)) hw.le
  apply (pow_le_pow_iff_left₀ hn (add_nonneg hx hy) hj.ne').mp
  apply le_of_mul_le_mul_left _ hw
  apply (many_hit hp mass ht ha hw hc hj).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left add hw.le)
  rw [mul_add,hxj]
  exact add_le_add le_rfl hyj

variable {B q b D : ℝ}

/-- Size-biased open-neighborhood hits. D may include further discard
weight. The codegree cap is needed only for edges inside the target. -/
theorem neighborhood_hits_local (ht : 0 < t)
    (hc : ∀ v ∈ w, ∀ u ∈ w, G.Adj v u → co G s v u ≤ B)
    (hm : 0 < N w) (hq : 0 < q) (hd : N w*q ≤ D)
    (hh : (∑ i ∈ s, deg G w i) ≤ D) {j : ℕ} (hj : 0 < j) :
    N w * ((∑ i ∈ s, deg G w i ^ 2) / (N w * D)) ^ j ≤
      exceptionCost s (fun i => deg G w i / D) G.Adj G t j w + (t + √(t * (M G w * (B/q)^j))) := by
  let p := fun i => deg G w i / D
  have hD := lt_of_lt_of_le (mul_pos hm hq) hd
  have hp : ∀ i ∈ s, 0 ≤ p i := fun i _ => div_nonneg (dp _) hD.le
  have mass : ∑ i ∈ s, p i ≤ 1 := by
    unfold p
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ hD,one_mul]; exact hh
  have pair : ∀ v ∈ w, ∀ u ∈ w, G.Adj v u → pairProb s p G.Adj v u ≤ B/q := by
    intro v hv u hu e
    have hb := (cp v u).trans (hc v hv u hu e)
    calc
      _ ≤ N w / D * co G s v u := by
        rw [pairProb,co,mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [asymm v i,asymm u i]
        by_cases h : G.Adj i v <;> by_cases k : G.Adj i u <;> simp [h,k,a]
        exact div_le_div_of_nonneg_right (d_le i) hD.le
      _ ≤ N w / D * B := mul_le_mul_of_nonneg_left (hc v hv u hu e) (by positivity)
      _ ≤ B/q := by field_simp; nlinarith only [mul_le_mul_of_nonneg_left hd hb]
  have eq : fraction s p G.Adj w = (∑ i ∈ s, deg G w i ^ 2) / (N w * D) := by
    rw [fraction_eq]
    have E (i : V) : p i * N (w.filter (G.Adj i)) = deg G w i ^ 2 / D := by
      change deg G w i / D * N (link G w i) = _
      rw [← dlink]; ring
    simp only [E,div_eq_mul_inv,← sum_mul]
    ring
  rw [← eq]
  exact many_hit_local hp mass ht hm pair hj

/-- Size-biased hits with an independence cap on the whole target. -/
theorem neighborhood_hits (ht : 0 < t) (ha : α G w ≤ t)
    (hc : ∀ v ∈ w, ∀ u ∈ w, G.Adj v u → co G s v u ≤ B)
    (hm : 0 < N w) (hq : 0 < q) (hd : N w*q ≤ D)
    (hh : (∑ i ∈ s, deg G w i) ≤ D) {j : ℕ} (hj : 0 < j) :
    N w * ((∑ i ∈ s, deg G w i ^ 2) / (N w * D)) ^ j ≤
      t + √(t * (M G w * (B/q)^j)) := by
  simpa only [exceptionCost_zero _ _ _ ha j,zero_add] using
    neighborhood_hits_local ht hc hm hq hd hh hj

/-- A polynomial threshold for the single-move second moment.
Half the budget is available for exceptional intersections. -/
theorem second_moment_cost {j : ℕ} (hj : 0 < j)
    (ht : 0 < t) (hp : 0 ≤ B)
    (hc : Cap G s B) (hw : w ⊆ s) (hq : 0 < q) (hb : 0 < b)
    (hd : N w*q ≤ D) (hh : (∑ i ∈ s, deg G w i) ≤ D)
    (ex : exceptionCost s (fun i => deg G w i / D) G.Adj G t j w ≤ b^j*N w/2)
    (h1 : 4*t ≤ b^j*N w) (h2 : 16*t*B^j ≤ b^(2*j)*q^j) :
    ∑ i ∈ s, deg G w i ^ 2 ≤ b * N w * D := by
  have hm : 0 < N w := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) h1) (by positivity)
  have hD := lt_of_lt_of_le (mul_pos hm hq) hd
  have E := neighborhood_hits_local (s:=s) ht
    (fun v hv u hu => hc v (hw hv) u (hw hu)) hm hq hd hh hj
  have hm2 : M G w ≤ N w ^ 2 := by
    simpa [M,N,sq] using sum_le_sum (s:=w) (fun i _ => d_le (G:=G) (s:=w) i)
  have bound : √(t * (M G w * (B/q)^j)) ≤ b^j*N w/4 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm2 (show 0 ≤ (B/q)^j by positivity)) ht.le)
    rw [div_pow]
    rw [mul_comm 2 j,pow_mul] at h2
    field_simp
    linarith only [h2]
  rw [mul_assoc,← div_le_iff₀ (mul_pos hm hD)]
  apply (pow_le_pow_iff_left₀ (by positivity) hb.le hj.ne').mp
  apply le_of_mul_le_mul_left _ hm
  linarith only [E,bound,h1,ht,ex]

/-- A polynomial threshold for the single-move second moment.
Setting j = 2 recovers the hypotheses of second_moment. -/
theorem second_moment_many {j : ℕ} (hj : 0 < j)
    (ht : 0 < t) (ha : α G s ≤ t) (hp : 0 ≤ B)
    (hc : Cap G s B) (hw : w ⊆ s) (hq : 0 < q) (hb : 0 < b)
    (hd : N w*q ≤ D) (hh : (∑ i ∈ s, deg G w i) ≤ D)
    (h1 : 4*t ≤ b^j*N w) (h2 : 16*t*B^j ≤ b^(2*j)*q^j) :
    ∑ i ∈ s, deg G w i ^ 2 ≤ b * N w * D := by
  apply second_moment_cost hj ht hp hc hw hq hb hd hh _ h1 h2
  rw [exceptionCost_zero _ _ _ ((monoA hw).trans ha)]
  unfold N; positivity

end Discard.Hit
