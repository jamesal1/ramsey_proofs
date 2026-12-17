module
public import Marked

/- Finite-host formulation. The hypotheses below mention only scores
   on 5, 7, 8 and 11 positions. The sampling proof handles all orders. -/
@[expose] public noncomputable section
open scoped Classical Topology
namespace Comparison.Tests
open Catalogue Flags Sampling Box89
variable {X : Type} [Fintype X] {p : X → ℝ} {b : Graph X} {n : ℕ}

def evaluate (t : Test Empty n) (a : Graph (Fin n)) : ℝ :=
  t (sub (bit a) (mix empty id))

omit [Fintype X] in
theorem evaluate_eq (t : Test Empty n) (v : Fin n → X) :
    evaluate t (pull b v) = t (sub (bit b) (mix empty v)) := by
  have h : v ∘ mix empty (id : Fin n → Fin n) = mix empty v := by
    funext j
    rcases j with i|i
    · exact i.elim
    · rfl
  change t (sub (bit b) (v ∘ mix empty id)) = _
  rw [h]

theorem score_eq (t : Test Empty n) :
    score p b (evaluate t) = run (bit b) p empty t := by
  unfold score run
  simp only [evaluate_eq]

def zeroRoot (r : Test One 4) : Prop :=
  ∀ a : Graph (Fin 5), Catalogue.Symmetric a →
    ∑ σ : Equiv.Perm (Fin 5), evaluate (fresh r) (pull a σ) = 0

theorem zero_score {r : Test One 4} (hz : zeroRoot r)
    (hp : Law p) (hb : Catalogue.Symmetric b) :
    run (bit b) p empty (fresh r) = 0 := by
  have a := transfer hp hb (evaluate (fresh r)) (fun g h => (hz g h).ge)
  have u := transfer hp hb (fun a => -(evaluate (fresh r) a))
    (fun g h => by rw [Finset.sum_neg_distrib,hz g h,neg_zero])
  have e : score p b (fun a => -(evaluate (fresh r) a)) =
      -score p b (evaluate (fresh r)) := by simp only [score,draw,mul_neg,Finset.sum_neg_distrib]
  rw [e,neg_nonneg] at u
  rw [← score_eq]
  exact u.antisymm a

-- Root a signed five-position score on the first position of a
-- monochromatic seven-clique. The other four are disjoint from it.
def rootedTest : Test One 6 :=
  plus (clique true 6 (restrict (unit One) none true))
    (clique false 6 (restrict (unit One) none false))
def anchored (r : Test One 4) : Test Empty 11 := fresh (times rootedTest r)

theorem run_root (hp : Law p) (a : X) :
    run (bit b) p (extend empty a) rootedTest = root (bit b) p 6 a := by
  simp only [rootedTest,run_plus,run_clique _ _ hp,wt_restrict,wt_unit,tone,
    Bool.false_eq_true, ite_false, ite_true,root]
  rfl

theorem anchored_zero {r : Test One 4} (hz : zeroRoot r)
    (hp : Law p) (hb : Catalogue.Symmetric b)
    (hm : ∀ q, Law q → mono (bit b) p 7 ≤ mono (bit b) q 7) :
    score p b (evaluate (anchored r)) = 0 := by
  have z := zero_score hz hp hb
  rw [run_fresh] at z
  rw [score_eq,anchored,run_fresh]
  calc
    _ = mono (bit b) p 7 * ∑ a, p a * run (bit b) p (extend empty a) r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [run_times,run_root hp,← mul_assoc, stationarity (bit_kernel hb).symm 6 hp hm a]
      ring
    _ = 0 := by rw [z,mul_zero]

def raw11 (a : Graph (Fin 11)) : ℝ :=
  evaluate oneColor a + evaluate oneColor (inv a) -
    margin * (firstClique 7 4 a + firstClique 7 4 (inv a))

theorem raw11_mean (hp : Law p) (hb : Catalogue.Symmetric b) :
    score p b raw11 = upperPay (bit b) p + upperPay (opp (bit b)) p - margin * mono (bit b) p 7 := by
  have hi : Catalogue.Symmetric (inv b) := by intro i j; unfold inv; rw [hb]
  unfold score raw11
  rw [draw_sub,draw_add,draw_mul,draw_add]
  change score p b (evaluate oneColor) + score p (inv b) (evaluate oneColor) -
    margin * (score p b (firstClique 7 4) + score p (inv b) (firstClique 7 4)) = _
  rw [score_eq,score_eq,firstClique_score hp hb,firstClique_score hp hi,
    bit_opp,run_oneColor _ hp,run_oneColor _ hp,mono]

def MarkedCheck : Prop :=
  ∃ r : Test One 4, zeroRoot r ∧ Checks (fun a => raw11 a - evaluate (anchored r) a)

theorem marked_of_check (h : MarkedCheck) : MarkedGraphs := by
  obtain ⟨r,hz,h⟩ := h
  intro n a ha q hq hm
  have lo := sound hq ha _ h
  unfold score at lo
  rw [draw_sub] at lo
  change 0 ≤ score q a raw11 - score q a (evaluate (anchored r)) at lo
  rw [anchored_zero hz hq ha hm,sub_zero,raw11_mean hq ha] at lo
  exact via_upper (bit_kernel ha) hq (sub_nonneg.mp lo)

/-- Only finite certificates remain as hypotheses. The conclusion uses
the minimum fraction of unordered monochromatic seven-sets. -/
theorem from_host_checks (a : Checks (price 1 A)) (b : Checks (price 2 B))
    (d : Checks six) (m : MarkedCheck) {C : ℝ}
    (h : Filter.Tendsto minimum Filter.atTop (𝓝 C)) :
    2231/100000000000 ≤ C :=
  conditional_record a b d (marked_of_check m) h

#print axioms marked_of_check
#print axioms from_host_checks
end Comparison.Tests
