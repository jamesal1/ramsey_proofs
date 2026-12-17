module
public import TransferAverage
meta import Root5
meta import RootData

/- Verify colour and outsider symmetries of the rooted correction,
then identify its lookup on every ordered marked host. -/
@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

open RootData Numeric

def lift4 (q : Outer) : Fin 5 → Fin 5 := Fin.cases 0 (fun i => (q i).succ)
def recolour (g : G) (b : Bool) (q : Outer) : G :=
  fun i j => decide (g (lift4 q i) (lift4 q j) = b)

theorem rooted_table : ∀ v : Fin 10 → Bool, ∀ q : Outer, ∀ b : Bool,
    entry (RootData.decode v) = entry (recolour (RootData.decode v) b q) := by
  native_decide

theorem same_entry {g f : G} (h : ∀ i j, i ≠ j → g i j = f i j) : entry g = entry f := by
  unfold entry RootData.code
  simp only [h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide),h 0 3 (by decide),
    h 1 3 (by decide),h 2 3 (by decide),h 0 4 (by decide),h 1 4 (by decide),
    h 2 4 (by decide),h 3 4 (by decide)]

theorem entry_eq (g : G) (hg : Catalogue.Symmetric g) (b : Bool) (q : Outer) :
    entry g = entry (recolour g b q) := by
  have inj : Function.Injective (lift4 q) := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [lift4,show ∀ u : U, 0 ≠ u.succ from fun u => (Fin.succ_pos u).ne]
  have e := decode_edge g hg
  rw [← same_entry e,rooted_table _ q b]
  apply same_entry
  intro i j ne
  simp only [recolour,e _ _ (inj.ne ne)]

def Scene.rootCode (F : Scene) (i : I) :=
  let v := fun u => (D (F.mask u) i).val
  let l := fun u w => (F.edge u w).val
  v 0 + 2*v 1 + 4*l 0 1 + 8*v 2 + 16*l 0 2 + 32*l 1 2 +
    64*v 3 + 128*l 0 3 + 256*l 1 3 + 512*l 2 3

def Scene.rootEntry (F : Scene) (i : I) := RootData.table[F.rootCode i]?.getD 0

theorem code_eq {a : Host} {b : Bool} {F : Scene} {p : Small} {q : Outer}
    (h : Shows a b (F.reindex p q)) :
    RootData.code (recolour (rootGraph a) b q.symm) = F.rootCode (p 0) := by
  let g := recolour (rootGraph a) b q.symm
  have e (d : B) (r : Bool) (k : ℕ) (hr : r = true ↔ d.val = 1) :
      (if r then k else 0) = k*d.val := by
    fin_cases d <;> cases r <;> simp_all only [mul_zero,mul_one,
      Bool.false_eq_true,ite_false,ite_true,iff_self,zero_ne_one,iff_false,iff_true,not_true_eq_false]
  have cross (u : U) (k : ℕ) :
      (if g 0 u.succ then k else 0) = k*(D (F.mask u) (p 0)).val := by
    apply e
    simp only [g,recolour,rootGraph,pull,lift4,Fin.cases_zero,Fin.cases_succ,
      decide_eq_true_eq,h.cross,Scene.reindex,act_bits,Equiv.apply_symm_apply,D_one]
  have pair (u v : U) (ne : u ≠ v) (k : ℕ) :
      (if g u.succ v.succ then k else 0) = k*(F.edge u v).val := by
    apply e
    simp only [g,recolour,rootGraph,pull,lift4,Fin.cases_succ,
      decide_eq_true_eq,h.outside _ _ (q.symm.injective.ne ne),Scene.reindex,
      Equiv.apply_symm_apply]
  change RootData.code g = _
  unfold RootData.code
  rw [show (1 : Fin 5) = (0 : U).succ by rfl, show (2 : Fin 5) = (1 : U).succ by rfl,
    show (3 : Fin 5) = (2 : U).succ by rfl, show (4 : Fin 5) = (3 : U).succ by rfl]
  rw [cross 0,cross 1,pair 0 1 (by decide),cross 2,pair 0 2 (by decide),
    pair 1 2 (by decide),cross 3,pair 0 3 (by decide),pair 1 3 (by decide),
    pair 2 3 (by decide),one_mul]
  rfl

theorem inside_eq {a : Host} {b : Bool} (h : Front a b) (i j : I) (ne : i ≠ j) :
    insideEdge a i j = if b then 1 else 0 := by rw [insideEdge,bit,h i j ne]

theorem anchor_eq {a : Host} {b : Bool} {F : Scene} {p : Small} {q : Outer}
    (h : Shows a b (F.reindex p q)) :
    evaluate (anchored correction) a = (F.rootEntry (p 0) : ℝ) / den := by
  rw [anchor,entry_eq (rootGraph a) (fun _ _ => h.sym _ _) b q.symm,entry,code_eq h]
  cases b <;> simp (disch := decide) [group6_eq h.front,inside_eq h.front,Scene.rootEntry]

theorem root_eq (F : Scene) (d : Numeric.Mark) (e : Encodes d F) :
    Numeric.root scores d = (∑ i, F.rootEntry i) * (Z/(7*20000000000000)) := by
  have t : scores.roots = RootData.table := rfl
  unfold Numeric.root
  rw [range_sum]
  have m (i : ℕ) (hi : i < 4) : d.miss[i]?.getD 0 = (F.mask ⟨i,hi⟩).val := e.1 ⟨i,hi⟩
  have l (i j : ℕ) (hi : i < 4) (hj : j < 4) :
      link d i j = (F.edge ⟨i,hi⟩ ⟨j,hj⟩).val := e.2 ⟨i,hi⟩ ⟨j,hj⟩
  simp (disch := decide) only [t,Scene.rootEntry,Scene.rootCode,D,PairMoments.bit,m,l]
  rfl

theorem root_sum (F : Scene) (d : Numeric.Mark) (e : Encodes d F)
    (A : Small → Host) (b : Bool) (q : Outer) (h : ∀ p, Shows (A p) b (F.reindex p q)) :
    (Z : ℝ) * (∑ p, evaluate (anchored correction) (A p)) =
      5040 * (Numeric.root scores d : ℝ) := by
  simp only [anchor_eq (h _),root_eq F d e,Int.cast_mul,Int.cast_sum]
  rw [single_average (fun i => (F.rootEntry i : ℝ) / den)]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  norm_num [Z,den]; ring

end Comparison.Relabel
