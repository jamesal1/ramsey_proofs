module

public import Comparison
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/- Ordered iid positions, including repeated labels. K W p n is the
   unnormalized mass of an n-clique in the colour with kernel W. -/
@[expose] public noncomputable section
namespace Comparison

variable {α : Type} [Fintype α]

def pin (W : α → α → ℝ) (p : α → ℝ) (x : α) : α → ℝ := fun y => p y * W x y

def K (W : α → α → ℝ) (p : α → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ x, p x * K W (pin W p x) n

def opp (W : α → α → ℝ) : α → α → ℝ := fun i j => 1 - W i j

def mono (W : α → α → ℝ) (p : α → ℝ) (n : ℕ) := K W p n + K (opp W) p n
def root (W : α → α → ℝ) (p : α → ℝ) (n : ℕ) (x : α) :=
  K W (pin W p x) n + K (opp W) (pin (opp W) p x) n

def Law (p : α → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def Sym (W : α → α → ℝ) := ∀ i j, W i j = W j i

omit [Fintype α] in
theorem pins_comm (W U : α → α → ℝ) (p : α → ℝ) (x y : α) :
    pin W (pin U p x) y = pin U (pin W p y) x := by
  funext z
  unfold pin
  ring

omit [Fintype α] in
theorem opp_sym {W : α → α → ℝ} (h : Sym W) : Sym (opp W) :=
  fun x y => by unfold opp; rw [h x y]

theorem mono_succ (W : α → α → ℝ) (p : α → ℝ) (n : ℕ) :
    mono W p (n+1) = ∑ i, p i * root W p n i := by
  simp only [mono, root, K, mul_add, Finset.sum_add_distrib]

theorem K_cont (W : α → α → ℝ) (n : ℕ) : Continuous (fun p => K W p n) := by
  induction n with
  | zero => simp only [K]; exact continuous_const
  | succ n ih =>
    simp only [K]
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).mul (ih.comp (continuous_pi fun j =>
      (continuous_apply j).mul continuous_const))

-- A marked factor in any slot can be moved to slot zero.
theorem exchange {W : α → α → ℝ} (h : Sym W) (p v : α → ℝ) (n : ℕ) :
    (∑ x, p x * ∑ y, pin W v x y * K W (pin W (pin W p x) y) n) =
      ∑ y, v y * K W (pin W p y) (n+1) := by
  simp only [K, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [pins_comm W W p x y, show pin W v x y = v y * W y x by unfold pin; rw [h x y]]
  unfold pin
  ring

theorem K_deriv {W : α → α → ℝ} (h : Sym W) (n : ℕ)
    (p : ℝ → α → ℝ) (v : α → ℝ)
    (hv : ∀ x, HasDerivAt (fun t => p t x) (v x) 0) :
    HasDerivAt (fun t => K W (p t) (n+1))
      (((n:ℝ)+1) * ∑ x, v x * K W (pin W (p 0) x) n) 0 := by
  induction n generalizing p v with
  | zero =>
    simp only [K, mul_one, Nat.cast_zero, zero_add, one_mul]
    exact HasDerivAt.fun_sum (A := fun x t => p t x) fun i _ => hv i
  | succ n ih =>
    have hd (x : α) := (hv x).mul (ih (fun t => pin W (p t) x) (pin W v x)
      (fun y => (hv y).mul_const (W x y)))
    have hh := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun x t => p t x * K W (pin W (p t) x) (n+1)) (fun x _ => hd x)
    rw [Finset.sum_add_distrib] at hh
    have e := exchange h (p 0) v n
    simp only [mul_left_comm (p 0 _) ((n:ℝ)+1), ← Finset.mul_sum] at hh
    rw [e] at hh
    rw [Nat.cast_succ, add_mul _ 1, one_mul, add_comm (_ * _)]
    exact hh

theorem law_compact : IsCompact {p : α → ℝ | Law p} := by
  have e : {p : α → ℝ | Law p} = Set.Icc 0 1 ∩ {p | ∑ i, p i = 1} := by
    ext p
    constructor
    · rintro ⟨hp, hn⟩
      exact ⟨⟨hp, fun i => (Finset.single_le_sum (f := p) (fun j _ => hp j)
        (Finset.mem_univ i)).trans hn.le⟩, hn⟩
    · rintro ⟨⟨hp, _⟩, hn⟩
      exact ⟨hp, hn⟩
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)

theorem minimizer (W : α → α → ℝ) (n : ℕ) {p : α → ℝ} (hp : Law p) :
    ∃ q, Law q ∧ ∀ r, Law r → mono W q n ≤ mono W r n := by
  obtain ⟨q, hq, hm⟩ := law_compact.exists_isMinOn ⟨p,hp⟩
    ((K_cont W n).add (K_cont (opp W) n)).continuousOn
  exact ⟨q,hq,fun r hr => hm hr⟩

theorem stationarity {W : α → α → ℝ} (h : Sym W) (n : ℕ)
    {p : α → ℝ} (hp : Law p) (hm : ∀ r, Law r → mono W p (n+1) ≤ mono W r (n+1))
    (i : α) : p i * root W p n i = p i * mono W p (n+1) := by
  classical
  rcases (hp.1 i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul, zero_mul]
  let v := fun x => (if x = i then (1:ℝ) else 0) - p x
  let q := fun (t : ℝ) x => p x + t * v x
  have q0 : q 0 = p := by funext x; simp [q]
  have dv : ∀ x, HasDerivAt (fun t => q t x) (v x) 0 := by
    intro x
    simpa [q] using (((hasDerivAt_id' (0:ℝ)).mul_const (v x)).const_add (p x))
  have dm := (K_deriv h n q v dv).add (K_deriv (opp_sym h) n q v dv)
  have localMin : IsLocalMin (fun t => mono W (q t) (n+1)) 0 := by
    apply Filter.Eventually.mono (Ioo_mem_nhds (neg_neg_of_pos hi) zero_lt_one)
    intro t ht
    change mono W (q 0) (n+1) ≤ mono W (q t) (n+1)
    rw [q0]
    apply hm
    constructor
    · intro j
      have ht1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
      by_cases hj : j = i
      · subst j
        simp only [q,v,ite_true]
        rcases le_total 0 t with ht' | ht'
        · nlinarith [mul_nonneg ht1 hi.le]
        · nlinarith [ht.1, mul_nonpos_of_nonpos_of_nonneg ht' hi.le]
      · simp [q,v,hj]
        nlinarith [mul_nonneg ht1 (hp.1 j)]
    · simp [q,v, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp.2]
  have z := localMin.hasDerivAt_eq_zero dm
  rw [q0, ← mul_add, ← Finset.sum_add_distrib] at z
  have z' : (∑ x, v x * root W p n x) = 0 := by
    simp only [root,mul_add]
    exact (mul_eq_zero.mp z).resolve_left (by positivity)
  simp only [v,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,← mono_succ] at z'
  rw [sub_eq_zero.mp z']

end Comparison
