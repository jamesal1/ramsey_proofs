module
public import Edge89
@[expose] public noncomputable section
namespace Comparison.Sampling
open Box89 Forms Data89 Local89 Orthant
variable {α : Type} [Fintype α] {p : α → ℝ} {W : α → α → ℝ}

-- Count an ordered clique in colour T with one fixed outsider y.
-- The payoff receives the number of hits on the clique, excluding
-- any positions already pinned in p.
def hits (T : α → α → ℝ) (p : α → ℝ) (y : α) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => ∑ i, p i * (T y i * hits T (pin T p i) y n (fun k => f (k+1)) +
      (1-T y i)*hits T (pin T p i) y n f)

theorem hits_mono (w : Kernel W) (hp : ∀ i, 0 ≤ p i) (y : α) (n : ℕ) (f g : ℕ → ℝ)
    (h : ∀ k ≤ n, f k ≤ g k) : hits W p y n f ≤ hits W p y n g := by
  induction n generalizing p f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [hits,hits]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (ih (pin_nn w hp i) _ _ ?_) (w.lo y i))
      (mul_le_mul_of_nonneg_left (ih (pin_nn w hp i) _ _ ?_) (sub_nonneg.mpr (w.hi y i)))) (hp i)
    · exact fun k hk => h (k+1) (by omega)
    · exact fun k hk => h k (by omega)

theorem hits_const (W : α → α → ℝ) (p : α → ℝ) (y : α) (n : ℕ) (b : ℝ) :
    hits W p y n (fun _ => b) = K W p n * b := by
  induction n generalizing p with
  | zero => simp [hits,K]
  | succ n ih =>
    rw [hits,K,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    ring

theorem hits_add (W : α → α → ℝ) (p : α → ℝ) (y : α) (n : ℕ) (f g : ℕ → ℝ) :
    hits W p y n (fun k => f k + g k) = hits W p y n f + hits W p y n g := by
  induction n generalizing p f g with
  | zero => rfl
  | succ n ih =>
    rw [hits,hits,hits, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih _ (fun k => f (k+1)) (fun k => g (k+1)),ih]
    ring

theorem hits_miss (W : α → α → ℝ) (p : α → ℝ) (y : α) (n : ℕ) (b : ℝ) :
    hits W p y n (fun k => if k = 0 then b else 0) = K W (pin (opp W) p y) n * b := by
  induction n generalizing p with
  | zero => simp [hits,K]
  | succ n ih =>
    rw [hits,K,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Nat.succ_ne_zero, ite_false, hits_const, ih]
    rw [pins_comm W (opp W) p y i]
    unfold pin opp
    ring

-- The four-symbol law in clique colour W. The other orientation
-- complements both bits, so it is exactly this array for opp W.
def reports (W : α → α → ℝ) (p : α → ℝ) (x y : α) (i : V) : ℝ :=
  if i = 0 then common (opp W) p x y else if i = 1 then mixed W p x y
  else if i = 2 then mixed W p y x else common W p x y

omit [Fintype α] in
@[simp] theorem flip_flip (W : α → α → ℝ) : opp (opp W) = W := by
  funext i j
  simp [opp]

theorem common_swap (W : α → α → ℝ) (p : α → ℝ) (x y : α) :
    common W p y x = common W p x y := by unfold common both; rw [pins_comm]

theorem reports_nn (w : Kernel W) (hp : Law p) (x y : α) :
    ∀ i, 0 ≤ reports W p x y i := by
  intro i
  unfold reports
  split
  · exact (range w.flip hp x y).1
  split
  · exact (range w hp x y).2.1
  split
  · exact (range w hp y x).2.1
  exact (range w hp x y).1

theorem reports_sum (W : α → α → ℝ) (hp : Law p) (x y : α) :
    let r := reports W p x y
    r 0 + r 1 + (r 2 + r 3) = 1 := by
  change common (opp W) p x y + mixed W p x y +
    (mixed W p y x + common W p x y) = 1
  have e := decompose (opp W) p x y
  rw [mixed_flip,deg_flip hp] at e
  linarith only [e,decompose W p x y]

def idx (hit : Bool) (k : ℕ) : ℕ :=
  if hit then if k = 6 then 13 else 2*k+2 else if k = 0 then 0 else 2*k-1
theorem idx_hit (i : Bool) (k : ℕ) (hk : k ≤ 6) :
    idx i k < 14 ∧ hit (idx i k) = i ∧
    (idx i k = 0 ↔ i = false ∧ k=0) ∧ (idx i k = 2 ↔ i = true ∧ k=0) := by
  have h : ∀ i : Bool, ∀ j : Fin 7, idx i j.val < 14 ∧ hit (idx i j.val) = i ∧
      (idx i j.val = 0 ↔ i = false ∧ j.val=0) ∧ (idx i j.val = 2 ↔ i = true ∧ j.val=0) :=
    by decide
  exact h i ⟨k, by omega⟩

def g (W : α → α → ℝ) (p : α → ℝ) (x y : α) := Q weight (degree W p x) (mixed W p x y)
def eps : ℝ := 49/100*margin
def transPay (W : α → α → ℝ) (p : α → ℝ) (x y : α) (i : Bool) (k : ℕ) :=
  U (row (idx i k)) (reports (if i then W else opp W) p x y)
def penalty (W : α → α → ℝ) (p : α → ℝ) (x y : α) (i : Bool) :=
  c * (if i then g W p x y else g W p y x)

theorem local_pay (w : Kernel W) (hp : Law p) (x y : α) (i : Bool) (k : ℕ) (hk : k ≤ 6) :
    transPay W p x y i k + (if k = 0 then penalty W p x y i else 0) ≤ mom W p x y + eps := by
  obtain ⟨ht,hi,h0,h2⟩ := idx_hit i k hk
  let T := if i then W else opp W
  have wt : Kernel T := by unfold T; split <;> first | exact w | exact w.flip
  have b := local_bound _ ht _ (reports_nn wt hp x y) (reports_sum T hp x y)
  have e1 : mixed W p x y + common W p x y = degree W p x := by
    rw [add_comm,decompose]
  have e2 : mixed W p y x + common W p x y = degree W p y := by
    rw [add_comm,← common_swap W p x y,decompose]
  have e3 : common W p x y + mixed W p y x = degree W p y := by rw [add_comm,e2]
  have e4 : common W p x y + mixed W p x y = degree W p x := decompose _ _ _ _
  unfold transPay penalty g mom eps
  unfold G at b
  dsimp only [T] at b
  simp only [hi,h0,h2] at b
  cases i <;> by_cases hz : k = 0 <;>
    simp [hz,reports,mixed_flip,e1,e2,e3,e4] at b ⊢ <;>
    linarith only [b]

-- Apply the local certificate to all completions of each marked edge.
def transition (W : α → α → ℝ) (p : α → ℝ) (x y : α) : ℝ :=
  hits W (pin W p x) y 6 (transPay W p x y true) +
  hits (opp W) (pin (opp W) p x) y 6 (transPay W p x y false)

def front (W : α → α → ℝ) (p : α → ℝ) (x y : α) :=
  K W (cross W p x y) 6 * (c * g W p x y)
def back (W : α → α → ℝ) (p : α → ℝ) (x y : α) :=
  K (opp W) (cross W p x y) 6 * (c * g W p x y)

theorem rooted_transition (w : Kernel W) (hp : Law p) (x y : α) :
    transition W p x y + (front W p x y + back W p y x) ≤
      root W p 6 x * (mom W p x y + eps) := by
  have step (i : Bool) (T : α → α → ℝ) (ht : Kernel T) :=
    hits_mono ht (pin_nn ht hp.1 x) y 6
      (fun k => transPay W p x y i k + (if k = 0 then penalty W p x y i else 0))
      (fun _ => mom W p x y + eps) (local_pay w hp x y i)
  have r := step true W w
  have b := step false (opp W) w.flip
  rw [hits_add _ _ _ _ (transPay W p x y true) (fun k => if k=0 then penalty W p x y true else 0),
    hits_miss, hits_const] at r
  rw [hits_add _ _ _ _ (transPay W p x y false) (fun k => if k=0 then penalty W p x y false else 0),
    hits_miss, hits_const,flip_flip,pins_comm W (opp W) p x y] at b
  unfold transition front back root cross
  simp only [penalty,Bool.false_eq_true,ite_true,ite_false] at r b
  linarith only [r,b]

def Tsum (W : α → α → ℝ) (p : α → ℝ) := edge W p (transition W p)
def Bsum (W : α → α → ℝ) (p : α → ℝ) := edge W p (mixedCharge W p)

theorem conditional_local (w : Kernel W) (hp : Law p)
    (hm : ∀ r, Law r → mono W p 7 ≤ mono W r 7) :
    Tsum W p + c * Bsum W p ≤
      mono W p 7 * (M W p + eps * edge W p (fun _ _ => 1)) := by
  have a := edge_mono w hp (f := fun x y => transition W p x y + (front W p x y + back W p y x))
    (g := fun x y => root W p 6 x * (mom W p x y + eps)) (rooted_transition w hp)
  have split (f g : α → α → ℝ) :
      edge W p (fun x y => f x y + g x y) = edge W p f + edge W p g := by
    simp only [edge,mul_add,Finset.sum_add_distrib]
  rw [split (transition W p) (fun x y => front W p x y + back W p y x),
    split (front W p) (fun x y => back W p y x), swap w p (back W p)] at a
  have b : edge W p (front W p) + edge W p (back W p) = c * Bsum W p := by
    simp only [Bsum,edge,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold front back mixedCharge g mono
    ring
  rw [b] at a
  apply a.trans
  apply le_of_eq
  simp only [M,edge,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e := stationarity w.symm 6 hp hm i
  calc
    _ = (p i * root W p 6 i) * (p j * W i j * (mom W p i j + eps)) := by ring
    _ = _ := by rw [e]; ring

theorem conditional (w : Kernel W) (hp : Law p)
    (hm : ∀ r, Law r → mono W p 7 ≤ mono W r 7) :
    Tsum W p + Tsum (opp W) p + c * (Bsum W p + Bsum (opp W) p) ≤
      mono W p 7 * (M W p + M (opp W) p + eps) := by
  have flip (q : α → ℝ) : mono (opp W) q 7 = mono W q 7 := by
    rw [mono,flip_flip,add_comm]; rfl
  have a := conditional_local w hp hm
  have b := conditional_local w.flip hp (by simp only [flip]; exact hm)
  rw [flip] at b
  have e := congrArg (fun r => mono W p 7 * eps * r) (total hp W)
  linarith only [a,b,e]

end Comparison.Sampling
