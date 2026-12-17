module
public import Loss
/- A test consumes exactly n fresh iid positions, in addition to
   any named positions I. Its value depends only on the induced graph.
   The constructors below compile the marked inequality to eleven slots. -/
@[expose] public noncomputable section
namespace Comparison.Tests
open Flags
abbrev Rel (X : Type) := X → X → ℝ
abbrev Test (I : Type) (n : ℕ) := Rel (I ⊕ Fin n) → ℝ

variable {X I J : Type} {m n : ℕ}
def sub {Y : Type} (W : Rel X) (a : Y → X) : Rel Y := fun x y => W (a x) (a y)
def mix (x : I → X) (v : Fin n → X) := Sum.elim x v

def run [Fintype X] (W : Rel X) (p : X → ℝ) (x : I → X) (t : Test I n) :=
  draw p fun v => t (sub W (mix x v))

def fixed (n : ℕ) (f : Rel I → ℝ) : Test I n := fun W => f (sub W Sum.inl)
def const (I : Type) (n : ℕ) (c : ℝ) : Test I n := fixed n (fun _ => c)
def linear (a : ℝ) (t : Test I n) : Test I n := fun W => a*t W
def plus (s t : Test I n) : Test I n := fun W => s W + t W
def rename (f : J → I) (t : Test J n) : Test I n :=
  fun W => t (sub W (Sum.map f id))
def times (s : Test I m) (t : Test I n) : Test I (m+n) :=
  fun W => s (sub W (Sum.map id (fun i => finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin n)))) *
    t (sub W (Sum.map id (fun i => finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin n))))
def pad (n : ℕ) (s : Test I m) : Test I (m+n) := times s (const I n 1)
def extend (x : I → X) (y : X) : Option I → X
  | none => y
  | some i => x i
def bindPos : Option I ⊕ Fin n → I ⊕ Fin (n+1)
  | .inl none => .inr 0
  | .inl (some i) => .inl i
  | .inr j => .inr j.succ
def fresh (t : Test (Option I) n) : Test I (n+1) := fun W => t (sub W bindPos)

variable [Fintype X] (W : Rel X) {p : X → ℝ} (x : I → X)

theorem run_fixed (hp : Law p) (n : ℕ) (f : Rel I → ℝ) :
    run W p x (fixed n f) = f (sub W x) := draw_const (I := Fin n) hp (f (sub W x))
theorem run_const (hp : Law p) (n : ℕ) (c : ℝ) :
    run W p x (const I n c) = c := draw_const (I := Fin n) hp _
theorem run_linear (a : ℝ) (t : Test I n) :
    run W p x (linear a t) = a * run W p x t := draw_mul p _ _
theorem run_plus (s t : Test I n) :
    run W p x (plus s t) = run W p x s + run W p x t := draw_add p _ _

theorem run_rename (f : J → I) (t : Test J n) :
    run W p x (rename f t) = run W p (x ∘ f) t := by
  unfold run draw rename
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : mix x v ∘ Sum.map f id = mix (x ∘ f) v := by funext a; cases a <;> rfl
  change _ * t (sub W (mix x v ∘ Sum.map f id)) = _
  rw [e]

theorem run_times (s : Test I m) (t : Test I n) :
    run W p x (times s t) = run W p x s * run W p x t := by
  let f (v : Fin m → X) := s (sub W (mix x v))
  let g (v : Fin n → X) := t (sub W (mix x v))
  let φ (v : Fin m ⊕ Fin n → X) := f (v ∘ Sum.inl) * g (v ∘ Sum.inr)
  have h := (reindex p (finSumFinEquiv (m := m) (n := n)) φ).trans (independent p f g)
  apply Eq.trans _ h
  unfold run draw
  refine Finset.sum_congr rfl fun v _ => ?_
  have a : mix x v ∘ Sum.map id (fun i => finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin n)) =
      mix x (v ∘ finSumFinEquiv ∘ Sum.inl) := by funext i; cases i <;> rfl
  have b : mix x v ∘ Sum.map id (fun i => finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin n)) =
      mix x (v ∘ finSumFinEquiv ∘ Sum.inr) := by funext i; cases i <;> rfl
  dsimp only [φ,f,g,Function.comp_assoc]
  rw [← a,← b]
  rfl

theorem run_pad (hp : Law p) (n : ℕ) (s : Test I m) :
    run W p x (pad n s) = run W p x s := by rw [pad,run_times,run_const W x hp,mul_one]

theorem run_fresh (t : Test (Option I) n) :
    run W p x (fresh t) = ∑ y, p y * run W p (extend x y) t := by
  unfold run draw
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  let z := Fin.cons (α := fun _ => X) y v
  have e : mix x z ∘ bindPos = mix (extend x y) v := by
    funext i
    rcases i with (_|i)
    · rename_i a; cases a <;> simp [mix,z,bindPos,extend]
    · simp [mix,z,bindPos]
  change (∏ i, p (z i)) * t (sub W (mix x z ∘ bindPos)) = _
  rw [e,Fin.prod_univ_succ]
  simp [z,mul_assoc]

def gate (f : Rel I → ℝ) (s : Test I n) : Test I n :=
  fun a => f (sub a Sum.inl) * s a
theorem run_gate (f : Rel I → ℝ) (s : Test I n) :
    run W p x (gate f s) = f (sub W x) * run W p x s := by
  exact draw_mul p (f (sub W x)) (fun v => s (sub W (mix x v)))

def tone (i : Bool) (a : Rel I) : Rel I := if i then a else opp a
def switch (i : Bool) (a : Rel I) : Rel I := opp (tone i a)

abbrev Rule (I : Type) := Rel (Option I) → ℝ
def wt (W : Rel X) (p : X → ℝ) (x : I → X) (q : Rule I) (y : X) :=
  p y * q (sub W (extend x y))
def restrict (q : Rule I) (j : I) (i : Bool) : Rule I :=
  fun a => q a * tone i a (some j) none
def weaken (q : Rule I) : Rule (Option I) :=
  fun a => q (sub a (Option.map some))
def next (q : Rule I) (i : Bool) := restrict (weaken q) none i
def unit (I : Type) : Rule I := fun _ => 1

omit [Fintype X] in
theorem wt_unit : wt W p x (unit I) = p := by funext y; simp [wt,unit]
omit [Fintype X] in
theorem wt_weaken (q : Rule I) (y : X) :
    wt W p (extend x y) (weaken q) = wt W p x q := by
  funext t
  have e : extend (extend x y) t ∘ Option.map some = extend x t := by
    funext i; cases i <;> rfl
  change p t * q (sub W (extend (extend x y) t ∘ Option.map some)) = _
  rw [e]; rfl
omit [Fintype X] in
theorem wt_restrict (q : Rule I) (j : I) (i : Bool) :
    wt W p x (restrict q j i) = pin (tone i W) (wt W p x q) (x j) := by
  funext y; cases i <;> simp [wt,restrict,tone,pin,sub,extend,opp,mul_assoc]
omit [Fintype X] in
theorem wt_next (q : Rule I) (i : Bool) (y : X) :
    wt W p (extend x y) (next q i) = pin (tone i W) (wt W p x q) y := by
  rw [next,wt_restrict,wt_weaken]; rfl

def summation (q : Rule I) (s : Test (Option I) n) : Test I (n+1) := fresh (gate q s)
theorem run_sum (q : Rule I) (s : Test (Option I) n) :
    run W p x (summation q s) = ∑ y, wt W p x q y * run W p (extend x y) s := by
  rw [summation,run_fresh]
  simp only [run_gate,wt,mul_assoc]

def massTest (q : Rule I) : Test I 1 := summation q (const _ 0 1)
theorem run_mass (hp : Law p) (q : Rule I) :
    run W p x (massTest q) = Sampling.mass (wt W p x q) := by
  rw [massTest,run_sum]; simp only [run_const W _ hp,mul_one,Sampling.mass]

def clique (i : Bool) : (k : ℕ) → {I : Type} → Rule I → Test I k
  | 0, I, _ => const I 0 1
  | k+1,_,q => summation q (clique i k (next q i))

theorem run_clique (hp : Law p) (i : Bool) (k : ℕ) (q : Rule I) :
    run W p x (clique i k q) = K (tone i W) (wt W p x q) k := by
  induction k generalizing I with
  | zero => rw [clique,run_const W _ hp,K]
  | succ k ih =>
    rw [clique,run_sum,K]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih,wt_next]

-- Draw a clique, tracking the hits on a previously named outsider.
-- The payoff uses a further m independent labels.
def track (i : Bool) : (k : ℕ) → {I : Type} → Rule I → I → (ℕ → Test I m) → Test I (m+k)
  | 0,_,_,_,f => f 0
  | k+1,_,q,y,f =>
    let r := next q i
    summation q (plus
      (gate (fun a => tone i a (some y) none)
        (track i k r (some y) (fun l => rename some (f (l+1)))))
      (gate (fun a => 1-tone i a (some y) none)
        (track i k r (some y) (fun l => rename some (f l)))))

theorem run_track (i : Bool) (k : ℕ) (q : Rule I) (y : I) (f : ℕ → Test I m) :
    run W p x (track i k q y f) =
    Sampling.hits (tone i W) (wt W p x q) (x y) k (fun l => run W p x (f l)) := by
  induction k generalizing I with
  | zero => rw [track,Sampling.hits]
  | succ k ih =>
    rw [track,run_sum,Sampling.hits]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [run_plus,run_gate,ih,wt_next,run_rename]
    have ex : extend x t ∘ some = x := rfl
    rw [ex]
    cases i <;> rfl

end Comparison.Tests
