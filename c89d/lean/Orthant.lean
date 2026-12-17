module
public import Comparison
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- Exact nonnegativity checker on the four-dimensional orthant.
   Sorting need not be trusted: any permutation preserves the value.
   A bad split plan can only cause failure, never omit a subdomain. -/
@[expose] public section
namespace Comparison.Orthant
abbrev V := Fin 4
structure E where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr
def pack (f : V → ℕ) : E := ⟨f 0, f 1, f 2, f 3⟩
def atV (e : E) (i : V) : ℕ :=
  if i = 0 then e.a else if i = 1 then e.b else if i = 2 then e.c else e.d
@[simp] theorem at_pack (f : V → ℕ) (i : V) : atV (pack f) i = f i := by
  fin_cases i <;> rfl

abbrev Term := E × ℤ
abbrev Poly := List Term
noncomputable def powV (x : V → ℝ) (e : E) := ∏ i, x i ^ atV e i
noncomputable def term (x : V → ℝ) (t : Term) := (t.2 : ℝ) * powV x t.1
noncomputable def val (x : V → ℝ) (p : Poly) := (p.map (term x)).sum

def key (e : E) := e.a + 32 * (e.b + 32 * (e.c + 32 * e.d))

def join (t : Term) : Poly → Poly
  | [] => [t]
  | s :: l => if t.1 = s.1 then (s.1, t.2+s.2) :: l else t :: s :: l

def collect (p : Poly) : Poly :=
  (p.mergeSort fun t s => key t.1 ≤ key s.1).foldr join []

variable (x : V → ℝ)

@[simp] theorem val_nil : val x [] = 0 := rfl
@[simp] theorem val_cons (t : Term) (p : Poly) :
    val x (t :: p) = term x t + val x p := by simp [val]
@[simp] theorem val_append (p q : Poly) :
    val x (p ++ q) = val x p + val x q := by simp [val]

theorem val_join (t : Term) (p : Poly) :
    val x (join t p) = term x t + val x p := by
  cases p with
  | nil => simp [join]
  | cons s l =>
    simp only [join]
    split
    · rename_i h
      simp only [val_cons, term, h, Int.cast_add]
      ring
    · simp

@[simp] theorem val_collect (p : Poly) : val x (collect p) = val x p := by
  have aux (q : Poly) : val x (q.foldr join []) = val x q := by
    induction q with
    | nil => rfl
    | cons t l ih => rw [List.foldr_cons, val_join, ih, val_cons]
  unfold collect
  rw [aux]
  exact ((List.mergeSort_perm _ _).map (term x)).sum_eq

def good (p : Poly) : Bool := p.all fun t => 0 ≤ t.2

theorem good_sound (p : Poly) (h : good p) (hx : ∀ i, 0 ≤ x i) : 0 ≤ val x p := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  have ht' : 0 ≤ t.2 := of_decide_eq_true (List.all_eq_true.mp h t ht)
  exact mul_nonneg (by exact_mod_cast ht')
    (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

-- A small arithmetic language. Distribution and collecting like terms
-- are proved correct before any certificate is evaluated.
def mon (c : ℤ) (e : E) : Poly := [(e,c)]
def lit (c : ℤ) := mon c (pack fun _ => 0)
def axis (i : V) := mon 1 (pack fun k => if k = i then 1 else 0)
def times (t s : Term) : Term :=
  (pack (fun i => atV t.1 i + atV s.1 i), t.2 * s.2)
def mul (p q : Poly) := collect (p.flatMap fun t => q.map (times t))
def add (p q : Poly) := collect (p ++ q)
def power (p : Poly) : ℕ → Poly
  | 0 => lit 1
  | n+1 => mul (power p n) p

@[simp] theorem val_lit (c : ℤ) : val x (lit c) = c := by
  simp [lit,mon,term,powV]
@[simp] theorem val_axis (i : V) : val x (axis i) = x i := by
  simp [axis,mon,term,powV]
@[simp] theorem val_add (p q : Poly) : val x (add p q) = val x p + val x q := by simp [add]
theorem term_times (s t : Term) : term x (times s t) = term x s * term x t := by
  simp only [term, times, Int.cast_mul,powV,at_pack,pow_add,Finset.prod_mul_distrib]
  ring
@[simp] theorem val_mul (p q : Poly) : val x (mul p q) = val x p * val x q := by
  unfold mul
  rw [val_collect]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.flatMap_cons, val_append, ih, val_cons, add_mul]
    simp only [val, List.map_map, Function.comp_def, term_times, List.sum_map_mul_left]
@[simp] theorem val_power (p : Poly) (n : ℕ) : val x (power p n) = val x p ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, val_mul, ih, pow_succ]

-- Replace the j-th coordinate by the sum of coordinates i and j.
def shiftTerm (i j : V) (t : Term) : Poly :=
  let n := atV t.1 j
  (List.range (n+1)).map fun r =>
    (pack (fun k => (if k = j then 0 else atV t.1 k) +
       (if k = i then r else 0) + (if k = j then n-r else 0)),
       t.2 * n.choose r)
def shift (i j : V) (p : Poly) := collect (p.flatMap (shiftTerm i j))
noncomputable def shifted (i j : V) (x : V → ℝ) (k : V) :=
  if k = j then x i + x j else x k

theorem single_prod (i : V) (m : ℕ) :
    (∏ k, x k ^ (if k = i then m else 0)) = x i ^ m := by
  simp_rw [show ∀ k, x k ^ (if k = i then m else 0) = if k = i then x k ^ m else 1
    from fun k => by split <;> simp]
  simp

theorem shift_term (i j : V) (t : Term) :
    val x (shiftTerm i j t) = term (shifted i j x) t := by
  let n := atV t.1 j
  let a := ∏ k, x k ^ (if k = j then 0 else atV t.1 k)
  have h : powV (shifted i j x) t.1 = a * (x i+x j)^n := by
    have e (k : V) : shifted i j x k ^ atV t.1 k =
        x k ^ (if k = j then 0 else atV t.1 k) *
          (if k = j then (x i+x j)^n else 1) := by
      by_cases hk : k = j <;> simp [hk, shifted, n]
    simp only [powV, e, Finset.prod_mul_distrib]
    simp [a]
  unfold val shiftTerm
  simp only [List.map_map, Function.comp_def, term]
  rw [h, add_pow, Finset.mul_sum, Finset.mul_sum]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [powV, at_pack, pow_add, Finset.prod_mul_distrib, single_prod,
    Int.cast_mul, Int.cast_natCast]
  unfold n a
  ring

theorem shift_val (i j : V) (p : Poly) : val x (shift i j p) = val (shifted i j x) p := by
  unfold shift
  rw [val_collect]
  induction p with
  | nil => rfl
  | cons t l ih => rw [List.flatMap_cons, val_append, shift_term, ih, val_cons]

-- After the shear, double the other coordinates so the operation is
-- exactly a midpoint split, even for a nonhomogeneous polynomial.
def factor (i : V) (e : E) : ℤ :=
  ∏ k, (if k = i then (1:ℤ) else 2) ^ atV e k
def child (i j : V) (p : Poly) : Poly :=
  (shift i j p).map fun t => (t.1, t.2 * factor i t.1)

noncomputable def scaled (i : V) (x : V → ℝ) (k : V) := (if k = i then 1 else 2) * x k
theorem child_val (i j : V) (p : Poly) :
    val x (child i j p) = val (shifted i j (scaled i x)) p := by
  rw [← shift_val]
  unfold child
  generalize shift i j p = q
  induction q with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, val_cons, ih, val_cons]
    simp only [term,powV,scaled,mul_pow,Finset.prod_mul_distrib,factor]
    simp [mul_assoc]

theorem half (hx : ∀ k, 0 ≤ x k) (i j : V) (hij : i ≠ j) (h : x i ≤ x j) :
    ∃ y, (∀ k, 0 ≤ y k) ∧ shifted i j (scaled i y) = x := by
  refine ⟨fun k => if k = i then x i else if k = j then (x j-x i)/2 else x k/2, ?_, ?_⟩
  · intro k
    dsimp only
    split
    · exact hx i
    split
    · exact div_nonneg (sub_nonneg.mpr h) (by norm_num)
    · exact div_nonneg (hx _) (by norm_num)
  funext k
  by_cases hki : k = i
  · simp [hki, shifted, scaled, hij]
  by_cases hkj : k = j
  · simp [hkj, shifted, scaled, Ne.symm hij]; ring
  simp [shifted, scaled, hki, hkj]; ring

inductive Plan where
  | leaf
  | node (i j : V) (left right : Plan)

def test : Plan → Poly → Bool
  | .leaf, p => good p
  | .node i j l r, p => i != j && test l (child i j p) && test r (child j i p)

theorem test_sound (t : Plan) (p : Poly) (ok : test t p) (hx : ∀ k, 0 ≤ x k) :
    0 ≤ val x p := by
  induction t generalizing p x with
  | leaf => exact good_sound x p ok hx
  | node i j l r hl hr =>
    simp only [test, Bool.and_eq_true,bne_iff_ne] at ok
    rcases le_total (x i) (x j) with h | h
    · obtain ⟨y,hy,ey⟩ := half x hx i j ok.1.1 h
      simpa only [child_val,ey] using hl y _ ok.1.2 hy
    · obtain ⟨y,hy,ey⟩ := half x hx j i (Ne.symm ok.1.1) h
      simpa only [child_val,ey] using hr y _ ok.2 hy

-- A preorder string supplies hints only. Missing nodes become leaves,
-- which still have to pass the coefficient test.
def parse : ℕ → List Char → Plan × List Char
  | 0, s => (.leaf, s)
  | _+1, [] => (.leaf, [])
  | n+1, a :: s =>
    if a == '.' then (.leaf, s) else
    let k := a.toNat - 'A'.toNat
    let (l,s') := parse n s
    let (r,s'') := parse n s'
    (.node ⟨k/4%4, by omega⟩ ⟨k%4, by omega⟩ l r, s'')

def check (s : String) (p : Poly) : Bool := test (parse 96 s.toList).1 (collect p)
theorem check_sound (s : String) (p : Poly) (h : check s p) (hx : ∀ k, 0 ≤ x k) :
    0 ≤ val x p := by
  simpa only [val_collect] using test_sound x (parse 96 s.toList).1 (collect p) h hx
end Comparison.Orthant
