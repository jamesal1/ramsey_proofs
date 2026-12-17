module
public import Orthant

/- Arithmetic on a product of two simplexes, with exact rational
   coefficients. "unit" supplies the linear forms equal to 1. -/
@[expose] public section
namespace Comparison.Forms
open Orthant

structure Form where
  p : Poly
  den : ℕ
  pos : 0 < den
  a : ℕ
  b : ℕ
structure Units where
  s : Poly
  t : Poly

noncomputable def ev (x : V → ℝ) (f : Form) : ℝ := val x f.p / f.den
def Valid (u : Units) (x : V → ℝ) : Prop := val x u.s = 1 ∧ val x u.t = 1

def atom (i : V) (a b : ℕ) : Form := ⟨axis i,1,by decide,a,b⟩
def rat (n : ℤ) (d : ℕ) : Form := ⟨lit n,max d 1,by omega,0,0⟩
def prod (f g : Form) : Form :=
  ⟨mul f.p g.p, f.den*g.den, Nat.mul_pos f.pos g.pos, f.a+g.a, f.b+g.b⟩
def pw (f : Form) (k : ℕ) : Form :=
  ⟨power f.p k, f.den^k, Nat.pow_pos f.pos, f.a*k, f.b*k⟩
def neg (f : Form) := prod (rat (-1) 1) f
def pad (u : Units) (f g : Form) : Poly :=
  mul (mul f.p (power u.s (g.a-f.a))) (power u.t (g.b-f.b))
def plus (u : Units) (f g : Form) : Form :=
  let a := max f.a g.a
  let b := max f.b g.b
  if f.den = g.den then
    ⟨add (pad u f g) (pad u g f), f.den, f.pos, a,b⟩
  else
    ⟨add (mul (lit g.den) (pad u f g)) (mul (lit f.den) (pad u g f)),
       f.den*g.den, Nat.mul_pos f.pos g.pos, a,b⟩

variable {x : V → ℝ} {u : Units}
theorem ev_atom (i : V) (a b : ℕ) : ev x (atom i a b) = x i := by simp [ev,atom]
theorem ev_rat (n : ℤ) (d : ℕ) (hd : 0 < d) :
    ev x (rat n d) = (n:ℝ) / d := by simp only [ev,rat,max_eq_left (show 1 ≤ d by omega),val_lit]
theorem ev_prod (f g : Form) : ev x (prod f g) = ev x f * ev x g := by
  simp [ev,prod,div_mul_div_comm]
theorem ev_pw (f : Form) (n : ℕ) : ev x (pw f n) = ev x f ^ n := by
  simp [ev,pw,div_pow]
theorem ev_neg (f : Form) : ev x (neg f) = -ev x f := by
  rw [neg,ev_prod,ev_rat _ _ (by decide)]
  norm_num
theorem ev_plus (h : Valid u x) (f g : Form) :
    ev x (plus u f g) = ev x f + ev x g := by
  have hf : (f.den:ℝ) ≠ 0 := by exact_mod_cast f.pos.ne'
  have hg : (g.den:ℝ) ≠ 0 := by exact_mod_cast g.pos.ne'
  unfold plus
  dsimp only
  split
  · rename_i e
    simp [ev,pad,h.1,h.2,e,add_div]
  · simp [ev,pad,h.1,h.2]
    field_simp


def verify (s : String) (f : Form) := check s f.p

theorem verified {f : Form} {s : String} (ok : verify s f) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ev x f :=
  div_nonneg (check_sound x s f.p ok hx) (Nat.cast_nonneg _)

def simplex : Units := ⟨add (add (axis 0) (axis 1)) (add (axis 2) (axis 3)), lit 1⟩
def square : Units := ⟨add (axis 0) (axis 1),add (axis 2) (axis 3)⟩
def coord (i : V) := atom i 1 0
def second (i : V) := atom i 0 1

theorem simplex_valid (hx : x 0 + x 1 + (x 2 + x 3) = 1) : Valid simplex x := by
  simp [Valid,simplex,hx]

theorem square_valid (hd : x 0 + x 1 = 1) (hu : x 2 + x 3 = 1) : Valid square x := by
  simp [Valid,square,hd,hu]

-- The 15 coefficients are numerators over 10^12 in graded order.
def coeff (r : List ℤ) (i : ℕ) := rat (r[i]?.getD 0) (10^12)

def quart (u : Units) (r : List ℤ) (d h : Form) : Form :=
  let f (k : ℕ) (a b : ℕ) := prod (coeff r k) (prod (pw d a) (pw h b))
  let z := plus u
  z (z (z (f 0 0 0) (f 1 1 0)) (z (f 2 0 1) (f 3 2 0)))
    (z (z (z (f 4 1 1) (f 5 0 2)) (z (f 6 3 0) (f 7 2 1)))
      (z (z (z (f 8 1 2) (f 9 0 3)) (z (f 10 4 0) (f 11 3 1)))
        (z (f 12 2 2) (z (f 13 1 3) (f 14 0 4)))))

noncomputable def co (r : List ℤ) (i : ℕ) : ℝ := ((r[i]?.getD 0 : ℤ) : ℝ) / 10^12
noncomputable def Q (r : List ℤ) (d h : ℝ) : ℝ :=
  co r 0 + co r 1*d + co r 2*h + co r 3*d^2 + co r 4*d*h + co r 5*h^2 +
  co r 6*d^3 + co r 7*d^2*h + co r 8*d*h^2 + co r 9*h^3 + co r 10*d^4 +
  co r 11*d^3*h + co r 12*d^2*h^2 + co r 13*d*h^3 + co r 14*h^4

theorem ev_coeff (r : List ℤ) (i : ℕ) : ev x (coeff r i) = co r i := by
  rw [coeff,ev_rat _ _ (by decide)]
  norm_num [co]

theorem ev_quart (h : Valid u x) (r : List ℤ) (a b : Form) :
    ev x (quart u r a b) = Q r (ev x a) (ev x b) := by
  simp only [quart,ev_plus h,ev_prod,ev_pw,ev_coeff,Q]
  ring

end Comparison.Forms
