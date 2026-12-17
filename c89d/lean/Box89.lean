module
public import Local89
meta import Local89
@[expose] public section
namespace Comparison.Box89
open Orthant Forms Data89 Local89

def A0 := rat 14554831 (10^12)
def B0 := rat 26244875 (10^12)
def D0 := rat 8280981029 250000000000000
def L0 := rat 9 4
def tilt := rat 273248658486 2231000000000
def cst (n : ℤ) := rat n 1
def z := plus square
def minus (f g : Form) := z f (neg g)

def line (i : ℕ) (X Y : Form) :=
  if i = 0 then prod A0 Y else if i = 1 then
    z (prod (minus (prod (cst 2) A0) B0) X) (prod (minus B0 A0) Y)
  else prod B0 X

def d0 := coord 0
def u0 := second 2
def v0 := second 3
def h0 := prod d0 v0
def a0 := prod d0 u0
def g0 := quart square weight d0 h0
def nullPart :=
  let s := minus d0 (rat 1 2)
  let f (i k : ℕ) := prod (coeff nulls i) (prod (minus (cst 1) d0) (pw s k))
  z (z (f 0 1) (f 1 3)) (z (f 2 5)
    (prod (coeff nulls 3) (z (minus h0 (rat 1 4)) (pw s 2))))

def V0 (i j : ℕ) :=
  z (prod (pw a0 6) (line i (cst 1) (prod L0 u0)))
    (prod (prod D0 (pw h0 6)) (if j = 0 then cst 1 else prod L0 v0))
def W0 (k : ℕ) :=
  let P := prod (rat 3984334688014 (10^12)) (pw (minus (z d0 h0) (rat 56 100)) 2)
  let β := z (rat 3013409216036 (10^12)) (prod (rat (-27762054705) (10^12)) a0)
  prod (pw a0 5) (line k P (prod (pw a0 2) β))

def continuousForm (i j k : ℕ) :=
  let M := z (quart square moment0 d0 h0) (quart square moment1 d0 h0)
  let main := z (z (prod tilt (V0 i j)) (prod (prod D0 (pw h0 6)) g0)) (W0 k)
  z budget (minus (minus (prod (cst (10^8)) main) M) nullPart)

def plan (n : ℕ) := boxPlans[n]?.getD ""
def check18 : Bool := (List.range 3).all fun i =>
  (List.range 2).all fun j => (List.range 3).all fun k =>
    verify (plan (1+6*i+3*j+k)) (continuousForm i j k)
-- Raise the weight alone from bidegree (4,4) to (10,10), as in
-- the tensor-product certificate. On the square both factors are 1.
def degreeUp := pw (prod (z (coord 0) (coord 1)) (z (second 2) (second 3))) 6
theorem weight_test : verify (plan 0) (prod g0 degreeUp) = true := by native_decide
theorem all_tests : check18 = true := by native_decide

noncomputable section

def A : ℝ := 14554831 / 10^12
def B : ℝ := 26244875 / 10^12
def D : ℝ := 8280981029 / 250000000000000
def L : ℝ := 9/4
def P (d h : ℝ) := 3984334688014/10^12 * (d+h-56/100)^2
def beta (a : ℝ) := 3013409216036/10^12 + (-27762054705/10^12)*a
def N (d h : ℝ) :=
  let s := d - 1/2
  let f (i k : ℕ) := co nulls i * ((1-d)*s^k)
  (f 0 1 + f 1 3) + (f 2 5 + co nulls 3 * (h-1/4+s^2))
def F (d u : ℝ) :=
  let a := d*u
  let h := d*(1-u)
  let v := a^6 * envelope A B 1 (L*u) + D*h^6 * min 1 (L*(1-u))
  let w := a^5 * envelope A B (P d h) (a^2*beta a)
  (10:ℝ)^8 * (κ/c*v + D*h^6*Q weight d h + w) -
    (Q moment0 d h + Q moment1 d h) - N d h
def branch (i : ℕ) (X Y : ℝ) :=
  if i = 0 then A*Y else if i = 1 then (2*A-B)*X+(B-A)*Y else B*X

variable {x : V → ℝ}
theorem eval_z (h : Valid square x) (f g : Form) :
    ev x (z f g) = ev x f + ev x g := ev_plus h _ _
theorem eval_minus (h : Valid square x) (f g : Form) :
    ev x (minus f g) = ev x f - ev x g := by rw [minus,eval_z h,ev_neg,sub_eq_add_neg]
theorem eval_cst (n : ℤ) : ev x (cst n) = n := by
  rw [cst,ev_rat _ _ (by decide)]; norm_num
theorem eval_A : ev x A0 = A := by rw [A0,ev_rat _ _ (by decide)]; norm_num [A]
theorem eval_B : ev x B0 = B := by rw [B0,ev_rat _ _ (by decide)]; norm_num [B]
theorem eval_D : ev x D0 = D := by rw [D0,ev_rat _ _ (by decide)]; norm_num [D]
theorem eval_L : ev x L0 = L := by rw [L0,ev_rat _ _ (by decide)]; norm_num [L]
theorem eval_tilt : ev x tilt = κ/c := by rw [tilt,ev_rat _ _ (by decide)]; norm_num [κ,c]
theorem eval_line (h : Valid square x) (i : ℕ) (X Y : Form) :
    ev x (line i X Y) = branch i (ev x X) (ev x Y) := by
  simp only [line,branch,apply_ite (ev x),eval_z h,eval_minus h,ev_prod,eval_A,eval_B,
    eval_cst,Int.cast_ofNat]
theorem eval_g (h : Valid square x) : ev x g0 = Q weight (x 0) (x 0 * x 3) := by
  simp only [g0,d0,h0,v0,coord,second,ev_quart h,ev_prod,ev_atom]
theorem eval_N (h : Valid square x) : ev x nullPart = N (x 0) (x 0*x 3) := by
  simp only [nullPart,eval_z h,eval_minus h,ev_coeff,ev_prod,ev_pw,eval_cst,
    d0,v0,h0,coord,second,ev_atom,ev_rat 1 2 (by decide),ev_rat 1 4 (by decide)]
  norm_num [N]
theorem eval_W (h : Valid square x) (k : ℕ) :
    ev x (W0 k) = (x 0*x 2)^5 * branch k (P (x 0) (x 0*x 3))
       ((x 0*x 2)^2*beta (x 0*x 2)) := by
  simp only [W0,ev_prod,eval_line h,ev_pw,eval_z h,eval_minus h,d0,h0,a0,u0,v0,
    coord,second,ev_atom,ev_rat 3984334688014 (10^12) (by decide),
    ev_rat 56 100 (by decide),ev_rat 3013409216036 (10^12) (by decide),
    ev_rat (-27762054705) (10^12) (by decide)]
  norm_num [P,beta]

theorem choose_line (X Y : ℝ) : ∃ i < 3, branch i X Y = envelope A B X Y := by
  unfold envelope
  rcases le_total (A*Y) (min ((2*A-B)*X+(B-A)*Y) (B*X)) with h|h
  · exact ⟨0,by decide,(min_eq_left h).symm⟩
  rw [min_eq_right h]
  rcases le_total ((2*A-B)*X+(B-A)*Y) (B*X) with h'|h'
  · exact ⟨1,by decide,(min_eq_left h').symm⟩
  · exact ⟨2,by decide,(min_eq_right h').symm⟩

theorem choose_min (y : ℝ) : ∃ j : ℕ, j < 2 ∧ (if j=0 then 1 else y) = min 1 y := by
  rcases le_total 1 y with h|h
  · exact ⟨0,by decide,(min_eq_left h).symm⟩
  · exact ⟨1,by decide,(min_eq_right h).symm⟩

theorem at_point (h : Valid square x) (hx : ∀ i, 0 ≤ x i) (hv : x 3 = 1-x 2) :
    -(49/100)*margin ≤ F (x 0) (x 2) := by
  obtain ⟨i,hi,ei⟩ := choose_line 1 (L*x 2)
  obtain ⟨j,hj,ej⟩ := choose_min (L*x 3)
  obtain ⟨k,hk,ek⟩ := choose_line (P (x 0) (x 0*x 3)) ((x 0*x 2)^2*beta (x 0*x 2))
  have ok := all_tests
  simp only [check18,List.all_eq_true,List.mem_range] at ok
  have ge := verified (ok i hi j hj k hk) hx
  simp only [continuousForm,eval_z h,eval_minus h,ev_prod,eval_tilt,eval_cst,
    ev_budget,eval_D,eval_g h,eval_N h,eval_W h,ev_quart h,V0,apply_ite (ev x),
    ev_pw,eval_line h,eval_L,d0,h0,u0,v0,a0,coord,second,ev_atom,Int.cast_pow,
    Int.cast_ofNat,Int.cast_one,ei,ej,ek] at ge
  rw [hv] at ge
  unfold F
  linarith only [ge]

theorem weight_at (h : Valid square x) (hx : ∀ i, 0 ≤ x i)
    (hd : x 0+x 1=1) (hu : x 2+x 3=1) :
    0 ≤ Q weight (x 0) (x 0*x 3) := by
  have a := verified (f := prod g0 degreeUp) (s := plan 0) weight_test hx
  simpa only [ev_prod,eval_g h,degreeUp,ev_pw,eval_z h,coord,second,ev_atom,hd,hu,
    one_mul,one_pow,mul_one] using a

set_option maxHeartbeats 600000 in
theorem continuous_bound {d u : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ Q weight d (d*(1-u)) ∧ -(49/100)*margin ≤ F d u := by
  let y : V → ℝ := fun i => if i=0 then d else if i=1 then 1-d else if i=2 then u else 1-u
  have hy : ∀ i, 0 ≤ y i := by
    intro i
    dsimp [y]
    split
    · exact hd
    split
    · exact sub_nonneg.mpr hd'
    split
    · exact hu
    · exact sub_nonneg.mpr hu'
  have h : Valid square y := square_valid (x := y) (show d+(1-d)=1 by ring) (show u+(1-u)=1 by ring)
  have a := weight_at h hy (show d+(1-d)=1 by ring) (show u+(1-u)=1 by ring)
  have b := at_point h hy (show 1-u=1-u by rfl)
  have yd : y 0 = d := rfl
  have yu : y 2 = u := rfl
  have yv : y 3 = 1-u := rfl
  rw [yd,yv] at a
  rw [yd,yu] at b
  exact ⟨a,b⟩

#print axioms continuous_bound
end
end Comparison.Box89
