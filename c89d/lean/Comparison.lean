module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/- Algebraic part of the K7 comparison. The counting identities and
   externally checked inequalities are hypotheses, see PROOF.md. -/
@[expose] public noncomputable section
namespace Comparison

variable {ι : Type} [Fintype ι]

def avg (p f : ι → ℝ) : ℝ := ∑ i, p i * f i

theorem average_lower {p f : ι → ℝ} {b : ℝ} (hp : ∀ i, 0 ≤ p i)
    (one : ∑ i, p i = 1) (point : ∀ i, b ≤ f i) : b ≤ avg p f := by
  calc
    b = ∑ i, p i * b := by rw [← Finset.sum_mul, one, one_mul]
    _ ≤ avg p f := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (hp i)

-- Apply separately at each exposed prefix and common labelling.
theorem iid_square (p f : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, p i * p j * (f i * f j) := by
  have h : (avg p f)^2 = ∑ i, ∑ j, p i * p j * (f i * f j) := by
    unfold avg
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← h]
  exact sq_nonneg _

-- First variation toward a label gives cost i ≥ C. Equality of
-- the weighted average then identifies the conditional marginal.
theorem rooted_mass {p cost : ι → ℝ} {C : ℝ} (hp : ∀ i, 0 ≤ p i)
    (one : ∑ i, p i = 1) (mean : avg p cost = C)
    (variation : ∀ i, 0 ≤ 7 * (cost i - C)) (i : ι) :
    p i * cost i = p i * C := by
  have nonneg (j : ι) : 0 ≤ p j * (cost j - C) :=
    mul_nonneg (hp j) (by linarith [variation j])
  have h : ∑ j, p j * (cost j - C) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, one]
    unfold avg at mean
    linarith
  have t := Finset.single_le_sum (f := fun j => p j * (cost j - C))
    (fun j _ => nonneg j) (Finset.mem_univ i)
  rw [h] at t
  linarith [nonneg i]

def envelope (A B X Y : ℝ) : ℝ :=
  min (A * Y) (min ((2*A-B)*X + (B-A)*Y) (B*X))

theorem weighted57 {A B X Y r b : ℝ} (r0 : 0 ≤ r) (b0 : 0 ≤ b)
    (h₁ : A ≤ r+b) (h₂ : B ≤ r+2*b) (x : 0 ≤ X) (y : 0 ≤ Y) :
    envelope A B X Y ≤ X*r + Y*b := by
  unfold envelope
  rcases le_total Y X with h | h
  · apply le_trans (min_le_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left h₁ y, mul_le_mul_of_nonneg_right h r0]
  apply le_trans (min_le_right _ _)
  rcases le_total Y (2*X) with k | k
  · apply le_trans (min_le_left _ _)
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr k),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h)]
  apply le_trans (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left h₂ x, mul_le_mul_of_nonneg_right k b0]

theorem weighted66 {r b D t : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : D ≤ r+b) (ht : 0 ≤ t) : D * min 1 t ≤ r + t*b := by
  rcases le_total 1 t with u | u
  · rw [min_eq_left u]
    nlinarith [mul_le_mul_of_nonneg_right u hb]
  rw [min_eq_right u]
  nlinarith [mul_le_mul_of_nonneg_left h ht, mul_le_mul_of_nonneg_right u hr]

theorem reciprocal {q : ℝ} (hq : 0 < q) : (30-25*q)/9 ≤ 1/q := by
  rw [le_div_iff₀ hq]
  nlinarith [sq_nonneg (5*q-3)]

theorem odd_null (p : ℝ) (n : ℕ) :
    p*(1-p)*(p-1/2)^(2*n+1) + (1-p)*p*(1-p-1/2)^(2*n+1) = 0 := by
  rw [show 1-p-1/2 = -(p-1/2) by ring, pow_add, pow_add, pow_mul, pow_mul, neg_sq]
  ring

def c : ℝ := 2231/1000
def κ : ℝ := 273248658486/10^12
def margin : ℝ := 424661131694219687992019/420000000000000000000000000

-- All quantities below are means. C, V, mixed and W include 10^8.
theorem comparison {C V mixed W R Bg H mom U corr : ℝ}
    (r0 : 0 ≤ R) (g0 : 0 ≤ Bg) (h0 : 0 ≤ H) (corr0 : 0 ≤ corr)
    (inner : V ≤ C*R) (ordered : mixed ≤ C*Bg) (common : W ≤ C*H)
    (square : -(49/100)*margin ≤ (κ/c)*V + mixed + W - mom)
    (simplex : -(49/100)*margin ≤ mom - c*Bg - U)
    (graph : margin ≤ U - κ*R - c*H - corr) :
    2231/100000000000 < C/10^8 := by
  by_contra! low
  have hc : C ≤ c := by unfold c; linarith only [low]
  have tv := mul_le_mul_of_nonneg_left
    (inner.trans (mul_le_mul_of_nonneg_right hc r0))
    (show 0 ≤ κ/c by unfold κ c; norm_num)
  rw [← mul_assoc, div_mul_cancel₀ κ (show c ≠ 0 by unfold c; norm_num)] at tv
  have tm := ordered.trans (mul_le_mul_of_nonneg_right hc g0)
  have tw := common.trans (mul_le_mul_of_nonneg_right hc h0)
  have pos : 0 < margin := by unfold margin; norm_num
  linarith only [pos, tv, tm, tw, corr0, square, simplex, graph]

-- The same envelope is used in two different neighbourhoods.
theorem common_cost {a P β A B r b : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ P)
    (hw : 0 ≤ β) (r0 : 0 ≤ r) (b0 : 0 ≤ b)
    (h₁ : A ≤ r+b) (h₂ : B ≤ r+2*b) :
    a^5 * envelope A B P (a^2*β) ≤ a^5*P*r + a^7*β*b := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (weighted57 r0 b0 h₁ h₂ hp (show 0 ≤ a^2 * β by positivity)) (pow_nonneg ha 5))
  exact le_of_eq (by ring)

theorem inner_cost {u L A B D r b s t : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (hl : 0 ≤ L)
    (r0 : 0 ≤ r) (b0 : 0 ≤ b) (s0 : 0 ≤ s) (t0 : 0 ≤ t)
    (h₁ : A ≤ r+b) (h₂ : B ≤ r+2*b) (h₃ : D ≤ s+t) :
    u^6 * envelope A B 1 (L*u) + (1-u)^6 * (D * min 1 (L*(1-u))) ≤
    u^6*r + L*u^7*b + (1-u)^6*s + L*(1-u)^7*t := by
  have h := sub_nonneg.mpr hv
  have i := weighted57 r0 b0 h₁ h₂ zero_le_one (mul_nonneg hl hu)
  have j := weighted66 s0 t0 h₃ (mul_nonneg hl h)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left i (pow_nonneg hu 6))
    (mul_le_mul_of_nonneg_left j (pow_nonneg h 6)))
  exact le_of_eq (by ring)

-- The finite inputs may be checked on three different spaces.
-- The bridge equalities express the sampler identities of the proof.
theorem from_pointwise {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {p F : α → ℝ} {q G : β → ℝ} {s S : γ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (pn : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (qn : ∑ i, q i = 1)
    (hs : ∀ i, 0 ≤ s i) (sn : ∑ i, s i = 1)
    (square : ∀ i, -(49/100)*margin ≤ F i)
    (simplex : ∀ i, -(49/100)*margin ≤ G i)
    (graph : ∀ i, margin ≤ S i)
    {C V mixed W R Bg H mom U corr : ℝ}
    (r0 : 0 ≤ R) (g0 : 0 ≤ Bg) (h0 : 0 ≤ H) (corr0 : 0 ≤ corr)
    (inner : V ≤ C*R) (ordered : mixed ≤ C*Bg) (common : W ≤ C*H)
    (ef : avg p F = (κ/c)*V + mixed + W - mom)
    (eg : avg q G = mom - c*Bg - U)
    (es : avg s S = U - κ*R - c*H - corr) :
    2231/100000000000 < C/10^8 := by
  apply comparison r0 g0 h0 corr0 inner ordered common
  · rw [← ef]
    exact average_lower hp pn square
  · rw [← eg]
    exact average_lower hq qn simplex
  · rw [← es]
    exact average_lower hs sn graph

-- Uniform strict bounds at the finite stage give a weak bound at the infimum.
theorem infimum_bound {s : Set ℝ} (ne : s.Nonempty)
    (h : ∀ x ∈ s, (2231:ℝ)/100000000000 < x) :
    (2231:ℝ)/100000000000 ≤ sInf s :=
  le_csInf ne fun x hx => (h x hx).le

#print axioms rooted_mass
#print axioms iid_square
#print axioms inner_cost
#print axioms common_cost
#print axioms reciprocal
#print axioms odd_null
#print axioms from_pointwise
#print axioms infimum_bound
end Comparison
