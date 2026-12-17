module

public import Discard.LocalRoots
public import Discard.HitStep

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 1600000

variable {V : Type} {G : SimpleGraph V} {s u w : Finset V}

namespace Local
variable {P : Plan} {x d q K B t : ℝ} {j r : ℕ} {p : Law s}

/-- Room for the exceptional intersections left by the root test. -/
def Margin (P : Plan) : Prop :=
  (P.hits:ℝ) ≤ P.H ∧ (2*P.h+15)*P.hits + 5*P.h ≤ P.D ∧
    P.A+20 ≤ P.hits*(P.D-5*P.h-P.g/2-140)

lemma allowance (m : Margin P) (h0 : 0 ≤ x) (hx : x < threshold P)
    (hl : exp (P.H-x-W P.g) ≤ q) :
    (P.hits:ℝ)*(P.hits+2)*(1+barrier P x)/q ≤ (exp (ell P x))^P.hits/2 := by
  have qp := (exp_pos _).trans_le hl
  have big := P.big
  have top : line P x ≤ P.H+P.h-P.D+102-x := by
    have xh : x ≤ P.H := by unfold threshold at hx; linarith [P.lo,P.ds,P.small,P.gp]
    apply (P.top xh).trans; apply max_le le_rfl
    unfold threshold at hx; linarith
  have nn : 1 ≤ barrier P x := by
    unfold barrier line; dsimp only
    rw [min_eq_left hx.le,one_le_exp_iff]
    have h := mul_nonneg h0 (exp_pos (-P.h)).le
    have v := exp_pos ((x-threshold P)/P.hits)
    unfold threshold at hx
    linarith [P.small,P.lo,P.gp]
  have hh := P.hp
  have hj := m.1
  have k : (P.hits:ℝ)+2 ≤ 3*P.H := by linarith [P.span]
  rw [div_le_div_iff₀ qp (by norm_num)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  apply le_trans (show (P.hits:ℝ)*(P.hits+2)*(1+barrier P x)*2 ≤
      P.H*(3*P.H)*(2*barrier P x)*2 by gcongr; linarith)
  rw [show P.H*(3*P.H)*(2*barrier P x)*2 = 12*(exp P.h*exp P.h*exp (line P x)) by
    rw [P.scale]; unfold barrier; ring]
  rw [← exp_add,← exp_add,← exp_nat_mul,← exp_add]
  apply mulExp; apply numExp
  have el : -2*P.h-15 ≤ ell P x := le_max_left _ _
  unfold W
  linarith only [top,big,m.2.1,P.gh,mul_le_mul_of_nonneg_left el
    (Nat.cast_nonneg (α:=ℝ) P.hits)]

/-- For a particular live edge the ordinary power drift survives local exceptions. -/
lemma live_book (m : Margin P) (roots : LocalCap G s P.hits (exp P.A))
    (hu : u ⊆ s) (cap : Cap G u (barrier P x)) {a b : V}
    (ha : a ∈ u) (hb : b ∈ u) (e : G.Adj a b)
    (pages : ∀ z ∈ w, G.Adj a z ∧ G.Adj b z)
    (h0 : 0 ≤ x) (hx : x < threshold P) (hd : 0 < d)
    (hdr : d*P.power ≤ 1/2) (hl : exp (P.H-x-W P.g) ≤ q)
    (hk : 0 ≤ K) (hq : 1 ≤ q)
    (l : Law u) (hp : ∀ f, l.E f = f u - d/q * loss G K q f u) :
    (barrier P (x+d)^P.power)⁻¹*l.E (book w P.power) ≤
    (barrier P x^P.power)⁻¹*book w P.power u + 2*d*P.power*exp (-1)^P.power := by
  have W' := P.room h0 hx hd hdr hl
  refine hit_book_of W' ?_ hk hq l hp
  intro high
  have qp : 0 < q := by linarith
  have bp := W'.bp
  have zp := W'.zp
  have z : 0 < N (w ∩ u) := lt_of_le_of_lt (by positivity) high
  refine hit_drift_of qp hk W'.he W'.eu zp z ?_ W'.pay (W'.del.trans (by gcongr))
  intro D hD hs
  refine second_moment_cost P.jp (exp_pos _) bp.le cap inter_subset_right qp zp
    hD hs ?_ (W'.one.trans (by gcongr)) (P.classic_edge m.2.2 hx hl)
  have dp' := lt_of_lt_of_le (mul_pos z qp) hD
  let f := fun i => deg G (w ∩ u) i / D
  have fp : ∀ i ∈ u, 0 ≤ f i := fun i _ => div_nonneg (dp _) dp'.le
  have ph : ∀ i ∈ u, f i ≤ 1/q := by
    intro i _
    unfold f
    rw [div_le_div_iff₀ dp' qp,one_mul]
    exact (mul_le_mul_of_nonneg_right (d_le i) qp.le).trans hD
  have mass : ∑ i ∈ u, f i ≤ 1 := by
    simp only [f,div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ dp',one_mul]; exact hs
  have sub : ({a,b} : Finset V) ⊆ u := insert_subset ha (singleton_subset_iff.mpr hb)
  have cnt : ({a,b} : Finset V).card + P.hits = P.hits+2 := by
    rw [card_pair e.ne]; omega
  have adj : ∀ z ∈ w ∩ u, ∀ v ∈ ({a,b} : Finset V), G.Adj v z := by
    intro z hz
    simpa using pages z (mem_inter.mp hz).1
  apply (root_cost roots hu cap bp.le qp fp ph mass P.hits sub inter_subset_right
    (edge_pair e) cnt adj).trans
  linarith only [mul_le_mul_of_nonneg_left (allowance m h0 hx hl) z.le]

end Local
end Discard.Hit
