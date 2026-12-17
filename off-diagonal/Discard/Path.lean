module

public import Discard.Scale

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

variable {V : Type} (G : SimpleGraph V) (s : Finset V)

open Law
/-- Upper envelopes for the four expected counts at clock x. -/
structure Path (L e b U x u : ℝ) (p : Law s) : Prop where
  n : p.E N = N s * exp (-u)
  a : p.E (α G) + (N s/U)*(1-e)*x ≤ α G s
  m : ∀ θ : ℝ, 0 ≤ θ → θ ≤ e →
    p.E (M G) ≤ N s * U * exp (edgeExp b θ x u)
  t : p.E (T G) ≤ N s * U * exp (L/2) * exp (-slope e x L)
  time : u ≤ x + 3*e*L

variable {G s} {L e b U x u d : ℝ} {p : Law s}

lemma beginPath (S : Scale L e b U) (hd : M G s ≤ N s * U) (hc : Cap G s (exp (L/2))) :
    Path G s L e b U 0 0 (start s) := by
  constructor
  · change N s = _; simp
  · change α G s + _ ≤ _; simp
  · intro θ _ _
    change M G s ≤ _
    simpa [edgeExp] using hd
  · change T G s ≤ _
    have h := (initT G s hc).trans (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
    simpa [slope,min_eq_left S.ce.le,mul_comm] using h
  · linarith [S.large]

lemma floorM (S : Scale L e b U) (ns : 0 < N s)
    (hyp : α G s < (N s/U)*(1-e)*goal L e)
    (hn : p.E N = N s * exp (-u))
    (ha : p.E (α G) ≤ α G s)
    (hx : x ≤ goal L e) (hu : u ≤ x+5*e*L) :
    b * (U * exp (-u)) * p.E N ≤ p.E (M G) := by
  have up := S.up
  have bp := S.bp
  let Q := b * (U * exp (-u))
  have qp : 0 < Q := by unfold Q; positivity
  have ql : 1 ≤ Q := by
    have r : 1 ≤ b*Q := S.qlarge hx hu
    nlinarith [S.bu]
  have he : (1-e)*goal L e ≤ L := by
    apply le_trans (mul_le_of_le_one_left S.ge.le (show 1-e ≤ 1 by linarith [S.he]))
    unfold goal; linarith [S.large]
  have ha' : p.E (α G) ≤ N s/U * L := by
    apply ha.trans (hyp.le.trans _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hb : 6*b*L ≤ 1 := by linarith [S.tiny,S.small]
  have hp : (1+2*Q)*p.E (α G) ≤ p.E N / 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left ha' (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_right (show 1+2*Q ≤ 3*Q by linarith)
      (show 0 ≤ N s/U*L from mul_nonneg (by positivity) (by linarith [S.lp])))
    rw [hn]
    unfold Q
    field_simp
    nlinarith
  have ht := p.turan G (show 0 < 2*Q by positivity)
  have hm : p.E N / 2 ≤ (1/(2*Q))*p.E (M G) := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2*Q)] at hm
  change Q * _ ≤ _
  linarith only [hm]

lemma tighten (S : Scale L e b U) (ns : 0 < N s) (hx : x ≤ L)
    (hn : p.E N = N s * exp (-u))
    (h1 : b * (U * exp (-u)) * p.E N ≤ p.E (M G))
    (h2 : p.E (M G) ≤ N s * U * exp (edgeExp b e x u)) : u ≤ x + 3*e*L := by
  apply S.clock hx
  rw [← exp_le_exp]
  apply le_of_mul_le_mul_left _ (show 0 < N s * U by exact mul_pos ns S.up)
  apply le_trans _ (h1.trans h2)
  rw [hn,S.bdef,show -2*u-e^2*L = -(e^2*L) + -u + -u by ring,exp_add,exp_add]
  exact le_of_eq (by ring)

lemma path_bounds (S : Scale L e b U) (ns : 0 < N s)
    (hyp : α G s < (N s/U)*(1-e)*goal L e)
    (P : Path G s L e b U x u p) (hx : x ≤ goal L e) (h0 : 0 ≤ x)
    {q : ℝ} (hm : p.E (M G) = q*p.E N) :
    1 ≤ q ∧ 1 ≤ b*q ∧ (1-e)*q ≤ U * exp (-u) ∧
    p.E (T G) ≤ b^2*(q*p.E (M G)) ∧
    (x ≤ cut L e → 3 * exp (L/2) ≤ 2*e*q) := by
  have up := S.up
  have bp := S.bp
  have hn : 0 < p.E N := P.n.symm ▸ mul_pos ns (exp_pos _)
  have hu : u ≤ x+5*e*L := by linarith [P.time,S.large]
  have heu : 0 ≤ 1-e := by linarith [S.small]
  have ha : p.E (α G) ≤ α G s :=
    le_trans (le_add_of_nonneg_right (show 0 ≤ N s / U * (1-e)*x by positivity)) P.a
  have h := floorM S ns hyp P.n ha hx hu
  rw [hm] at h
  have hq := le_of_mul_le_mul_right h hn
  have hb := (S.qlarge hx hu).trans (mul_le_mul_of_nonneg_left hq bp.le)
  have hqp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hl : x ≤ L := by unfold goal at hx; linarith [S.large]
  refine ⟨by nlinarith [S.bu],hb, S.reward hl ?_, P.t.trans ?_,fun h => S.early h hu hq⟩
  · have a := P.m 0 le_rfl S.he.le
    rw [hm,P.n] at a
    apply le_of_mul_le_mul_left _ ns
    linarith only [a]
  · have ht := S.triangle hx hu
    rw [hm,P.n]
    calc
      _ ≤ N s * U * (b^4 * U * (exp (-u))^3) := by
        rw [mul_assoc (N s * U)]
        exact mul_le_mul_of_nonneg_left ht (by positivity)
      _ = b^2 * ((b * (U * exp (-u))) * (b * (U * exp (-u)) * (N s * exp (-u)))) := by ring
      _ ≤ _ := by gcongr

end Discard
