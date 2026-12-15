module

public import Discard.Path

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
variable {G s} {L e b U x u d : ℝ} {p : Law s}

lemma slopeStep {q : ℝ} (_S : Scale L e b U) (_hd : 0 < d) (_hq : 1 ≤ q)
    (he : x ≤ cut L e → 3 * exp (L/2) ≤ 2*e*q) :
    ∃ g : ℝ, g*q ≤ max (3*q-3*exp (L/2)) ((2-2*e)*q) ∧
      slope e (x+d) L ≤ slope e x L + g*d := by
  unfold slope
  by_cases h : x ≤ cut L e
  · refine ⟨3-2*e, le_trans ?_ (le_max_left _ _),?_⟩
    · linarith [he h]
    · rw [min_eq_left h]; linarith [min_le_left (x+d) (cut L e)]
  · refine ⟨2-2*e, le_max_right _ _,?_⟩
    rw [min_eq_right (by linarith : cut L e ≤ x)]
    linarith [min_le_right (x+d) (cut L e)]

lemma extendPath (S : Scale L e b U) (ns : 0 < N s)
    (hc : Cap G s (exp (L/2)))
    (hyp : α G s < (N s/U)*(1-e)*goal L e)
    (P : Path G s L e b U x u p) (hx : x+d ≤ goal L e) (h0 : 0 ≤ x)
    (hd : 0 < d) (hd' : 100*d ≤ b) (hdn : d*(N s*(2+1/e*N s^2)) ≤ 1) :
    ∃ u' p', Path G s L e b U (x+d) u' p' := by
  have up := S.up
  have ep := S.he
  have hn : 0 < p.E N := P.n.symm ▸ mul_pos ns (exp_pos _)
  let q := p.E (M G)/p.E N
  have hm : p.E (M G) = q*p.E N := (div_mul_cancel₀ _ hn.ne').symm
  obtain ⟨hq,hqb,hrew,ht,he⟩ := path_bounds S ns hyp P (by linarith) h0 hm
  obtain ⟨g,hg,hs⟩ := slopeStep S hd hq he
  obtain ⟨p',r,hr,hr1,hn',ha',ht',hm'⟩ :=
    evolve G p hq (show 0 ≤ 1/e by positivity) S.bp S.bu hqb
      (by rw [one_div,inv_mul_le_iff₀ ep]; linarith [S.be,S.bp])
      hm hn ht hd hd' hdn S.he.le (by rw [one_div,inv_mul_cancel₀ ep.ne'])
      hc hg
  have hn2 : p'.E N = N s * exp (-(u+r)) := by
    rw [hn',P.n,neg_add,exp_add,mul_assoc]
  have ha : p'.E (α G) + N s / U * (1-e) * (x+d) ≤ α G s := by
    have qp : 0 < q := by linarith
    have h : N s/U*(1-e)*d ≤ d/q * p.E N := by
      rw [P.n]
      field_simp
      nlinarith only [hrew]
    linarith only [P.a,ha',h]
  have hM : ∀ θ : ℝ, 0 ≤ θ → θ ≤ e →
      p'.E (M G) ≤ N s * U * exp (edgeExp b θ (x+d) (u+r)) := by
    intro θ ht0 hte
    apply (hm' θ ht0 (by linarith [S.small])).trans
    apply (mul_le_mul_of_nonneg_right (P.m θ ht0 hte) (exp_pos _).le).trans
    rw [mul_assoc (N s*U), ← exp_add]
    exact le_of_eq (by congr 2; unfold edgeExp; ring)
  refine ⟨u+r,p',hn2,ha,hM,?_,?_⟩
  · apply ht'.trans
    apply (mul_le_mul_of_nonneg_right P.t (exp_pos _).le).trans
    rw [mul_assoc (N s*U*exp (L/2)), ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  · have hu : u+r ≤ x+d+5*e*L := by linarith [P.time,S.large]
    have hm1 := floorM S ns hyp hn2 (show p'.E (α G) ≤ α G s from
      ha'.trans (le_trans (sub_le_self _ (mul_nonneg (div_nonneg hd.le (by linarith)) hn.le))
        (le_trans (le_add_of_nonneg_right
           (show 0 ≤ N s/U*(1-e)*x from mul_nonneg (mul_nonneg
             (by positivity) (by linarith [S.small])) h0)) P.a))) hx hu
    exact tighten S ns (by unfold goal at hx; linarith [S.large]) hn2 hm1 (hM e ep.le le_rfl)

/-- A uniform finite statement with a freely chosen fractional error. -/
theorem independence (S : Scale L e b U) (hd : M G s ≤ N s * U)
    (hc : Cap G s (exp (L/2))) :
    N s / U * (1-e) * goal L e ≤ α G s := by
  by_contra! hyp
  have ns : 0 < N s := by
    have hz : 0 ≤ N s := by unfold N; positivity
    by_contra! he
    rw [le_antisymm he hz] at hyp
    simp at hyp
    exact (apos G s).not_gt hyp
  have ep := S.he
  have bp := S.bp
  have gp := S.ge
  let C := N s*(2+1/e*N s^2)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (100*goal L e/b) (goal L e*C))
  have h1 := (le_max_left _ _).trans hm.le
  have h2 := (le_max_right _ _).trans hm.le
  have hm0 : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity : 0 < 100*goal L e/b) h1
  let d := goal L e / m
  have heq : m*d = goal L e := mul_div_cancel₀ _ hm0.ne'
  have hd0 : 0 < d := by unfold d; positivity
  have hsmall : 100*d ≤ b := by
    unfold d; rw [← mul_div_assoc,div_le_iff₀ hm0,mul_comm b]
    exact (div_le_iff₀ bp).mp h1
  have hcap : d*C ≤ 1 := by
    unfold d; rw [div_mul_eq_mul_div, div_le_iff₀ hm0,one_mul]; exact h2
  have all : ∀ j : ℕ, j ≤ m → ∃ u p, Path G s L e b U (j*d) u p := by
    intro j
    induction j with
    | zero =>
      intro; rw [Nat.cast_zero,zero_mul]; exact ⟨_,_,beginPath S hd hc⟩
    | succ j ih =>
      intro hj
      obtain ⟨u,p,hp⟩ := ih (by omega)
      rw [Nat.cast_succ,add_mul,one_mul]
      apply extendPath S ns hc hyp hp _ (by positivity) hd0 hsmall hcap
      rw [← heq]
      have hl : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
      nlinarith
  obtain ⟨u,p,hp⟩ := all m le_rfl
  have h := hp.a
  rw [heq] at h
  linarith only [hyp,h,p.pos (α G) (fun t _ => apos G t)]

end Discard
