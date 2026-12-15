module

public import Discard.Barrier

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Five
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

open Law
variable {q B t e b L : ℝ} {p : Law s} {F : Finset (Finset V)} {r : ℕ}

lemma controlledT {R : Finset V → ℝ} (hb : 0 < B)
    (pos : ∀ u ⊆ s, 0 ≤ R u) (good : ∀ u ⊆ s, R u < 1 → Cap G u B) :
    p.E (T G) ≤ B*p.E (M G) + (N s)^3*p.E (R) := by
  have h : p.E (T G) ≤ p.E (B • M G + (N s)^3 • R) := by
    apply p.mono
    intro u hu
    change T G u ≤ B*M G u + (N s)^3*R u
    have hn : 0 ≤ N s := by unfold N; positivity
    by_cases he : R u < 1
    · exact le_add_of_le_of_nonneg (initT _ _ (good u hu he))
        (mul_nonneg (by positivity) (pos u hu))
    apply le_add_of_nonneg_of_le (mul_nonneg hb.le mp)
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_of_not_gt he))
    calc
      _ ≤ ∑ _ ∈ u, N u ^ 2 := sum_le_sum fun i _ => r_le i
      _ = N u ^ 3 := by simp [N];ring
      _ ≤ N s ^ 3 := by unfold N; gcongr
  simpa using h

lemma tangent {n m z Q a : ℝ} (hp : 0 < n) (hm : 0 ≤ m) (hz : 0 < z)
    (hq : 0 < q) (hQ : 0 < Q) (h : n/(m/n+z)*Q ≤ a) :
    Q*((2*q-z)*n-m) ≤ q^2*a := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg q))
  field_simp
  linarith only [sq_nonneg (m+n*z-n*q)]

/-- Apply independence at the padded degree d + e q. The tangent bound
is affine in the order and edge count, so it can be averaged over the law.
The capped moment pays for outcomes above the codegree threshold. -/
lemma controlledRestart {R : Finset V → ℝ} (hb : 0 < B)
    (pos : ∀ u ⊆ s, 0 ≤ R u) (good : ∀ u ⊆ s, R u < 1 → Cap G u B) (hq : 0 < q)
    (hm : p.E (M G) = q*p.E N)
    (S : Scale L e b (e*q)) (hc : B ≤ exp (L/2))
    (hr : 2*N s*p.E (R) ≤ e*p.E N) :
    (1-2*e)*p.E N/q*(gain e*L) ≤ p.E (α G) := by
  let Q := gain e*L
  have ep := S.he
  have qp : 0 < Q := mul_pos (gain_pos S.small) (by linarith [S.lp])
  have a := p.mono (F:=Q • (((2*q-e*q) • N - M G) - (2*q*N s) • R))
    (H:=q^2 • α G) (by
      intro u hu
      change Q*((2*q-e*q)*N u-M G u-2*q*N s*R u) ≤ q^2*α G u
      have hn : 0 ≤ N u := by unfold N; positivity
      have hs : N u ≤ N s := Nat.cast_le.mpr (card_le_card hu)
      have ha := mul_nonneg (sq_nonneg q) (apos G u)
      have hm' : 0 ≤ M G u := mp
      have hr' : 0 ≤ 2*q*N s*R u :=
        mul_nonneg (mul_nonneg (by positivity) (hn.trans hs)) (pos u hu)
      by_cases h : R u < 1
      · apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hr') qp.le)
        rcases hn.eq_or_lt with hz|hp
        · rw [← hz]; exact le_trans (mul_nonpos_of_nonneg_of_nonpos qp.le (by linarith)) ha
        let D := M G u/N u + e*q
        have hD : Scale L e b D := { S with ub := S.ub.trans (le_add_of_nonneg_left (by positivity)) }
        have hd : M G u ≤ N u * D := by
          unfold D; rw [mul_add,mul_div_cancel₀ _ hp.ne']; exact le_add_of_nonneg_right (by positivity)
        have hcap : Cap G u (exp (L/2)) := fun i hi j hj a =>
          (good u hu h i hi j hj a).trans hc
        apply tangent hp hm' (by positivity) hq qp
        simpa only [Q,gain,goal,mul_assoc] using independence hD hd hcap
      · apply le_trans _ ha
        apply mul_nonpos_of_nonneg_of_nonpos qp.le
        have hu' := le_mul_of_one_le_right
          (show 0 ≤ 2*q*N s from mul_nonneg (by positivity) (hn.trans hs)) (le_of_not_gt h)
        linarith only [hu',mul_le_mul_of_nonneg_left hs hq.le,hm',show 0 ≤ e*q*N u by positivity])
  simp only [map_smul,map_sub,smul_eq_mul,hm] at a
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
  apply le_trans _ a
  rw [show q^2*((1-2*e)*p.E N/q*(gain e*L)) = Q*(q*((1-2*e)*p.E N)) by unfold Q; field_simp]
  apply mul_le_mul_of_nonneg_left _ qp.le
  linarith only [mul_le_mul_of_nonneg_left hr hq.le]

lemma expectedT (P : Family G s F t) (hb : 0 < B) :
    p.E (T G) ≤ B*p.E (M G) + (N s)^3*p.E (risk F r B) := by
  exact controlledT hb (fun _ _ => risk_pos _ _ hb _)
    (fun u hu h => P.cap u hu B (fun _ hw => risk_cap hb h hw))

lemma restart (P : Family G s F t) (hb : 0 < B) (hq : 0 < q)
    (hm : p.E (M G) = q*p.E N)
    (S : Scale L e b (e*q)) (hc : B ≤ exp (L/2))
    (hr : 2*N s*p.E (risk F r B) ≤ e*p.E N) :
    (1-2*e)*p.E N/q*(gain e*L) ≤ p.E (α G) := by
  exact controlledRestart hb (fun _ _ => risk_pos _ _ hb _)
    (fun u hu h => P.cap u hu B (fun _ hw => risk_cap hb h hw)) hq hm S hc hr

end Discard.Five
