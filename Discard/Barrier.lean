module

public import Discard.Drift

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
variable {F : Finset (Finset V)} {x d q t B B' C e : ℝ} {r : ℕ}

def mass (F : Finset (Finset V)) (r : ℕ) (B : ℝ) (s : Finset V) :=
  ∑ w ∈ F, (B^r)⁻¹ * book w r s
/-- Capping the sum at one handles exceptional outcomes without stopping
the underlying law. Below the cap every monitored set has at most B pages. -/
def risk (F : Finset (Finset V)) (r : ℕ) (B : ℝ) (s : Finset V) :=
  min 1 (mass F r B s)

lemma risk_pos (F : Finset (Finset V)) (r : ℕ) (hb : 0 < B) (s : Finset V) :
    0 ≤ risk F r B s := by
  unfold risk mass
  exact le_min zero_le_one (sum_nonneg fun w _ => by unfold book N; positivity)

lemma risk_cap (hb : 0 < B) (h : risk F r B s < 1) (hw : w ∈ F) : N (w ∩ s) ≤ B := by
  have hh : mass F r B s < 1 := (min_lt_iff.mp h).resolve_left (lt_irrefl _)
  have hh' : (B^r)⁻¹ * book w r s < 1 :=
    lt_of_le_of_lt (single_le_sum (f:=fun u => (B^r)⁻¹ * book u r s)
       (fun u _ => by unfold book N; positivity) hw) hh
  rw [inv_mul_lt_iff₀ (by positivity),mul_one] at hh'
  exact le_of_not_gt fun hn => hh'.not_ge (pow_le_pow_left₀ hb.le hn.le _)

lemma risk_init (hb : 0 < B) (hc : 0 ≤ C)
    (h : ∀ w ∈ F, N (w ∩ s) ≤ C*B) :
    risk F r B s ≤ F.card * C^r := by
  apply (min_le_right _ _).trans
  have hh (w) (hw : w ∈ F) : (B^r)⁻¹ * book w r s ≤ C^r := by
    rw [inv_mul_le_iff₀ (by positivity),mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (by unfold N; positivity) (h w hw) _
  simpa [mass] using sum_le_sum hh

structure Family (G : SimpleGraph V) (s : Finset V) (F : Finset (Finset V)) (t : ℝ) : Prop where
  ha : α G s ≤ t
  ht : 1 ≤ t
  hd : ∀ u ⊆ s, ∀ w ∈ F, M G (w ∩ u) ≤ N (w ∩ u)*t
  cap : ∀ u ⊆ s, ∀ B : ℝ, (∀ w ∈ F, N (w ∩ u) ≤ B) → Cap G u B

structure Window (t q e B B' C d : ℝ) (r : ℕ) (A Z : ℝ) : Prop where
  bp : 0 < B
  bn : 0 < B'
  cp : 0 ≤ C
  he : 0 < e
  eu : e ≤ 1
  hd : 0 < d
  small : d*r ≤ 1/2
  ratio : exp (-((1-e)*r*d))*B^r ≤ B'^r
  one : 8*r*t ≤ e*(C*B)
  two : 8*r*t*Z*A ≤ e*(C*B)*q

lemma one_book {A Z : ℝ} (W : Window t q e B B' C d r A Z) (hA : 0 ≤ A) (ht : 1 ≤ t) (ha : α G s ≤ t)
    (hc : Cap G s A) (hm : M G (w ∩ s) ≤ N (w ∩ s)*Z) (hq : 1 ≤ q)
    (p : Law s) (hp : ∀ f, p.E f = f s - d/q * loss G 0 q f s) :
    (B'^r)⁻¹*p.E (book w r) ≤ (B^r)⁻¹*book w r s + 2*d*r*C^r := by
  have bp := W.bp
  have bn := W.bn
  have cp := W.cp
  have dp' := W.hd
  have qp : 0 < q := by linarith
  have rr : (1-(1-e)*r*d)*B^r ≤ B'^r := by
    apply le_trans _ W.ratio
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [add_one_le_exp (-((1-e)*r*d))]
  have rr' : (1-d*r)*B^r ≤ B'^r := by
    apply le_trans _ rr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [show 0 ≤ e*r*d from mul_nonneg (mul_nonneg W.he.le (by positivity)) dp'.le]
  rw [hp,inv_mul_eq_div,inv_mul_eq_div]
  by_cases hl : N (w ∩ s) ≤ C*B
  · have hl' : book w r s ≤ C^r*B^r := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by unfold N; positivity) hl _
    have hz : 0 ≤ loss G 0 q (book w r) s := by
      apply sum_nonneg
      exact fun i _ => add_nonneg (sub_nonneg.mpr (book_mono _ _ (filter_subset _ _)))
        (mul_nonneg (rate_pos s qp le_rfl _) (sub_nonneg.mpr (book_mono _ _ (filter_subset _ _))))
    apply le_trans (div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg (by positivity) hz))
      (by positivity : 0 ≤ B'^r))
    have hbp : 0 ≤ book w r s := by unfold book N; positivity
    rw [div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left rr' (by positivity))
    have a := mul_le_mul_of_nonneg_left hl' (show 0 ≤ d*r by positivity)
    have b := mul_le_mul_of_nonneg_right W.small (show 0 ≤ d*r*C^r*B^r by positivity)
    rw [← mul_assoc,add_mul,div_mul_eq_mul_div]; field_simp
    linarith only [a,b]
  · have hh := lt_of_not_ge hl
    have ep := W.he
    have H := drift ht ha hc hA hm qp ep W.eu (lt_of_le_of_lt (by positivity) hh)
      (W.one.trans (by gcongr)) (W.two.trans (by gcongr))
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : 0 ≤ book w r s := by unfold book N; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left rr hb)
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ d/q by positivity)
    rw [show d/q*((1-e)*r*q*book w r s) = (1-e)*r*d*book w r s by field_simp] at H'
    linarith only [mul_le_mul_of_nonneg_right H' (show 0 ≤ B^r by positivity)]


def unit (s : Finset V) : ℝ := 1

lemma step_unit {K τ : ℝ} (p : Law s) (hq : 1 ≤ q) (hk : 0 ≤ K) (hp : 0 ≤ τ)
    (hc : τ * (q * (N s * (2 + K * N s ^ 2))) ≤ 1) :
    (p.step G hq hk hp hc).E unit = p.E unit := by
  rw [step_E,show loss G K q unit = 0 by ext u; change Move G u _ unit = 0; simp [Move,unit]]
  simp

/-- Average the drift on outcomes below the cap. On other outcomes use
only that the next risk is at most one. -/
lemma step_risk (p : Law s) (P : Family G s F t) (W : Window t q e B B' C d r B t)
    (hq : 1 ≤ q) (hp : 0 ≤ d/q)
    (hc : d/q*(q*(N s*(2+(0:ℝ)*N s^2))) ≤ 1) (h1 : p.E unit = 1) :
    (p.step G hq (le_refl (0:ℝ)) hp hc).E (risk F r B') ≤
    p.E (risk F r B) + F.card * (2*d*r*C^r) := by
  let z : ℝ := F.card * (2*d*r*C^r)
  let H := risk F r B' - (d/q) • loss G 0 q (risk F r B')
  have eq : p.E (risk F r B + z • unit) = p.E (risk F r B) + z := by simp [h1]
  change p.E H ≤ p.E (risk F r B) + z
  rw [← eq]
  apply p.mono
  intro u hu
  have hn : N u ≤ N s := Nat.cast_le.mpr (card_le_card hu)
  have hq' : 0 < q := by linarith
  have hc' : d/q*(q*(N u*(2+(0:ℝ)*N u^2))) ≤ 1 := by
    simp only [zero_mul,add_zero] at hc ⊢
    exact le_trans (by gcongr) hc
  let l := (start u).step G hq (le_refl (0:ℝ)) hp hc'
  have hE (f) : l.E f = f u - d/q * loss G 0 q f u := by unfold l; rw [step_E]; rfl
  change l.E (risk F r B') ≤ risk F r B u + z*1
  rw [mul_one]
  by_cases ht : risk F r B u < 1
  · have cap := P.cap u hu B (fun _ hw => risk_cap W.bp ht hw)
    have hh := sum_le_sum (s:=F) (fun w hw => one_book W W.bp.le P.ht ((monoA hu).trans P.ha)
      cap (P.hd u hu w hw) hq l hE)
    have hm : mass F r B' = ∑ w ∈ F, (B'^r)⁻¹ • book w r := by
      ext a; simp [mass,sum_apply]
    apply le_trans (l.mono (H:=mass F r B') (fun _ _ => min_le_right _ _))
    rw [hm,map_sum]
    have Hm : risk F r B u = mass F r B u :=
      min_eq_right ((min_lt_iff.mp ht).resolve_left (lt_irrefl _)).le
    rw [Hm]
    simpa [sum_add_distrib,mass,z] using hh
  · have hle := l.mono (F:=risk F r B') (H:=unit) (fun _ _ => min_le_left _ _)
    have hz : l.E unit = 1 := by unfold l; rw [step_unit]; rfl
    have cp := W.cp
    have dp' := W.hd
    exact hle.trans (hz.le.trans (le_add_of_le_of_nonneg (le_of_not_gt ht) (by unfold z; positivity)))

end Discard.Five
