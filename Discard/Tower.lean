module

public import Discard.FiveLinks

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Factor
open Five Law
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

/-- The label j means that the common neighborhood is free of K_(j+2).
The edge level is m-2 when the forbidden clique has size m+2. -/
abbrev Books (V : Type) := Finset (ℕ × Finset V)
def child (B : ℕ → ℝ) (j : ℕ) := if j = 0 then 0 else B (j-1)

variable {F : Books V} {d q t C e : ℝ} {r m : ℕ} {B B' : ℕ → ℝ}

def mass (F : Books V) (r : ℕ) (B : ℕ → ℝ) (s : Finset V) :=
  ∑ w ∈ F, ((B w.1)^r)⁻¹ * book w.2 r s
/-- Capping the sum at one handles exceptional outcomes without stopping
the underlying law. Below the cap every monitored set obeys its own barrier. -/
def risk (F : Books V) (r : ℕ) (B : ℕ → ℝ) (s : Finset V) :=
  min 1 (mass F r B s)

lemma risk_pos (F : Books V) (r : ℕ) (hb : ∀ j, 0 < B j) (s : Finset V) :
    0 ≤ risk F r B s := by
  unfold risk mass
  exact le_min zero_le_one (sum_nonneg fun w _ => by have := hb w.1; unfold book N; positivity)

lemma risk_cap {w : ℕ × Finset V} (hb : ∀ j, 0 < B j) (h : risk F r B s < 1) (hw : w ∈ F) : N (w.2 ∩ s) ≤ B w.1 := by
  have hh : mass F r B s < 1 := (min_lt_iff.mp h).resolve_left (lt_irrefl _)
  have hh' : ((B w.1)^r)⁻¹ * book w.2 r s < 1 :=
    lt_of_le_of_lt (single_le_sum (f:=fun u => ((B u.1)^r)⁻¹ * book u.2 r s)
       (fun u _ => by have := hb u.1; unfold book N; positivity) hw) hh
  have := hb w.1
  rw [inv_mul_lt_iff₀ (by positivity),mul_one] at hh'
  exact le_of_not_gt fun hn => hh'.not_ge (pow_le_pow_left₀ (hb _).le hn.le _)

lemma risk_init (hb : ∀ j, 0 < B j) (hc : 0 ≤ C)
    (h : ∀ w ∈ F, N (w.2 ∩ s) ≤ C*B w.1) :
    risk F r B s ≤ F.card * C^r := by
  apply (min_le_right _ _).trans
  have hh (w) (hw : w ∈ F) : ((B w.1)^r)⁻¹ * book w.2 r s ≤ C^r := by
    have := hb w.1
    rw [inv_mul_le_iff₀ (by positivity),mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (by unfold N; positivity) (h w hw) _
  simpa [mass] using sum_le_sum hh

structure Family (G : SimpleGraph V) (s : Finset V) (F : Books V) (m : ℕ) (t : ℝ) : Prop where
  ha : α G s ≤ t
  ht : 1 ≤ t
  index : ∀ w ∈ F, w.1 ≤ m-2
  hd : ∀ u ⊆ s, ∀ B : ℕ → ℝ, (∀ w ∈ F, N (w.2 ∩ u) ≤ B w.1) →
    ∀ w ∈ F, M G (w.2 ∩ u) ≤ N (w.2 ∩ u)*child B w.1
  cap : ∀ u ⊆ s, ∀ B : ℕ → ℝ, (∀ w ∈ F, N (w.2 ∩ u) ≤ B w.1) → Cap G u (B (m-2))

/-- Average the drift on outcomes below the cap. On other outcomes use
only that the next risk is at most one. -/
lemma step_risk (p : Law s) (P : Family G s F m t)
    (bp : ∀ j, 0 < B j) (cp : 0 ≤ C) (dp' : 0 < d)
    (W : ∀ j ≤ m-2, Window t q e (B j) (B' j) C d r (B (m-2)) (child B j))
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
  · have hcap := fun w (hw : w ∈ F) => risk_cap bp ht hw
    have cap := P.cap u hu B hcap
    have hh := sum_le_sum (s:=F) (fun w hw => one_book (W _ (P.index w hw)) (bp _).le P.ht ((monoA hu).trans P.ha)
      cap (P.hd u hu B hcap w hw) hq l hE)
    have hm : mass F r B' = ∑ w ∈ F, ((B' w.1)^r)⁻¹ • book w.2 r := by
      ext a; simp [mass,sum_apply]
    apply le_trans (l.mono (H:=mass F r B') (fun _ _ => min_le_right _ _))
    rw [hm,map_sum]
    have Hm : risk F r B u = mass F r B u :=
      min_eq_right ((min_lt_iff.mp ht).resolve_left (lt_irrefl _)).le
    rw [Hm]
    simpa [sum_add_distrib,mass,z] using hh
  · have hle := l.mono (F:=risk F r B') (H:=unit) (fun _ _ => min_le_left _ _)
    have hz : l.E unit = 1 := by unfold l; rw [step_unit]; rfl
    exact hle.trans (hz.le.trans (le_add_of_le_of_nonneg (le_of_not_gt ht) (by unfold z; positivity)))

end Discard.Factor
