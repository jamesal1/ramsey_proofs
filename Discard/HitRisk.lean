module

public import Discard.PairMoment

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

variable {F : Finset (Finset V)} {x d q t B B' C e : ℝ} {r : ℕ}

lemma hit_drift_of {K b : ℝ} (hq : 0 < q) (hk : 0 ≤ K)
    (he : 0 < e) (he' : e ≤ 1) (hb : 0 < b)
    (hm : 0 < N (w ∩ s))
    (moment : ∀ D : ℝ, N (w ∩ s)*q ≤ D → (∑ i ∈ s, deg G (w ∩ s) i) ≤ D →
      ∑ i ∈ s, deg G (w ∩ s) i ^ 2 ≤ b * N (w ∩ s) * D)
    (pay : 2*r*b ≤ e) (del' : 1 ≤ b*N (w ∩ s)) :
    ((1-e)*r*q)*book w r s ≤ loss G K q (book w r) s := by
  let h := rate G s K q
  let m := N (w ∩ s)
  let A := ∑ i ∈ s, deg G (w ∩ s) i
  let H := ∑ i ∈ w ∩ s, h i
  have hp : ∀ i, 0 ≤ h i := rate_pos s hq hk
  have hh : 0 ≤ H := sum_nonneg fun i _ => hp i
  have hl : m*q ≤ A+H := by
    unfold A H m
    rw [load_sum,← sum_add_distrib]
    have hu (i : V) : q ≤ deg G s i + h i := by
      unfold h rate
      linarith [le_max_left (q-deg G s i) 0,mul_nonneg (div_nonneg hk hq.le) (rp (G:=G) (s:=s) i)]
    simpa [N] using sum_le_sum (s:=w ∩ s) (fun i _ => hu i)
  have ap' : 0 ≤ A := sum_nonneg fun _ _ => dp _
  have hp' := moment _ hl (le_add_of_nonneg_right hh)
  let R := (∑ i ∈ s, deg G (w ∩ s) i ^ 2) + H
  have hr : R ≤ 2*b*m*(A+H) := by
    have h1' := mul_le_mul_of_nonneg_right del' hh
    unfold R m
    linarith only [hp',h1',mul_nonneg (mul_pos hb hm).le ap']
  have hz : r*m^r*m*(A+H) ≤ m^2*loss G K q (book w r) s + (r:ℝ)^2*m^r*R :=
    move_book G s w r h hp
  have mpos : 0 < m := hm
  have h3 : (r:ℝ)*R ≤ e*m*(A+H) := by
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_right pay (show 0 ≤ m*(A+H) by positivity)]
  change ((1-e)*r*q)*m^r ≤ _
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (r:ℝ)*m^r by positivity)
  have h5 := mul_le_mul_of_nonneg_left hl (show 0 ≤ (1-e)*(r:ℝ)*m^r*m by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
  linarith only [hz,h4,h5]

lemma hit_drift_many {j : ℕ} (hj : 0 < j) {K b : ℝ} (ht : 1 ≤ t) (ha : α G s ≤ t)
    (hc : Cap G s B) (bp : 0 ≤ B) (hq : 0 < q) (hk : 0 ≤ K)
    (he : 0 < e) (he' : e ≤ 1) (hb : 0 < b)
    (hm : 0 < N (w ∩ s)) (h1 : 4*t ≤ b^j*N (w ∩ s))
    (h2 : 16*t*B^j ≤ b^(2*j)*q^j) (pay : 2*r*b ≤ e) (del' : 1 ≤ b*N (w ∩ s)) :
    ((1-e)*r*q)*book w r s ≤ loss G K q (book w r) s := by
  refine hit_drift_of hq hk he he' hb hm ?_ pay del'
  intro D hd hh
  exact second_moment_many hj (by linarith) ha bp hc inter_subset_right hq hb hd hh h1 h2

lemma hit_drift {K b : ℝ} (ht : 1 ≤ t) (ha : α G s ≤ t)
    (hc : Cap G s B) (bp : 0 ≤ B) (hq : 0 < q) (hk : 0 ≤ K)
    (he : 0 < e) (he' : e ≤ 1) (hb : 0 < b)
    (hm : 0 < N (w ∩ s)) (h1 : 4*t ≤ b^2*N (w ∩ s))
    (h2 : 16*t*B^2 ≤ b^4*q^2) (pay : 2*r*b ≤ e) (del' : 1 ≤ b*N (w ∩ s)) :
    ((1-e)*r*q)*book w r s ≤ loss G K q (book w r) s := by
  exact hit_drift_many (j:=2) (by decide) ht ha hc bp hq hk he he' hb hm h1 h2 pay del'

/-- The number of independent samples j may change between steps.
It is unrelated to the power r used to detect barrier crossings. -/
structure ManyRoom (j : ℕ) (t q e B B' C d : ℝ) (r : ℕ) (A Z : ℝ) : Prop where
  bp : 0 < B
  bn : 0 < B'
  cp : 0 ≤ C
  he : 0 < e
  eu : e ≤ 1
  hd : 0 < d
  small : d*r ≤ 1/2
  ratio : exp (-((1-e)*r*d))*B^r ≤ B'^r
  zp : 0 < Z
  one : 4*t ≤ Z^j*(C*B)
  two : 16*t*A^j ≤ Z^(2*j)*q^j ∨
    (t ≤ (Z/8)^j*(C*B) ∧ t*A^j ≤ (Z/8)^j*q^j)
  pay : 2*r*Z ≤ e
  del : 1 ≤ Z*(C*B)

/-- The existing schedule supplies two-hit thresholds. -/
abbrev Room := ManyRoom 2

lemma hit_book_of {j : ℕ} {A Z K : ℝ} (W : ManyRoom j t q e B B' C d r A Z)
    (drift : C*B < N (w ∩ s) →
      ((1-e)*r*q)*book w r s ≤ loss G K q (book w r) s)
    (hk : 0 ≤ K) (hq : 1 ≤ q)
    (p : Law s) (hp : ∀ f, p.E f = f s - d/q * loss G K q f s) :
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
    have hz : 0 ≤ loss G K q (book w r) s := by
      apply sum_nonneg
      exact fun i _ => add_nonneg (sub_nonneg.mpr (book_mono _ _ (filter_subset _ _)))
        (mul_nonneg (rate_pos s qp hk _) (sub_nonneg.mpr (book_mono _ _ (filter_subset _ _))))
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
    have H := drift hh
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : 0 ≤ book w r s := by unfold book N; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left rr hb)
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ d/q by positivity)
    rw [show d/q*((1-e)*r*q*book w r s) = (1-e)*r*d*book w r s by field_simp] at H'
    linarith only [mul_le_mul_of_nonneg_right H' (show 0 ≤ B^r by positivity)]


lemma hit_book {j : ℕ} {A Z K : ℝ} (W : ManyRoom j t q e B B' C d r A Z) (hA : 0 ≤ A) (ht : 1 ≤ t) (ha : α G s ≤ t)
    (hc : Cap G s A) (hk : 0 ≤ K) (hq : 1 ≤ q)
    (p : Law s) (hp : ∀ f, p.E f = f s - d/q * loss G K q f s)
    (hj : 0 < j := by decide) :
    (B'^r)⁻¹*p.E (book w r) ≤ (B^r)⁻¹*book w r s + 2*d*r*C^r := by
  refine hit_book_of W ?_ hk hq p hp
  intro hh
  have cp := W.cp
  have bp := W.bp
  have zp := W.zp
  have qp : 0 < q := by linarith
  refine hit_drift_of qp hk W.he W.eu zp (lt_of_le_of_lt (by positivity) hh)
    ?_ W.pay (W.del.trans (by gcongr))
  intro D hd hs
  rcases W.two with old | ⟨h1,h2⟩
  · exact second_moment_many hj (by linarith) ha hA hc inter_subset_right qp zp hd hs
      (W.one.trans (by gcongr)) old
  · exact pair_moment hj (by linarith) ha hA hc inter_subset_right qp zp hd hs
      (h1.trans (by gcongr)) h2

lemma hit_risk {j : ℕ} {K Z : ℝ} (hk : 0 ≤ K) (p : Law s) (ha : α G s ≤ t) (ht1 : 1 ≤ t)
    (P : ∀ u ⊆ s, (∀ w ∈ F, N (w ∩ u) ≤ B) → Cap G u B)
    (W : ManyRoom j t q e B B' C d r B Z)
    (hq : 1 ≤ q) (hp : 0 ≤ d/q)
    (hc : d/q*(q*(N s*(2+K*N s^2))) ≤ 1) (h1 : p.E unit = 1) (hj : 0 < j := by decide) :
    (p.step G hq hk hp hc).E (risk F r B') ≤
    p.E (risk F r B) + F.card * (2*d*r*C^r) := by
  let z : ℝ := F.card * (2*d*r*C^r)
  let H := risk F r B' - (d/q) • loss G K q (risk F r B')
  have eq : p.E (risk F r B + z • unit) = p.E (risk F r B) + z := by simp [h1]
  change p.E H ≤ p.E (risk F r B) + z
  rw [← eq]
  apply p.mono
  intro u hu
  have hn : N u ≤ N s := Nat.cast_le.mpr (card_le_card hu)
  have hq' : 0 < q := by linarith
  have hc' : d/q*(q*(N u*(2+K*N u^2))) ≤ 1 := by
    have ns : 0 ≤ N u := by unfold N; positivity
    have ns' := ns.trans hn
    exact le_trans (by gcongr) hc
  let l := (start u).step G hq hk hp hc'
  have hE (f) : l.E f = f u - d/q * loss G K q f u := by unfold l; rw [step_E]; rfl
  change l.E (risk F r B') ≤ risk F r B u + z*1
  rw [mul_one]
  by_cases ht : risk F r B u < 1
  · have cap := P u hu (fun _ hw => risk_cap W.bp ht hw)
    have hh := sum_le_sum (s:=F) (fun w hw => hit_book (w:=w) W W.bp.le ht1 ((monoA hu).trans ha)
      cap hk hq l hE hj)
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

end Discard.Hit
