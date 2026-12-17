module

public import Discard.SignedRun

/-! Simultaneous independent discards. The law is finite and specified
on all containment events, so higher moments remain available. -/
@[expose] public section
noncomputable section
open Finset Real Discard.Hit Discard.Hit.Sample Discard.Hit.Info
open scoped Classical
namespace Discard.CenteredHits
open Five Law
set_option maxHeartbeats 1800000
variable {V : Type} {s : Finset V} {p : Law s} {b f : V → ℝ} {δ : ℝ}

def Flags (p : Law s) (b : V → ℝ) : Prop :=
  ∀ a ⊆ s, p.E (fun w => if a ⊆ w then (1:ℝ) else 0) = ∏ v ∈ a, b v

def coin (p : Law s) (v : V) {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) : Law (insert v s) where
  E := {
    toFun := fun F => (1-r)*p.E F + r*p.E (fun w => F (insert v w))
    map_add' := by
      intro F G
      change (1-r)*p.E (F+G) + r*p.E ((fun w => F (insert v w)) + (fun w => G (insert v w))) = _
      rw [map_add,map_add]
      ring
    map_smul' := by
      intro c F
      change (1-r)*p.E (c • F) + r*p.E (c • (fun w => F (insert v w))) = c * _
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      ring }
  pos := by
    intro F hF
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi)
      (p.pos F fun w hw => hF w (hw.trans (subset_insert _ _))))
      (mul_nonneg lo (p.pos _ fun w hw => hF _ (insert_subset_insert v hw)))

lemma flags_exist (bn : ∀ v ∈ s, 0 ≤ b v) (bu : ∀ v ∈ s, b v ≤ 1) :
    ∃ p : Law s, Flags p b := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨start ∅, fun a ha => ?_⟩
    rw [subset_empty.mp ha,prod_empty]
    change (if (∅ : Finset V) ⊆ ∅ then (1:ℝ) else 0) = 1
    simp
  | @insert v s hv ih =>
    obtain ⟨p,hp⟩ := ih (fun i hi => bn i (mem_insert_of_mem hi))
      (fun i hi => bu i (mem_insert_of_mem hi))
    refine ⟨coin p v (bn v (mem_insert_self _ _)) (bu v (mem_insert_self _ _)),fun a ha => ?_⟩
    change (1-b v)*p.E (fun w => if a ⊆ w then (1:ℝ) else 0) +
      b v*p.E (fun w => if a ⊆ insert v w then (1:ℝ) else 0) = _
    have eq (w : Finset V) : a ⊆ insert v w ↔ a.erase v ⊆ w := by
      simp only [Finset.subset_iff,mem_insert,mem_erase]
      grind
    simp_rw [eq]
    rw [hp _ ((eq s).mp ha)]
    by_cases h : v ∈ a
    · have z : p.E (fun w => if a ⊆ w then (1:ℝ) else 0) = 0 := by
        rw [← map_zero p.E]
        apply le_antisymm
        · exact p.mono fun w hw => by simp [show ¬ a ⊆ w from fun e => hv (hw (e h))]
        · exact p.mono fun w _ => by simp; split <;> norm_num
      rw [z,mul_zero,zero_add,mul_prod_erase _ _ h]
    · rw [erase_eq_of_notMem h] at *
      rw [hp _ (by simpa [h] using (eq s).mp ha)]
      ring

def bit (v : V) (w : Finset V) : ℝ := if v ∈ w then 1 else 0

lemma Flags.norm (hp : Flags p b) : p.E unit = 1 := by
  simpa [unit,show (fun _ : Finset V => (1:ℝ)) = unit by rfl] using hp ∅ (empty_subset s)

lemma Flags.single (hp : Flags p b) {v : V} (hv : v ∈ s) : p.E (bit v) = b v := by
  unfold bit
  simpa using hp {v} (singleton_subset_iff.mpr hv)

lemma Flags.pair (hp : Flags p b) {v i : V} (hv : v ∈ s) (hi : i ∈ s) (ne : v ≠ i) :
    p.E (fun w => bit v w * bit i w) = b v*b i := by
  have z := hp {v,i} (insert_subset hv (singleton_subset_iff.mpr hi))
  rw [prod_insert (by simp [ne]),prod_singleton] at z
  rw [← z]
  congr 1
  ext w
  simp only [bit,insert_subset_iff,singleton_subset_iff]
  split_ifs <;> simp_all

lemma Flags.cov (hp : Flags p b) {v i : V} (hv : v ∈ s) (hi : i ∈ s) :
    p.E (fun w => (bit v w-b v)*(bit i w-b i)) =
      if v = i then b i - b i^2 else 0 := by
  have h (w : Finset V) : (bit v w-b v)*(bit i w-b i) =
      bit v w * bit i w - b i * bit v w - b v * bit i w + b v * b i := by ring
  simp_rw [h]
  rw [Eadd,Esub,Esub,Emul,Emul,hp.single hv,hp.single hi,Econst hp.norm]
  by_cases eq : v = i
  · subst v
    have h' : (fun w => bit i w * bit i w) = bit i := by
      ext w; unfold bit; split <;> simp
    rw [h',hp.single hi,ite_eq_left rfl]; ring
  · rw [hp.pair hv hi eq,ite_eq_right eq]; ring

def noise (s : Finset V) (f b : V → ℝ) (w : Finset V) :=
  ∑ v ∈ s, f v * (bit v w - b v)

lemma Flags.square (hp : Flags p b) (f : V → ℝ) :
    p.E (fun w => (noise s f b w)^2) = ∑ v ∈ s, f v * f v * (b v - b v^2) := by
  let g (v : V) (w : Finset V) := f v * (bit v w - b v)
  have expand (w) : (noise s f b w)^2 = ∑ v ∈ s, ∑ i ∈ s, g v w * g i w := by
    simp only [← mul_sum,← sum_mul,sq,noise,g]
  simp_rw [expand]
  rw [expect_sum p s (fun v w => ∑ i ∈ s, g v w * g i w)]
  refine sum_congr rfl fun v hv => ?_
  rw [expect_sum p s (fun i w => g v w * g i w)]
  have h (i) (hi : i ∈ s) : p.E (fun w => g v w * g i w) =
      f v * f i * (if v = i then b i - b i^2 else 0) := by
    unfold g
    simp_rw [mul_mul_mul_comm (f v) _ (f i)]
    rw [Emul,hp.cov hv hi]
  rw [sum_eq_single_of_mem v hv (fun i hi ne => by rw [h i hi,ite_eq_right ne.symm,mul_zero]),
    h v hv,ite_eq_left rfl]

lemma Flags.tail (hp : Flags p b) {d e : ℝ} (dp : 0 < d)
    (small : δ ≤ d^2*e) (dn : 0 ≤ δ)
    (fn : ∀ v ∈ s, 0 ≤ f v) (fm : ∑ v ∈ s, f v ≤ 1) (fa : ∀ v ∈ s, f v ≤ δ) :
    p.E (fun w => if d < noise s f b w then (1:ℝ) else 0) ≤ e := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos dp)
  have h : d^2 * p.E (fun w => if d < noise s f b w then (1:ℝ) else 0) ≤
      p.E (fun w => (noise s f b w)^2) := by
    rw [← Emul]
    apply p.mono
    intro w _
    split
    · next hi => rw [mul_one]; exact pow_le_pow_left₀ dp.le hi.le 2
    · rw [mul_zero]; exact sq_nonneg _
  rw [hp.square] at h
  refine h.trans (le_trans (b := ∑ v ∈ s, δ*f v) (sum_le_sum fun v hv => ?_) ?_)
  · exact (mul_le_of_le_one_right (mul_self_nonneg _) (by
      nlinarith only [sq_nonneg (b v-1/2)])).trans (mul_le_mul_of_nonneg_right (fa v hv) (fn v hv))
  · rw [← mul_sum]
    exact (mul_le_of_le_one_right dn fm).trans small

end Discard.CenteredHits
