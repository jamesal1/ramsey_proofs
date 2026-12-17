module

public import Discard.IndependentFlags

/-! Select a uniform center and discard its closed neighborhood, a set of
exceptions and the independently flagged vertices. -/
@[expose] public section
noncomputable section
open Finset Real Discard.Hit Discard.Hit.Sample Discard.Hit.Info
open scoped Classical
namespace Discard.CenteredHits
open Five Law
set_option maxHeartbeats 2000000
variable {V : Type} {s X : Finset V} {p : Law s} {G : SimpleGraph V} {q u : ℝ}

def residual (G : SimpleGraph V) (s X : Finset V) (i : V) (w : Finset V) :=
  (drop G s i \ X) \ w

lemma extension {i : V} (hi : i ∈ s) (X w : Finset V) :
    α G (residual G s X i w) + 1 ≤ α G s :=
  (add_le_add_left (monoA (sdiff_subset.trans sdiff_subset)) _).trans (takeA hi)

def select (G : SimpleGraph V) (X : Finset V) (p : Law s) : Law s where
  E := {
    toFun := fun F => (∑ i ∈ s, p.E (fun w => F (residual G s X i w)))/N s
    map_add' := by
      intro F H
      simp only [Pi.add_apply,Eadd,sum_add_distrib,add_div]
    map_smul' := by
      intro c F
      simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Emul,← mul_sum,mul_div_assoc] }
  pos := by
    intro F hF
    apply div_nonneg _ (by unfold N; positivity)
    exact sum_nonneg fun i _ => p.pos _ fun w _ =>
      hF _ (sdiff_subset.trans (sdiff_subset.trans (filter_subset _ _)))

lemma eval_select (F : Finset V → ℝ) :
    (select G X p).E F = (∑ i ∈ s, p.E (fun w => F (residual G s X i w)))/N s := rfl

lemma norm_select (ns : 0 < N s) (pn : p.E unit = 1) :
    (select G X p).E unit = 1 := by
  rw [eval_select]
  change (∑ _ ∈ s, p.E unit)/N s = 1
  simp [pn,← show N s = (s.card:ℝ) from rfl,ns.ne']

def charge (X : Finset V) (q : ℝ) (w : Finset V) (v : V) :=
  if v ∈ w then 0 else if v ∈ X then q else 1

def flagRate (G : SimpleGraph V) (s X : Finset V) (q : ℝ) (v : V) :=
  if v ∈ X then 0 else
    (q*N s-(1+deg G s v))/(N s-(1+deg G s v))

lemma flag_bounds (ns : 0 < N s) (qs : q ≤ 1/2) (un : 0 ≤ u)
    (trim : ∀ v ∈ s, 1+deg G s v ≤ q*N s)
    (reg : ∀ v ∈ s, v ∉ X → (q-u/2)*N s ≤ 1+deg G s v) :
    ∀ v ∈ s, 0 ≤ flagRate G s X q v ∧ flagRate G s X q v ≤ u := by
  intro v hv
  unfold flagRate
  split
  · exact ⟨le_rfl,un⟩
  next vx =>
    have half : 1+deg G s v ≤ 1/2*N s :=
      (trim v hv).trans (mul_le_mul_of_nonneg_right qs ns.le)
    have pos : 0 < N s-(1+deg G s v) := by linarith
    exact ⟨div_nonneg (sub_nonneg.mpr (trim v hv)) pos.le,(div_le_iff₀ pos).mpr
      (by linarith only [reg v hv vx,mul_le_mul_of_nonneg_left half un])⟩

lemma charge_mean (ns : 0 < N s) (qs : q ≤ 1/2)
    (trim : ∀ v ∈ s, 1+deg G s v ≤ q*N s)
    (hp : Flags p (flagRate G s X q)) (v : V) (hv : v ∈ s) :
    (select G X p).E (fun w => charge X q w v) = q := by
  rw [eval_select]
  by_cases vx : v ∈ X
  · simp only [charge,residual,mem_sdiff,vx,not_true_eq_false,and_false,false_and,
      ite_false,ite_true,Econst hp.norm,sum_const,nsmul_eq_mul]
    change N s * q / N s = q
    field_simp
  let b := flagRate G s X q v
  have eq (i : V) (hi : i ∈ s) : p.E (fun w => charge X q (residual G s X i w) v) =
      if i ∈ drop G s v then b else 1 := by
    by_cases h : i ∈ drop G s v
    · have z : v ∈ drop G s i := by
        have hh := (mem_filter.mp h).2
        exact mem_filter.mpr ⟨hv,fun e => hh.1 e.symm,Ne.symm hh.2⟩
      rw [ite_eq_left h,← show p.E (bit v) = b from hp.single hv]
      congr 1
      ext w
      simp [charge,residual,vx,z,bit]
    · have z : v ∉ drop G s i := by
          intro e
          have hh := (mem_filter.mp e).2
          exact h (mem_filter.mpr ⟨hi,fun a => hh.1 a.symm,Ne.symm hh.2⟩)
      simp [charge,residual,vx,z,h,Econst hp.norm]
  rw [sum_congr rfl eq]
  have e (i : V) : (if i ∈ drop G s v then b else 1) =
      1 + (if i ∈ drop G s v then b-1 else 0) := by split <;> ring
  simp_rw [e]
  have sub : drop G s v ⊆ s := filter_subset _ _
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  change (N s + N (drop G s v)*(b-1))/N s = q
  have d := nDrop (G:=G) v hv
  have pos : 0 < N s-(1+deg G s v) := by
    linarith only [trim v hv,mul_le_mul_of_nonneg_right qs ns.le,ns]
  rw [show N (drop G s v) = N s-(1+deg G s v) by linarith only [d]]
  unfold b flagRate
  rw [ite_eq_right vx,mul_sub,mul_div_cancel₀ _ pos.ne',div_eq_iff ns.ne']
  ring

lemma order_select (ns : 0 < N s) (qs : q ≤ 1/2)
    (trim : ∀ v ∈ s, 1+deg G s v ≤ q*N s)
    (hp : Flags p (flagRate G s X q)) :
    (select G X p).E N = (1-q)*N (s \ X) := by
  let F := fun w => ∑ v ∈ s \ X, (1 - charge X q w v)
  have eq (i : V) (w) : N (residual G s X i w) = F (residual G s X i w) := by
    let a := residual G s X i w
    have sub : a ⊆ s \ X := sdiff_subset.trans (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl)
    have c (v : V) (hv : v ∈ s \ X) : 1 - charge X q a v = if v ∈ a then 1 else 0 := by
      simp [charge,(mem_sdiff.mp hv).2]; split <;> norm_num
    change N a = ∑ v ∈ s \ X, (1 - charge X q a v)
    rw [sum_congr rfl c,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    simp [N]
  have e : (select G X p).E N = (select G X p).E F := by
    rw [eval_select,eval_select]; simp_rw [eq]
  rw [e]
  unfold F
  rw [expect_sum _ _ (fun v w => 1-charge X q w v)]
  have h := sum_congr (s₁:=s \ X) (s₂:=s \ X)
    (f:=fun v => (select G X p).E (fun w => 1-charge X q w v))
    (g:=fun _ => 1-q) rfl (fun v hv => by
      rw [Esub,Econst (norm_select ns hp.norm),charge_mean ns qs trim hp v (mem_sdiff.mp hv).1])
  rw [h,sum_const,nsmul_eq_mul,mul_comm]
  rfl

end Discard.CenteredHits
