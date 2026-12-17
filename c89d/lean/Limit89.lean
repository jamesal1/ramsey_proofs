module
public import Flags

/- Characterize the actual limit by finite sampling with replacement.
The upper estimate below is exact even with repeated sampled labels. -/
@[expose] public noncomputable section
open scoped Classical Topology
namespace Comparison.Catalogue
open Flags Filter Finset
variable {n m : ℕ} {b : Graph (Fin m)} {p : Fin m → ℝ}

theorem inj_draw (hp : Law p) (hb : Symmetric b) (f : Fin 7 → Fin n)
    (hf : Function.Injective f) :
    draw p (fun v => yes (monoTuple (pull b v) f)) = mono (bit b) p 7 := by
  let e := (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl ↥(Set.range f)ᶜ)).trans
    (Equiv.Set.sumCompl (Set.range f))
  let t := fun w : Fin 7 ⊕ ↥(Set.range f)ᶜ → Fin m => yes (monoTuple b (w ∘ Sum.inl))
  apply (reindex p e t).trans
  rw [disjoint]
  change draw p (fun u => draw p (fun _ : ↥(Set.range f)ᶜ → Fin m => yes (monoTuple b u))) = _
  have hi : Symmetric (inv b) := by intro i j; unfold inv; rw [hb]
  simp only [draw_const hp,two,draw_add,mono,← bit_opp,K_iid hb,K_iid hi]
  simp [draw,yes]

theorem min_le {a : Graph (Fin n)} (ha : Symmetric a) : minimum n ≤ density a := by
  apply csInf_le _ (show density a ∈ {r | ∃ b : Graph (Fin n), Symmetric b ∧ r = density b}
    from ⟨a,ha,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨b,_,rfl⟩
  unfold density
  positivity

theorem min_le_draw (hn : 7 ≤ n) (hp : Law p) (hb : Symmetric b) :
    minimum n ≤ mono (bit b) p 7 := by
  let t (v : Fin n → Fin m) := ∑ f ∈ inj7 n, yes (monoTuple (pull b v) f)
  have E : draw p t = (n.descFactorial 7 : ℝ) * mono (bit b) p 7 := by
    calc
      _ = ∑ f ∈ inj7 n, draw p (fun v => yes (monoTuple (pull b v) f)) := by
        simp only [draw,t,Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ _f ∈ inj7 n, mono (bit b) p 7 :=
        Finset.sum_congr rfl fun f hf => inj_draw hp hb f (Finset.mem_filter.mp hf).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,inj_card]
  have u (v : Fin n → Fin m) : (n.descFactorial 7 : ℝ) * minimum n ≤ t v := by
    apply (mul_le_mul_of_nonneg_left
      (min_le (a := pull b v) (fun i j => hb _ _)) (by positivity : (0:ℝ) ≤ n.descFactorial 7)).trans
    have pos : 0 < (n.choose 7 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    unfold t
    rw [ordered_good,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,density]
    exact le_of_eq (by field_simp)
  have h := draw_nonneg hp _ fun v => sub_nonneg.mpr (u v)
  rw [draw_sub,E,draw_const hp] at h
  exact le_of_mul_le_mul_left (sub_nonneg.mp h)
    (by exact_mod_cast Nat.descFactorial_pos.mpr hn)

def models : Set ℝ :=
  {r | ∃ m : ℕ, 0 < m ∧ ∃ b : Graph (Fin m), Symmetric b ∧ r = mono (bit b) (uniform m) 7}
def c7 := sInf models

theorem models_bdd : BddBelow models := by
  refine ⟨minimum 7,?_⟩
  rintro _ ⟨m,hm,b,hb,rfl⟩
  exact min_le_draw le_rfl (uniform_law hm) hb

theorem sandwiched (hn : 7 ≤ n) : c7 - 21/n ≤ minimum n ∧ minimum n ≤ c7 := by
  constructor
  · refine le_csInf ⟨_,(fun _ _ => true),fun _ _ => rfl,rfl⟩ ?_
    rintro _ ⟨b,hb,rfl⟩
    apply sub_le_iff_le_add.mpr
    exact (csInf_le models_bdd ⟨n,by omega,b,hb,rfl⟩).trans (finite_error hb hn)
  · refine le_csInf (s := models) ⟨_,1,by decide,(fun _ _ => true),fun _ _ => rfl,rfl⟩ ?_
    rintro _ ⟨m,hm,b,hb,rfl⟩
    exact min_le_draw hn (uniform_law hm) hb

theorem limit : Tendsto minimum atTop (𝓝 c7) := by
  have h : Tendsto (fun n : ℕ => c7 - 21/n) atTop (𝓝 c7) := by
    simpa using (tendsto_const_nhds (x := c7)).sub (tendsto_const_div_atTop_nhds_zero_nat (21:ℝ))
  exact h.squeeze' tendsto_const_nhds
    ((eventually_ge_atTop 7).mono fun _ hn => (sandwiched hn).1)
    ((eventually_ge_atTop 7).mono fun _ hn => (sandwiched hn).2)

#print axioms limit
end Comparison.Catalogue
