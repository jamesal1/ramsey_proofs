module

public import Discard.CenteredMove

/-! A deterministic heavy-center estimate implies the diffuse hit test
for the graph process. Chebyshev suffices for the independent flags. -/
@[expose] public section
noncomputable section
open Finset Real Discard.Hit Discard.Hit.Sample Discard.Hit.Info
open scoped Classical
namespace Discard.CenteredHits
open Five Law
set_option maxHeartbeats 2000000
variable {V : Type} {s X : Finset V} {p : Law s} {G : SimpleGraph V} {q d δ e : ℝ}

/-- An additive error on subprobabilities avoids renormalizing the
restriction of a diffuse law to the nonexceptional vertices. -/
def Light (G : SimpleGraph V) (s : Finset V) (q d δ e : ℝ) : Prop :=
  ∀ g : V → ℝ, (∀ v ∈ s, 0 ≤ g v) → (∑ v ∈ s, g v) ≤ 1 →
    (∀ v ∈ s, g v ≤ δ) → ∃ T ⊆ s, N T ≤ e*N s ∧ ∀ i ∈ s, i ∉ T →
      ∑ v ∈ link G s i, g v ≤ q*(∑ v ∈ s, g v) + d

def ordinary (X : Finset V) (f : V → ℝ) (v : V) := if v ∈ X then 0 else f v

lemma center_bound (qn : 0 ≤ q) {f : V → ℝ} (fn : ∀ v ∈ s, 0 ≤ f v) (fm : ∑ v ∈ s, f v ≤ 1)
    {i : V} (hi : i ∈ s) (fi : f i ≤ d)
    (light : ∑ v ∈ link G s i, ordinary X f v ≤ q*(∑ v ∈ s, ordinary X f v) + d)
    (w : Finset V) (flag : ∑ v ∈ s, f v * bit v w ≤ 2*d) :
    ∑ v ∈ s, f v * charge X q (residual G s X i w) v ≤ q+4*d := by
  have h (v) (hv : v ∈ s) :
      f v * charge X q (residual G s X i w) v ≤
        q*f v - q*ordinary X f v + (if G.Adj i v then ordinary X f v else 0) +
          (if v = i then f i else 0) + f v * bit v w := by
    have z := fn v hv
    by_cases eq : v = i
    · subst v
      simp only [charge,residual,drop,mem_sdiff,mem_filter,hi,ne_eq,not_true_eq_false,
        and_false,false_and,ite_false,ite_true,ordinary,bit]
      split_ifs <;> linarith
    by_cases adj : G.Adj i v <;> by_cases vx : v ∈ X <;> by_cases vw : v ∈ w <;>
      simp [charge,residual,drop,hv,adj,vx,vw,eq,Ne.symm eq,ordinary,bit] <;> linarith
  have a := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    ← sum_filter,sum_ite_eq' s i,ite_eq_left hi] at a
  unfold link at light
  linarith only [a,light,fi,flag,mul_le_of_le_one_right qn fm]

theorem diffuse_select (ns : 0 < N s) (qn : 0 ≤ q) (dp : 0 < d)
    (dn : 0 ≤ δ) (atom : δ ≤ d) (small : δ ≤ d^2*e)
    (light : Light G s q d δ e) (hp : Flags p (flagRate G s X q))
    (bu : ∀ v ∈ s, flagRate G s X q v ≤ d) :
    Diffuse (select G X p) (charge X q) (q+4*d) (e+e) δ := by
  intro f fn fm fa
  let g := ordinary X f
  have gn (v) (hv : v ∈ s) : 0 ≤ g v := by unfold g ordinary; split <;> simp [fn v hv]
  have gu (v) (hv : v ∈ s) : g v ≤ f v := by unfold g ordinary; split <;> simp [fn v hv]
  obtain ⟨T,sub,sz,good⟩ := light g gn ((sum_le_sum gu).trans fm)
    (fun v hv => (gu v hv).trans (fa v hv))
  let b := flagRate G s X q
  let F := fun a => if q+4*d < ∑ v ∈ s, f v*charge X q a v then (1:ℝ) else 0
  let Z := fun w => if d < noise s f b w then (1:ℝ) else 0
  have tail : p.E Z ≤ e := hp.tail dp small dn fn fm fa
  have cost : (∑ v ∈ s, f v*b v) ≤ d := by
    have h := sum_le_sum (s:=s) fun v hv => mul_le_mul_of_nonneg_left (bu v hv) (fn v hv)
    rw [← sum_mul] at h
    exact h.trans (mul_le_of_le_one_left dp.le fm)
  have h (i) (hi : i ∈ s) : p.E (fun w => F (residual G s X i w)) ≤
      (if i ∈ T then (1:ℝ) else 0) + e := by
    refine le_trans (b:=p.E (fun w => (if i ∈ T then (1:ℝ) else 0) + Z w)) ?_
      (by rw [Eadd,Econst hp.norm]; exact add_le_add_right tail _)
    apply p.mono
    intro w _
    by_cases it : i ∈ T
    · unfold F Z; split_ifs <;> norm_num
    rw [ite_eq_right it,zero_add]
    by_cases h : d < noise s f b w
    · unfold Z F; rw [ite_eq_left h]; split <;> norm_num
    have z : (∑ v ∈ s, f v * bit v w) ≤ 2*d := by
      simp only [noise,mul_sub,sum_sub_distrib] at h
      linarith only [cost,h]
    have bound := center_bound qn fn fm hi ((fa i hi).trans atom) (good i hi it) w z
    unfold F Z
    rw [ite_eq_right (not_lt.mpr bound),ite_eq_right h]
  change (select G X p).E F ≤ e+e
  rw [eval_select,div_le_iff₀ ns]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  change N T + N s * e ≤ (e+e)*N s
  linarith only [sz]

/-- Additive form of the weighted clique test. Retaining the total mass
in the first moment allows the threshold to approach q. -/
theorem light_of_links {r l : ℕ} {D T η : ℝ} (qn : 0 ≤ q) (dp' : 0 < d)
    (en : 0 ≤ e) (hp : 0 < η) (atom : δ ≤ η) (ht : 1 ≤ T) (ha : α G s ≤ T)
    (cap : Links G r s D) (hd : 0 ≤ D)
    (small : (4*T)^r * η ≤ d/4*(q+d/2)^l)
    (room : D^(l+1) < (e*N s)^(l+1)*(d/4*(q+d/2)^l)*η^r) :
    Light G s q d δ e := by
  intro f hf hm fa
  let a := s.filter fun i => q*(∑ v ∈ s, f v)+d < ∑ v ∈ link G s i, f v
  let z := q+d/2
  have hz : 0 ≤ z := by unfold z; positivity
  have sub : a ⊆ s := filter_subset _ _
  refine ⟨a,sub,?_,fun i hi h => le_of_not_gt fun b => h (mem_filter.mpr ⟨hi,b⟩)⟩
  have dense (i) (hi : i ∈ a) :
      (∑ v ∈ s, f v)*z+d/2 ≤ ∑ v ∈ link G s i, f v := by
    apply le_trans _ (mem_filter.mp hi).2.le
    unfold z
    linarith only [mul_le_of_le_one_left dp'.le hm]
  by_contra! big
  have na : 0 ≤ N a := by unfold N; positivity
  let y := z*N a
  have yp : 0 ≤ y := by unfold y; positivity
  have one : (∑ v ∈ s, f v)*y + d/2*N a ≤ ∑ v ∈ s, f v * deg G a v := by
    have b := sum_le_sum dense
    simp only [link,sum_filter,sum_const,nsmul_eq_mul] at b
    rw [sum_comm] at b
    apply le_trans (le_trans (by unfold y N; exact le_of_eq (by ring)) b)
    refine sum_le_sum fun v _ => ?_
    rw [deg,mul_sum]
    exact sum_le_sum fun i _ => by rw [asymm v i]; simp [Discard.a,mul_ite]
  have two : (∑ v ∈ s, f v * deg G a v)*y^l ≤
      (∑ v ∈ s, f v)*y^(l+1) + ∑ v ∈ s, f v * deg G a v ^ (l+1) := by
    rw [sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hf v hv)
    rcases le_total (deg G a v) y with b|b
    · apply le_add_of_le_of_nonneg _ (pow_nonneg (dp _) _)
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right b (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yp b _) (dp _)
  have m := CliqueMoment.moment (a:=a) hf (fun v hv => (fa v hv).trans atom) hp ht ha hm r (l+1)
  have u := CliqueMoment.upper hf hm hd r (l+1) (Subset.refl s) sub cap
  have lower : N a ^ (l+1) * (d/4*z^l) ≤ CliqueMoment.count G f (l+1) r s a / η^r := by
    have c := mul_le_mul_of_nonneg_right one (pow_nonneg yp l)
    have eq : ((∑ v ∈ s, f v)*y + d/2*N a)*y^l =
        (∑ v ∈ s, f v)*y^(l+1) + 2*(N a^(l+1)*(d/4*z^l)) := by
      unfold y
      rw [mul_pow,mul_pow]; ring
    rw [eq] at c
    have sm := mul_le_mul_of_nonneg_left small (pow_nonneg na (l+1))
    change N a ^ (l+1) * ((4*T)^r * η) ≤ N a ^ (l+1) * (d/4*z^l) at sm
    linarith only [two,c,m,sm]
  have ns : 0 ≤ N s := by unfold N; positivity
  have cmp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg en ns) big.le (l+1))
    (show 0 ≤ d/4*z^l by positivity)) (pow_nonneg hp.le r)
  exact (not_le.mpr room) (cmp.trans (((le_div_iff₀ (by positivity)).mp lower).trans u))

end Discard.CenteredHits
