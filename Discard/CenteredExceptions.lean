module

public import Discard.CenteredTrial

/-! Passing from a weighted link test and a lower density estimate to
few forced deletions, with explicit expected remaining order. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Discard.CenteredHits
set_option maxHeartbeats 2000000
variable {V : Type} {G : SimpleGraph V} {s w : Finset V} {q d δ e : ℝ} {k : ℕ}

lemma Light.density (test : Light G s q d δ e) (qn : 0 ≤ q) (dn : 0 ≤ d)
    (sub : w ⊆ s) (wp : 0 < N w) (atom : 1/N w ≤ δ)
    (few : e*N s ≤ d*N w) : M G w ≤ (q+2*d)*(N w)^2 := by
  let f := fun v => if v ∈ w then 1/N w else 0
  have fn (v) (_ : v ∈ s) : 0 ≤ f v := by unfold f; split <;> positivity
  have fm : ∑ v ∈ s, f v = 1 := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul]
    change N w * (1/N w) = 1
    field_simp
  obtain ⟨T,ts,sz,good⟩ := test f fn fm.le (fun v _ => by
    unfold f; split; exact atom; exact (by positivity : 0 ≤ 1/N w).trans atom)
  have high (v) (hv : v ∈ w) (vt : v ∉ T) : deg G w v ≤ (q+d)*N w := by
    have h := good v (sub hv) vt
    have eq : (link G s v).filter (fun i => i ∈ w) = link G w v := by
      ext i
      simp only [link,mem_filter]
      exact ⟨fun e => ⟨e.2,e.1.2⟩,fun e => ⟨⟨sub e.1,e.2⟩,e.1⟩⟩
    rw [fm,mul_one] at h
    unfold f at h
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ wp] at h
    rw [dlink]
    exact h
  have h := sum_le_sum (s:=w) fun v hv =>
    show deg G w v ≤ (q+d)*N w + (if v ∈ T then N w else 0) by
      split
      · exact (d_le v).trans (le_add_of_nonneg_left (by positivity))
      · next vt => simpa using high v hv vt
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have a : N (w ∩ T) ≤ d*N w :=
    (show N (w ∩ T) ≤ N T from Nat.cast_le.mpr (card_le_card inter_subset_right)).trans
      (sz.trans few)
  change M G w ≤ N w*((q+d)*N w) + N (w ∩ T)*N w at h
  linarith only [h,mul_le_mul_of_nonneg_right a wp.le]

/-- All but fewer than k vertices pass the test at accuracy 5d. -/
theorem few_low (test : Light G s q d δ e) (dn : 0 ≤ d) (gap : 4*d ≤ q)
    (kp : 0 < k) (atom : 1/(k:ℝ) ≤ δ)
    (few : e*N s ≤ d*k) (tiny : 2*k*q ≤ d*N s)
    (lower : ∀ w ⊆ s, w.card = 2*k → (q-d)*(N w)^2 ≤ M G w) :
    (s.filter fun i => 1+deg G s i < (q-5*d)*N s).card < k := by
  have upper (w) (sub : w ⊆ s) (c : w.card = k) : M G w ≤ (q+2*d)*(N w)^2 :=
    test.density (by linarith) dn sub (by unfold N; rw [c]; positivity)
      (by simpa [N,c] using atom) (by simpa [N,c] using few)
  have h := Excess.local_tail G s kp (by linarith : 0 ≤ 2*(q-d)-(q+2*d)) upper lower
  apply lt_of_le_of_lt (card_le_card ?_) h
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨a,by linarith only [b,tiny,mul_nonneg (Nat.cast_nonneg k) dn]⟩

variable {W : Scale} {j r : ℕ} {F : Finset (Finset V)} {U : Setup G s r F W}

theorem Setup.prepare (sub : w ⊆ s) (live : j < W.K) (ok : U.safe j w)
    (active : 1000*W.s^2*W.L ≤ W.H-j*W.q)
    (large : 4*U.b*exp (-(j*W.q)) ≤ N w*W.threshold^r*exp (-(20*W.L)))
    (indep : α G w ≤ exp W.L) (trim : ∀ v ∈ w, 1+deg G w v ≤ W.q*N w)
    (test : Light G w W.q d δ e) (dn : 0 ≤ d) (gap : 4*d ≤ W.q)
    (tol : 10*d ≤ W.excess) (kp : 0 < k) (atom : 1/(k:ℝ) ≤ δ)
    (few : e*N w ≤ d*k) (tiny : 2*k*W.q ≤ d*N w)
    (lower : ∀ a ⊆ w, a.card = 2*k → (W.q-d)*(N a)^2 ≤ M G a) :
    ∃ X ⊆ w, X.card < k ∧ U.Ready j w X ∧
      ∃ p : Law w, Flags p (flagRate G w X W.q) ∧
        (1-W.q)*(N w-k) ≤ (select G X p).E N := by
  let X := w.filter fun i => 1+deg G w i < (W.q-5*d)*N w
  have cut : X ⊆ w := filter_subset _ _
  have bound : X.card < k := few_low test dn gap kp atom few tiny lower
  have reg (v) (hv : v ∈ w) (vx : v ∉ X) :
      (W.q-W.excess/2)*N w ≤ 1+deg G w v := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [tol] : W.q-W.excess/2 ≤ W.q-5*d) (by unfold N; positivity))
    exact le_of_not_gt fun h => vx (mem_filter.mpr ⟨hv,h⟩)
  have h : U.Ready j w X := ⟨sub,live,ok,active,large,indep,trim,reg⟩
  obtain ⟨p,hp⟩ := h.flags
  refine ⟨X,cut,bound,h,p,hp,?_⟩
  rw [order_select h.step.ns W.rates.1 trim hp]
  apply mul_le_mul_of_nonneg_left _ (by linarith [W.rates.1])
  unfold N
  rw [card_sdiff_of_subset cut,Nat.cast_sub (card_le_card cut)]
  exact sub_le_sub_left (Nat.cast_le.mpr bound.le) _

/-- Supply the density test from a separate active rank. Its allowed
proportion of heavy centers can be much smaller than the alarm budget. -/
theorem Scale.light (q : exp (-W.L) ≤ W.q) (size : W.s ≤ exp W.L)
    (hr : (r:ℝ) ≤ W.s) (ep : 0 < e) (np : 0 < N w) (indep : α G w ≤ exp W.L)
    {D : ℝ} (dn : 0 ≤ D) (cap : Hit.Links G r w D)
    (room : D ≤ (e*N w)*(W.threshold^r*exp (-(13*W.L)))) :
    Light G w W.q W.excess W.atom e :=
  light_of_links W.qp.le W.dp ep.le ((exp_pos _).trans_le (W.atom_le q)) (W.atom_le q)
    (one_le_exp_iff.mpr W.lp.le) indep cap dn (W.small q size hr (exp_pos _).le le_rfl)
    (W.moment_room q size ep hr np dn room)

end Discard.CenteredHits
