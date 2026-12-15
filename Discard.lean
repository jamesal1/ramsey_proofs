module

public import Discard.RamseyFive
public import Discard.Factorial
public import Discard.HitFive
public import Discard.AdaptiveProduct
public import Discard.AdaptiveEntropy
public import Discard.SlackBias
public import Discard.CenteredRows
public import Discard.CenteredExceptions
public import Discard.LocalIndependence
public import Discard.LocalTwo

/-! Ramsey upper bounds for fixed and growing clique sizes. The graph-only
formulations below use only Mathlib predicates in their statements. -/

@[expose] public section

open Real

theorem ramsey_four_graph (δ : ℝ) (hδ : 0 < δ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ n : ℕ, (1/2 + δ) * (t : ℝ)^3 / (log t)^2 ≤ n →
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 → ∃ s, G.IsNIndepSet t s := by
  let e := min (δ/200) (1/1000)
  have he : 0 < e := by unfold e; positivity
  have hs : e ≤ 1/1000 := min_le_right _ _
  have hd : 100*e ≤ δ := by linarith [show e ≤ δ/200 from min_le_left _ _]
  refine ⟨⌈exp (max (200/e^5) (1/e))⌉₊,?_⟩
  intro t ht n hn G h4
  obtain ⟨tp,hl,hx,h1⟩ := Discard.threshold he (Nat.ceil_le.mp ht)
  by_contra! hi
  have h := Discard.avoiding_order G he hs (exp_log tp) hl hx h1 h4 hi
  rw [Fintype.card_fin] at h
  exact h.not_ge (le_trans (by gcongr) hn)

theorem ramsey_five_graph (δ : ℝ) (hδ : 0 < δ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ n : ℕ, (1/6 + δ) * (t : ℝ)^4 / (log t)^3 ≤ n →
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 5 → ∃ s, G.IsNIndepSet t s := by
  let e := min (δ/2000) (1/10000)
  have he : 0 < e := by unfold e; positivity
  have hs : e ≤ 1/10000 := min_le_right _ _
  have hd : 1000*e ≤ δ := by linarith [show e ≤ δ/2000 from min_le_left _ _]
  refine ⟨⌈exp (max (200/e^5) (1/e))⌉₊,?_⟩
  intro t ht n hn G h5
  obtain ⟨tp,hl,hx,h1⟩ := Discard.threshold he (Nat.ceil_le.mp ht)
  by_contra! hi
  have h := Discard.Five.avoiding_five (s:=Finset.univ) he hs (exp_log tp) hl hx h1 h5 hi
  rw [Discard.N,Finset.card_univ,Fintype.card_fin] at h
  exact h.not_ge (le_trans (by gcongr) hn)

/-- Graph-only formulation of the fixed-k factorial upper coefficient. -/
theorem ramsey_factorial_graph (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ n : ℕ, (1/((k-2).factorial:ℝ)+δ)*(t:ℝ)^(k-1)/(log t)^(k-2) ≤ n →
      ∀ G : SimpleGraph (Fin n), G.CliqueFree k → ∃ s, G.IsNIndepSet t s := by
  have hf : 0 < ((k-2).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (k-2)
  have hc : 1 < (1/((k-2).factorial:ℝ)+δ)*((k-2).factorial:ℝ) := by
    rw [add_mul,div_mul_cancel₀ _ hf.ne']
    exact lt_add_of_pos_right _ (mul_pos hδ hf)
  obtain ⟨T,hT⟩ := Discard.Factor.factorial_upper (m:=k-2) (by omega) hc
  unfold Discard.Factor.prev at hT
  rw [show k-2+2=k by omega,show k-2+1=k-1 by omega] at hT
  refine ⟨T,?_⟩
  intro t ht n hn G hK
  by_contra! hi
  have H := hT t ht G Finset.univ hK.cliqueFreeOn hi
  rw [Discard.N,Finset.card_univ,Fintype.card_fin] at H
  exact H.not_ge hn

open Finset
open scoped Classical

/-- Graph formulation of the uniform product, including the integer threshold. -/
theorem ramsey_uniform_graph {t m n : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ)) (hm : m^20 ≤ t)
    (hn : (t:ℝ)^(m+1)/((m.factorial:ℝ)*
        ∏ i ∈ range m, (log t-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*log t))) ≤ n)
    (G : SimpleGraph (Fin n)) (hk : G.CliqueFree (m+2)) :
    ∃ I, G.IsNIndepSet t I := by
  by_contra! hi
  have A := Discard.Hit.big_input ht
  have h : Discard.Hit.InRange (log t) m := by
    unfold Discard.Hit.InRange; rw [A.eq]; exact_mod_cast hm
  have b := Discard.Hit.uniform A h G univ hk.cliqueFreeOn hi
  rw [Discard.N,card_univ,Fintype.card_fin,Discard.Hit.size_product] at b
  exact b.not_ge hn

/-- Only adjacent pairs need a codegree bound. There is no clique hypothesis. -/
theorem codegree_independent_set {n : ℕ} (G : SimpleGraph (Fin n)) {d : ℝ}
    (hd : exp (exp 5000) ≤ d)
    (ha : (∑ i : Fin n, ((univ.filter (G.Adj i)).card:ℝ)) ≤ n*d)
    (hs : d*(log d)^11 ≤ n) (hl : (n:ℝ)*log d ≤ exp ((5/3)*log d))
    (hc : ∀ i j, G.Adj i j →
      ((univ.filter fun v => G.Adj i v ∧ G.Adj j v).card:ℝ) ≤ d^2/n) :
    ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧
      (log d-5*log (log d)-1010)*((n:ℝ)/d) ≤ I.card := by
  have dp := (exp_pos _).trans_le hd
  have l := (le_log_iff_exp_le dp).mpr hd
  have big := (le_log_iff_exp_le ((exp_pos _).trans_le l)).mpr l
  have eq : Discard.N (univ : Finset (Fin n)) = n := by simp [Discard.N]
  have deg : Discard.M G univ ≤ Discard.N (univ : Finset (Fin n))*d := by
    rw [eq]; simpa only [Discard.M,Discard.dlink,Discard.link,Discard.N] using ha
  have cap : Discard.Cap G univ (d^2/Discard.N (univ : Finset (Fin n))) := by
    intro i _ j _ he
    rw [eq,Discard.clink,Discard.dlink]
    have e : Discard.link G (Discard.link G univ i) j =
        univ.filter fun v => G.Adj i v ∧ G.Adj j v := by ext; simp [Discard.link]
    rw [e]; exact hc i j he
  have b := Discard.Hit.codegree_independence dp
    ((one_le_exp_iff.mpr (by norm_num)).trans l) big deg (by rwa [eq]) (by rwa [eq]) cap
  obtain ⟨I,_,free,sz⟩ := Discard.realizes G univ
  rw [eq,← sz] at b
  exact ⟨I,fun i hi j hj _ => free i hi j hj,b⟩

/-- The ideal recurrence as a graph theorem with an explicit error in log order. -/
theorem ramsey_ideal_graph {t m n : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (2*((m:ℝ)+102401))^2*(log t)^5*log (log t) ≤ exp (-100)*t)
    (hn : exp (Discard.ideal (log t) m + Discard.idealLoss t m) ≤ n)
    (G : SimpleGraph (Fin n)) (hk : G.CliqueFree (m+2)) :
    ∃ I, G.IsNIndepSet t I := by
  by_contra! hi
  have b := Discard.ideal_bound ht hm G univ hk.cliqueFreeOn hi
  rw [Discard.N,card_univ,Fintype.card_fin] at b
  exact b.not_ge hn

/-- The growing-clique theorem, with the exponential saving. -/
theorem ramsey_half_graph {t m n : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (m:ℝ)^2*(log t)^5*log (log t) ≤ exp (-100)*t)
    (hn : (t:ℝ)^(m+1)/((m.factorial:ℝ)*
        ∏ i ∈ range m, (log t-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*log t))) *
        exp (-(4*max ((m:ℝ)-100*(log t)^2) 0/(5*log t))) ≤ n)
    (G : SimpleGraph (Fin n)) (hk : G.CliqueFree (m+2)) :
    ∃ I, G.IsNIndepSet t I := by
  by_contra! hi
  have A := Discard.Hit.big_input ht
  have h : Discard.Hit.HalfRange (exp (-100)) (log t) m := by
    unfold Discard.Hit.HalfRange; rw [A.eq]; exact hm
  have b := Discard.Hit.transfer_half A (exp_le_one_iff.mpr (by norm_num))
    (Discard.Hit.Info.Half.estimate A) h G univ hk.cliqueFreeOn hi
  rw [Discard.N,card_univ,Fintype.card_fin,Discard.Hit.reduced,Discard.Hit.size_product] at b
  exact b.not_ge hn

/-- The wider product as an independent-set theorem on an arbitrary
graph of order at least the unrounded product. -/
theorem ramsey_cubic_graph {t m n : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (m:ℝ)^3*(log t)^4 ≤ t)
    (hn : (t:ℝ)^(m+1)/((m.factorial:ℝ)*
        ∏ i ∈ range m, (log t-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*log t))) ≤ n)
    (G : SimpleGraph (Fin n)) (hk : G.CliqueFree (m+2)) :
    ∃ I, G.IsNIndepSet t I := by
  by_contra! hi
  have A := Discard.Hit.big_input ht
  have h : Discard.Hit.Wide (log t) m := by
    unfold Discard.Hit.Wide; rw [A.eq]; exact hm
  have b := Discard.Hit.wide_uniform A h G univ hk.cliqueFreeOn hi
  rw [Discard.N,card_univ,Fintype.card_fin,Discard.Hit.size_product] at b
  exact b.not_ge hn

/-- The wider product as an independent-set theorem on an arbitrary
graph of order at least the unrounded product. -/
theorem ramsey_wide_graph {t m n : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (m:ℝ)^5*(log t)^6 ≤ t)
    (hn : (t:ℝ)^(m+1)/((m.factorial:ℝ)*
        ∏ i ∈ range m, (log t-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*log t))) ≤ n)
    (G : SimpleGraph (Fin n)) (hk : G.CliqueFree (m+2)) :
    ∃ I, G.IsNIndepSet t I := by
  exact ramsey_cubic_graph ht (Discard.cubic_of_wide ht hm) hn G hk

/-- A uniform local independence theorem, stated using only adjacency,
finite sets and independent sets. The triangle sum counts all six orders.
The root set R induces exactly one edge. There is no upper bound on n. -/
theorem local_independent_set {δ σ η ε : ℝ} (dp : 0 < δ) (lp : 0 < σ)
    (hl : σ < 1) (hle : σ ≤ η) (ep : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ U : ℝ in Filter.atTop, ∀ n j : ℕ,
    (j:ℝ)*log (log U)/log U ≤ c → ∀ G : SimpleGraph (Fin n),
    (∑ i : Fin n, ((univ.filter (G.Adj i)).card:ℝ)) ≤ n*U →
    (∑ i : Fin n, ∑ b : Fin n, if G.Adj i b then
      ((univ.filter fun z => G.Adj i z ∧ G.Adj b z).card:ℝ) else 0) ≤ n*U^((2:ℝ)-η) →
    (∀ a b, G.Adj a b →
      ((univ.filter fun z => G.Adj a z ∧ G.Adj b z).card:ℝ) ≤ U^((1:ℝ)-δ)) →
    (∀ R : Finset (Fin n), R.card = j+2 →
      (∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧
        ∀ a ∈ R, ∀ b ∈ R, G.Adj a b → (a=x ∧ b=y) ∨ (a=y ∧ b=x)) →
      ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
        (∀ z ∈ I, ∀ a ∈ R, G.Adj a z) → (I.card:ℝ) ≤ U^σ) →
    ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧
      (1-ε)*log U*((n:ℝ)/U) ≤ I.card := by
  obtain ⟨c,cp,h⟩ := Discard.Hit.local_uniform dp lp hl hle ep
  refine ⟨c,cp,?_⟩
  filter_upwards [h] with U bound
  intro n j hj G hd ht hc root
  have eq : Discard.N (univ : Finset (Fin n)) = n := by simp [Discard.N]
  have co (a b : Fin n) : Discard.co G univ a b =
      ((univ.filter fun z => G.Adj a z ∧ G.Adj b z).card:ℝ) := by
    rw [Discard.clink,Discard.dlink,Discard.N]
    congr 2
    ext; simp [Discard.link]
  have deg : Discard.M G univ ≤ Discard.N (univ : Finset (Fin n))*U := by
    rw [eq]; simpa only [Discard.M,Discard.dlink,Discard.link,Discard.N] using hd
  have tri : Discard.T G univ ≤ Discard.N (univ : Finset (Fin n))*U^((2:ℝ)-η) := by
    rw [eq]; simpa only [Discard.T,Discard.row,co,Discard.a,ite_mul,one_mul,zero_mul] using ht
  have cap : Discard.Cap G univ (U^((1:ℝ)-δ)) := by
    intro a _ b _ e; rw [co]; exact hc a b e
  have test : Discard.Hit.LocalCap G univ j (U^σ) := by
    intro R _ size one
    let W := univ.filter fun z => ∀ a ∈ R, G.Adj a z
    apply le_trans (Discard.monoA (s:=W) (by intro z hz; simpa only [W, mem_filter] using hz))
    obtain ⟨I,sub,free,sz⟩ := Discard.realizes G W
    rw [← sz]
    exact root R size one I (fun i hi b hb _ => free i hi b hb)
      (fun _ hz => (mem_filter.mp (sub hz)).2)
  have result := bound j hj G univ deg tri cap test
  obtain ⟨I,_,free,sz⟩ := Discard.realizes G univ
  rw [eq,← sz] at result
  exact ⟨I,fun i hi b hb _ => free i hi b hb,result⟩

#print axioms Discard.Hit.Local.estimate_local
#print axioms Discard.Hit.local_two
#print axioms Discard.Hit.local_sharp
#print axioms Discard.Hit.local_correction
#print axioms Discard.Hit.local_finite
#print axioms Discard.Hit.local_uniform
#print axioms Discard.Hit.local_fixed
#print axioms Discard.Hit.local_independence
#print axioms local_independent_set

#print axioms Discard.Hit.CliqueMoment.few
#print axioms Discard.Hit.Info.drift
#print axioms Discard.Hit.Info.Data.run
#print axioms Discard.Hit.Info.Half.estimate
#print axioms Discard.ramsey_half
#print axioms Discard.ramsey_half_eventually
#print axioms ramsey_half_graph
#print axioms Discard.Hit.Info.Half.ideal_window
#print axioms Discard.ramsey_ideal
#print axioms Discard.ramsey_ideal_eventually
#print axioms Discard.ramsey_ideal_polynomial
#print axioms Discard.ramsey_ideal_all_orders
#print axioms ramsey_ideal_graph
#print axioms Discard.Excess.trim
#print axioms Discard.Excess.four_trim
#print axioms Discard.Excess.local_tail
#print axioms Discard.Excess.covariance
#print axioms Discard.Excess.restart_sum
#print axioms Discard.Excess.edge_sum
#print axioms Discard.Excess.edge_copies
#print axioms Discard.Excess.edge_variance
#print axioms Discard.Excess.pair_split
#print axioms Discard.Excess.two_thirds
#print axioms Discard.Excess.exponent_formula
#print axioms Discard.Excess.five_cutoff
#print axioms Discard.Excess.cutoff_limit
#print axioms Discard.Hit.Adaptive.entropy_drift
#print axioms Discard.Hit.Adaptive.independence
#print axioms Discard.ramsey_adaptive
#print axioms Discard.Hit.Adaptive.product
#print axioms Discard.Hit.Adaptive.five

#print axioms Discard.Hit.pair_moment
#print axioms Discard.ramsey_cubic_saving
#print axioms Discard.ramsey_cubic
#print axioms Discard.ramsey_cubic_eventually
#print axioms ramsey_cubic_graph
#print axioms Discard.Hit.wide_estimate
#print axioms Discard.ramsey_wide
#print axioms Discard.ramsey_wide_eventually
#print axioms ramsey_wide_graph

#print axioms Discard.ramsey_four
#print axioms ramsey_four_graph

#print axioms Discard.ramsey_five
#print axioms ramsey_five_graph

#print axioms Discard.ramsey_factorial
#print axioms ramsey_factorial_graph

#print axioms Discard.Hit.second_moment
#print axioms Discard.Hit.moment_square
#print axioms Discard.Hit.many_hit_local
#print axioms Discard.Hit.many_hit
#print axioms Discard.Hit.many_hit_root
#print axioms Discard.Hit.neighborhood_hits
#print axioms Discard.Hit.second_moment_many
#print axioms Discard.Hit.hit_drift_many
#print axioms Discard.Hit.hit_risk
#print axioms Discard.Hit.independence
#print axioms Discard.Hit.codegree_independence
#print axioms codegree_independent_set
#print axioms Discard.ramsey_uniform
#print axioms ramsey_uniform_graph
#print axioms Discard.ramsey_growing
#print axioms Discard.ramsey_five_quantitative
#print axioms Discard.CenteredHits.signed_drift
#print axioms Discard.CenteredHits.Setup.rare_crossing
#print axioms Discard.CenteredHits.Setup.prepare
#print axioms Discard.CenteredHits.polynomial_of_hierarchy
