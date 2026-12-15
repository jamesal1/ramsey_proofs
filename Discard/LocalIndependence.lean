module

public import Discard.LocalBound

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 1600000

variable {V : Type} {G : SimpleGraph V} {s u w : Finset V}

open Filter Topology

variable {U δ η σ ε : ℝ} {j k : ℕ}

/-- A power-law specialization with a freely chosen number k of hits.
Only j isolated roots are required in the test, and k can exceed j. -/
theorem local_sharp (hu : exp (exp 5000) ≤ U)
    (hle : σ ≤ η) (jk : j ≤ k) (hk : 2 ≤ k)
    (cover : σ*log U + 20*k*log (log U) ≤ k*(min δ σ*log U))
    (small : 100*k*log (log U) ≤ min (min δ σ) (1-σ) * log U)
    (hd : M G s ≤ N s*U) (ht : T G s ≤ N s*U^((2:ℝ)-η))
    (hc : Cap G s (U^((1:ℝ)-δ))) (roots : LocalCap G s j (U^σ)) :
    (log U-((k:ℝ)+2)*log (log U)-k*(log k+11)-1003)*(N s/U) ≤ α G s := by
  have up := (exp_pos _).trans_le hu
  have a := (le_log_iff_exp_le up).mpr hu
  have yp := (exp_pos _).trans_le a
  have hY := (one_le_exp_iff.mpr (by norm_num)).trans a
  have big := (le_log_iff_exp_le yp).mpr a
  have lo := small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) yp.le)
  have hi := small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) yp.le)
  have div := mul_le_mul_of_nonneg_right (min_le_right δ σ) yp.le
  rw [← exp_log up] -- restore logarithmic coordinates in the conclusion
  rw [log_exp]
  refine Local.estimate_local hY big hk div lo (by linarith) cover ?_ ?_ ?_ ?_
  · rw [mul_comm σ,exp_mul,exp_log up]; exact roots.more jk
  · rwa [exp_log up]
  · apply ht.trans
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ N s by unfold N; positivity)
    rw [rpow_def_of_pos up,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hle yp.le]
  · intro x hx y hy e
    apply (hc x hx y hy e).trans
    rw [rpow_def_of_pos up,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (min_le_left δ σ) yp.le]

/-- A simpler bound for a sufficiently large number of hits. -/
theorem local_finite (hu : exp (exp 5000) ≤ U)
    (hle : σ ≤ η) (hl : σ < 1) (jk : j ≤ k) (hk : 2 ≤ k)
    (cover : 2 ≤ (k:ℝ) * min δ σ)
    (small : 100*k*log (log U) ≤ min (min δ σ) (1-σ) * log U)
    (hd : M G s ≤ N s*U) (ht : T G s ≤ N s*U^((2:ℝ)-η))
    (hc : Cap G s (U^((1:ℝ)-δ))) (roots : LocalCap G s j (U^σ)) :
    (log U-6*k*log (log U))*(N s/U) ≤ α G s := by
  have up := (exp_pos _).trans_le hu
  have a := (le_log_iff_exp_le up).mpr hu
  have yp := (exp_pos _).trans_le a
  have hY := (one_le_exp_iff.mpr (by norm_num)).trans a
  have big := (le_log_iff_exp_le yp).mpr a
  have hi := small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) yp.le)
  have lo := small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) yp.le)
  have cut := lo.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) yp.le)
  have kr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have room : σ*log U + 20*k*log (log U) ≤ k*(min δ σ*log U) := by
    linarith only [mul_le_mul_of_nonneg_right cover yp.le,hi,
      mul_le_mul_of_nonneg_right hl.le yp.le,yp]
  apply le_trans _ (local_sharp hu hle jk hk room small hd ht hc roots)
  apply mul_le_mul_of_nonneg_right _ (by unfold N; positivity)
  have kl := mul_le_mul_of_nonneg_left big kp.le
  have kh : (k:ℝ) ≤ log U := by linarith
  linarith [mul_le_mul_of_nonneg_left (log_le_log kp kh) kp.le,
    mul_le_mul_of_nonneg_right kr (show 0 ≤ log (log U) by linarith)]

/-- Uniform logarithmic correction under the original strict exponent
condition. The least eligible integer gives a uniform positive gap. -/
theorem local_correction (dp : 0 < δ) (lp : 0 < σ) (hl : σ < 1) (hle : σ ≤ η) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : ℝ, exp (exp 5000) ≤ U → ∀ j : ℕ, 2 ≤ j →
      σ < j*δ → (j:ℝ)*log (log U)/log U ≤ c →
      ∀ {V : Type} (G : SimpleGraph V) (s : Finset V),
      M G s ≤ N s*U → T G s ≤ N s*U^((2:ℝ)-η) →
      Cap G s (U^((1:ℝ)-δ)) → LocalCap G s j (U^σ) →
      (log U-((j:ℝ)+2)*log (log U)-j*(log j+11)-1003)*(N s/U) ≤ α G s := by
  let z := min δ σ
  have zp : 0 < z := lt_min dp lp
  have ex : ∃ k : ℕ, σ < k*z := by
    obtain ⟨k,hk⟩ := exists_nat_gt (σ/z)
    exact ⟨k,(div_lt_iff₀ zp).mp hk⟩
  let gap := (Nat.find ex:ℝ)*z-σ
  have pos : 0 < gap := sub_pos.mpr (Nat.find_spec ex)
  let b := min (min z (1-σ)) gap
  have bn : 0 < b := lt_min (lt_min zp (by linarith)) pos
  refine ⟨b/100,by positivity,?_⟩
  intro U hu j hj cover small V G s hd ht hc roots
  have up := (exp_pos _).trans_le hu
  have yp := (exp_pos _).trans_le ((le_log_iff_exp_le up).mpr hu)
  have jr : (2:ℝ) ≤ j := by exact_mod_cast hj
  have step : σ < (j:ℝ)*z := by
    unfold z
    rcases le_total δ σ with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]; nlinarith
  have mn : (Nat.find ex:ℝ) ≤ (j:ℝ) := Nat.cast_le.mpr (Nat.find_min' ex step)
  have budget := (div_le_iff₀ yp).mp small
  refine local_sharp hu hle le_rfl hj ?_ ?_ hd ht hc roots
  · have bill : b ≤ (j:ℝ)*z-σ :=
      (min_le_right _ gap).trans (sub_le_sub (mul_le_mul_of_nonneg_right mn zp.le) le_rfl)
    change _ ≤ (j:ℝ)*(z*log U)
    linarith only [budget,mul_le_mul_of_nonneg_right bill yp.le,mul_pos bn yp]
  · linarith only [budget,mul_le_mul_of_nonneg_right
      (show b ≤ min (min δ σ) (1-σ) from min_le_left _ _) yp.le]

/-- For a fixed positive c, any fixed number of hits eventually fits
in the budget c log U / log log U. -/
lemma fixed_budget (k : ℕ) {c : ℝ} (hp : 0 < c) :
    ∀ᶠ U : ℝ in atTop, (k:ℝ)*log (log U)/log U ≤ c := by
  filter_upwards [eventually_ge_atTop (exp (exp (4*k/c)))] with U h
  have up := (exp_pos _).trans_le h
  have z := (le_log_iff_exp_le up).mpr h
  have yp := (exp_pos _).trans_le z
  have u := (le_log_iff_exp_le yp).mpr z
  have v := (div_le_iff₀ hp).mp u
  have nn : 0 ≤ log (log U) := le_trans (by positivity) u
  have sq : log (log U)^2 ≤ 4*log U := by
    have q := pow_le_pow_left₀ (show 0 ≤ log (log U)/2+1 by positivity)
      (add_one_le_exp (log (log U)/2)) 2
    rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(log (log U)/2)=log (log U) by
      push_cast; ring,exp_log yp] at q
    nlinarith only [q,nn]
  rw [div_le_iff₀ yp]
  linarith only [mul_le_mul_of_nonneg_right v nn,mul_le_mul_of_nonneg_right sq hp.le]

/-- Local independence theorem. Uniform in the order of the graph and
in all root counts j up to a small constant times log U / log log U. -/
theorem local_uniform (dp : 0 < δ) (lp : 0 < σ) (hl : σ < 1) (hle : σ ≤ η)
    (ep : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ U : ℝ in atTop, ∀ j : ℕ, (j:ℝ)*log (log U)/log U ≤ c →
      ∀ {V : Type} (G : SimpleGraph V) (s : Finset V),
      M G s ≤ N s*U → T G s ≤ N s*U^((2:ℝ)-η) →
      Cap G s (U^((1:ℝ)-δ)) → LocalCap G s j (U^σ) →
      (1-ε)*log U*(N s/U) ≤ α G s := by
  let z := min δ σ
  have zp : 0 < z := lt_min dp lp
  let c := min (min z (1-σ)) ε / 100
  have cp : 0 < c := div_pos (lt_min (lt_min zp (by linarith)) ep) (by norm_num)
  obtain ⟨b,hb⟩ := exists_nat_gt (max (2:ℝ) (2/z))
  have b2 : 2 ≤ b := by exact_mod_cast ((le_max_left _ _).trans hb.le : (2:ℝ) ≤ b)
  refine ⟨c,cp,?_⟩
  filter_upwards [fixed_budget b cp,eventually_ge_atTop (exp (exp 5000))] with U hb' hu
  intro j hj V G s hd ht hc roots
  let k := max j b
  have up := (exp_pos _).trans_le hu
  have yp := (exp_pos _).trans_le ((le_log_iff_exp_le up).mpr hu)
  have cost : (k:ℝ)*log (log U)/log U ≤ c := by
    rcases le_total j b with h|h
    · simpa [k,max_eq_right h] using hb'
    · simpa [k,max_eq_left h] using hj
  have room := (div_le_iff₀ yp).mp cost
  unfold c at room
  have cover : 2 ≤ (k:ℝ)*z := (div_le_iff₀ zp).mp
    (((le_max_right _ _).trans hb.le).trans (Nat.cast_le.mpr (le_max_right j b)))
  have small : 100*k*log (log U) ≤ min z (1-σ) * log U := by
    linarith only [room,mul_le_mul_of_nonneg_right (min_le_left (min z (1-σ)) ε) yp.le]
  apply le_trans _ (local_finite hu hle hl (le_max_left j b) (b2.trans (le_max_right j b))
    cover small hd ht hc roots)
  apply mul_le_mul_of_nonneg_right _ (by unfold N; positivity)
  linarith only [room,mul_le_mul_of_nonneg_right (min_le_right (min z (1-σ)) ε) yp.le,
    mul_pos ep yp]

/-- Any subcritical growth function, including a constant number of roots. -/
theorem local_independence (dp : 0 < δ) (lp : 0 < σ) (hl : σ < 1) (hle : σ ≤ η)
    (count : ℝ → ℕ)
    (slow : Tendsto (fun U => (count U:ℝ)*log (log U)/log U) atTop (𝓝 0))
    (ep : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ {V : Type} (G : SimpleGraph V) (s : Finset V),
      M G s ≤ N s*U → T G s ≤ N s*U^((2:ℝ)-η) →
      Cap G s (U^((1:ℝ)-δ)) → LocalCap G s (count U) (U^σ) →
      (1-ε)*log U*(N s/U) ≤ α G s := by
  obtain ⟨c,cp,f⟩ := local_uniform dp lp hl hle ep
  filter_upwards [f,(tendsto_order.mp slow).2 _ cp] with U h r
  intro V G s
  exact h (count U) r.le G s

/-- The fixed-root specialization requires no inequality between jδ and σ. -/
theorem local_fixed (dp : 0 < δ) (lp : 0 < σ) (hl : σ < 1) (hle : σ ≤ η)
    (j : ℕ) (ep : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ {V : Type} (G : SimpleGraph V) (s : Finset V),
      M G s ≤ N s*U → T G s ≤ N s*U^((2:ℝ)-η) →
      Cap G s (U^((1:ℝ)-δ)) → LocalCap G s j (U^σ) →
      (1-ε)*log U*(N s/U) ≤ α G s := by
  obtain ⟨c,cp,f⟩ := local_uniform dp lp hl hle ep
  filter_upwards [f,fixed_budget j cp] with U h r
  intro V G s
  exact h j r G s

end Discard.Hit
