module

public import Discard.Links

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical

namespace Discard.Excess

variable {V : Type} (G : SimpleGraph V) (s : Finset V)
set_option maxHeartbeats 1400000

/-- Ordered cliques, counted by the neighborhood of the first vertex. -/
def copies : ℕ → Finset V → ℝ
  | 0, _ => 1
  | r+1, w => ∑ v ∈ w, copies r (link G w v)

lemma insert_gain (r : ℕ) (v : V) (hv : v ∉ s) :
    copies G (r+1) (insert v s) - copies G (r+1) s =
    ((r:ℝ)+1) * copies G r (link G s v) := by
  have self (w : Finset V) : link G (insert v w) v = link G w v := by
    simp [link,filter_insert]
  induction r generalizing s with
  | zero => simp [copies,hv]
  | succ r ih =>
    conv_lhs => rhs; rw [copies]
    rw [copies, sum_insert hv, self, add_sub_assoc, ← sum_sub_distrib]
    have eq (w : V) :
        copies G (r+1) (link G (insert v s) w) - copies G (r+1) (link G s w) =
          if G.Adj v w then ((r:ℝ)+1) * copies G r (link G (link G s v) w) else 0 := by
      by_cases h : G.Adj v w
      · have l : link G (insert v s) w = insert v (link G s w) := by
          simp [link,filter_insert,h.symm]
        have sw : link G (link G s w) v = link G (link G s v) w := by
          ext; simp only [link,mem_filter]; tauto
        rw [ite_eq_left h,l,ih _ (by simp [link,hv]),sw]
      · have l : link G (insert v s) w = link G s w := by
          simp [link,filter_insert,show ¬ G.Adj w v from fun e => h e.symm]
        rw [ite_eq_right h,l,sub_self]
    simp_rw [eq,← sum_filter,← mul_sum]
    rw [copies,Nat.cast_succ]
    unfold link
    ring

theorem trim (r : ℕ) (v : V) (hv : v ∈ s) :
    copies G (r+1) s - copies G (r+1) (s.erase v) =
      ((r:ℝ)+1) * copies G r (link G s v) := by
  have t := insert_gain G (s.erase v) r v (notMem_erase _ _)
  have e : link G (s.erase v) v = link G s v := by ext; simp [link]; grind
  rwa [insert_erase hv,e] at t

lemma triangles : copies G 3 s = T G s := by
  have base (w : Finset V) : copies G 1 w = N w := by simp [copies,N]
  rw [copies,T]
  refine sum_congr rfl fun v _ => ?_
  rw [copies,row]
  simp_rw [base,← dlink,← clink]
  unfold link
  rw [sum_filter]
  exact sum_congr rfl fun w _ => by by_cases h : G.Adj v w <;> simp [a,h]

theorem four_trim (v : V) (hv : v ∈ s) :
    copies G 4 s - copies G 4 (s.erase v) = 4*T G (link G s v) := by
  have h := trim G s 3 v hv
  norm_num [triangles] at h
  exact h

/-- The square correction retains the signed first moment. -/
lemma covariance (b : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, a G i j * co G s i j * (co G s i j-b)) =
    (∑ i ∈ s, ∑ j ∈ s, a G i j * (co G s i j-b)^2) + b*(T G s-b*M G s) := by
  simp only [T,M,deg,row,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Two equally sized disjoint sets. Their internal upper bounds and
the lower bound for their union force a cross-edge lower bound. -/
lemma cross {u : Finset V} {h l : ℝ} (ds : Disjoint s u) (eq : N s = N u)
    (hs : M G s ≤ h * (N s)^2) (hu : M G u ≤ h * (N u)^2)
    (hl : l * (N (s ∪ u))^2 ≤ M G (s ∪ u)) :
    (2*l-h) * N s * N u ≤ ∑ i ∈ u, deg G s i := by
  have n : N (s ∪ u) = N s + N u := by simp [N,card_union_of_disjoint ds]
  have e : M G (s ∪ u) = M G s + M G u + 2 * ∑ i ∈ u, deg G s i := by
    have sw : ∑ i ∈ s, ∑ j ∈ u, a G i j = ∑ i ∈ u, ∑ j ∈ s, a G i j := by
      rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => asymm _ _
    simp only [M,deg,sum_union ds,sum_add_distrib,sw]
    ring
  rw [n,e,eq] at hl
  rw [eq] at hs ⊢
  linarith

/-- If all k-sets are sparse enough and all 2k-sets dense enough,
fewer than k vertices have degree below the displayed threshold. -/
theorem local_tail {k : ℕ} {h l : ℝ} (kp : 0 < k) (nn : 0 ≤ 2*l-h)
    (upper : ∀ w ⊆ s, w.card = k → M G w ≤ h * (N w)^2)
    (lower : ∀ w ⊆ s, w.card = 2*k → l * (N w)^2 ≤ M G w) :
    (s.filter fun i => deg G s i < (2*l-h)*(N s-2*k)).card < k := by
  by_contra! large
  obtain ⟨u,sub,cu⟩ := exists_subset_card_eq large
  have us := sub.trans (filter_subset _ _)
  let a := (2*l-h)*(k:ℝ)
  let bad := (s \ u).filter fun v => deg G u v < a
  have bu : bad.card < k := by
    by_contra! many
    obtain ⟨w,ws,cw⟩ := exists_subset_card_eq many
    have wu : w ⊆ s \ u := ws.trans (filter_subset _ _)
    have wsub : w ⊆ s := wu.trans sdiff_subset
    have dis : Disjoint u w := disjoint_left.mpr fun _ hi hw => (mem_sdiff.mp (wu hw)).2 hi
    have mix := cross G u dis (by simp [N,cu,cw]) (upper u us cu) (upper w wsub cw)
      (lower _ (union_subset us wsub) (by rw [card_union_of_disjoint dis,cu,cw]; omega))
    have b : ∑ v ∈ w, deg G u v < ∑ _ ∈ w, a :=
      sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun v hv => (mem_filter.mp (ws hv)).2
    simp only [sum_const,nsmul_eq_mul,a,cw,N,cu] at mix b
    linarith
  let good := (s \ u) \ bad
  have gs : good ⊆ s := sdiff_subset.trans sdiff_subset
  have c : N s - 2*k ≤ N good := by
    have e : s.card ≤ good.card + 2*k := by
      unfold good
      rw [card_sdiff_of_subset (show bad ⊆ s \ u from filter_subset _ _),
        card_sdiff_of_subset us]
      omega
    have v : (s.card:ℝ) ≤ (good.card:ℝ) + 2*k := by exact_mod_cast e
    unfold N; linarith
  have m : (N s - 2*k)*a ≤ ∑ i ∈ u, deg G s i := by
    have sw : ∑ i ∈ u, deg G s i = ∑ i ∈ s, deg G u i := by
      unfold deg; rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => asymm _ _
    rw [sw]
    apply le_trans (mul_le_mul_of_nonneg_right c (show 0 ≤ a by unfold a; positivity))
    rw [show N good * a = ∑ _ ∈ good, a by simp [N]]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg gs (f:=deg G u) (fun i _ _ => dp i))
    refine sum_le_sum fun i hi => le_of_not_gt fun no => ?_
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,no⟩)
  have b : ∑ i ∈ u, deg G s i < ∑ _ ∈ u, (2*l-h)*(N s-2*k) :=
    sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun i hi => (mem_filter.mp (sub hi)).2
  simp only [sum_const,nsmul_eq_mul,cu] at b
  unfold a at m
  linarith

variable {ι : Type} {w y R F : ι → ℝ} {b B C : ℝ}

/-- Pay the square-root term in a restarted neighborhood using the
four-clique count. The two terms use one and three powers of order. -/
lemma charge {z r : ℝ} (zn : 0 ≤ z) :
    z^2 * (b^5 * r) ≤ b^8 * z + b^2 * (z^3 * r^2) := by
  have k := mul_nonneg zn (sq_nonneg (b^4 - b*z*r))
  linarith only [k,mul_nonneg (show 0 ≤ b^8 by positivity) zn,
    show 0 ≤ b^2 * (z^3*r^2) by positivity]

/-- Arbitrary weights include probabilities times inverse reference
order at trims, or probabilities over the live vertices. -/
theorem restart_sum (I : Finset ι) (wn : ∀ i ∈ I, 0 ≤ w i)
    (yn : ∀ i ∈ I, 0 ≤ y i) (yu : ∀ i ∈ I, y i ≤ 7)
    (local_bound : ∀ i ∈ I, F i ≤ b^8 + b^5 * R i)
    (mass : ∑ i ∈ I, w i * y i ≤ B)
    (books : ∑ i ∈ I, w i * (y i^3 * R i^2) ≤ C * b^6) :
    ∑ i ∈ I, w i * (y i^2 * F i) ≤ (8*B+C)*b^8 := by
  have h (i : ι) (hi : i ∈ I) :
      w i * (y i^2 * F i) ≤ 8*b^8 * (w i * y i) + b^2 * (w i * (y i^3 * R i^2)) := by
    have k := mul_le_mul_of_nonneg_left (local_bound i hi) (sq_nonneg (y i))
    have t := mul_le_mul_of_nonneg_left (yu i hi) (mul_nonneg (yn i hi)
      (show 0 ≤ b^8 by positivity))
    have d : y i^2 * F i ≤ 8*b^8 * y i + b^2 * (y i^3 * R i^2) := by
      linarith only [k,t,charge (b:=b) (r:=R i) (yn i hi)]
    linarith only [mul_le_mul_of_nonneg_left d (wn i hi)]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left mass (show 0 ≤ 8*b^8 by positivity),
    mul_le_mul_of_nonneg_left books (show 0 ≤ b^2 by positivity)]

/-- The edge drift divides by y. Split at y = b^2, using the cubic
pointwise bound below that threshold and the first moment above it. -/
theorem edge_sum (I : Finset ι) (bp : 0 < b) (cn : 0 ≤ C)
    (wn : ∀ i ∈ I, 0 ≤ w i) (yn : ∀ i ∈ I, 0 ≤ y i)
    (fnn : ∀ i ∈ I, 0 ≤ F i)
    (upper : ∀ i ∈ I, F i ≤ C * b^2 * y i^3)
    (mass : ∑ i ∈ I, w i ≤ 1)
    (avg : ∑ i ∈ I, w i * F i ≤ B*b^8) :
    ∑ i ∈ I, w i * (F i/y i) ≤ (B+C)*b^6 := by
  have h (i : ι) (hi : i ∈ I) :
      b^2 * (w i * (F i/y i)) ≤ w i * F i + C*b^8*w i := by
    have u := yn i hi
    have f := fnn i hi
    have p : b^2 * (F i/y i) ≤ F i + C*b^8 := by
      rcases u.eq_or_lt with e|e
      · rw [← e,div_zero,mul_zero]; positivity
      rcases le_total (y i) (b^2) with a|a
      · have r : F i/y i ≤ C*b^2*y i^2 := by
          rw [div_le_iff₀ e]; linarith only [upper i hi]
        have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u a 2)
          (show 0 ≤ C*b^4 by positivity)
        linarith only [f,l,mul_le_mul_of_nonneg_left r (show 0 ≤ b^2 by positivity)]
      · have r := mul_le_mul_of_nonneg_right a (div_nonneg f u)
        rw [mul_div_cancel₀ _ e.ne'] at r
        exact r.trans (le_add_of_nonneg_right (by positivity))
    linarith only [mul_le_mul_of_nonneg_left p (wn i hi)]
  have z := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,← mul_sum] at z
  apply le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
  linarith only [z,avg,mul_le_mul_of_nonneg_left mass (show 0 ≤ C*b^8 by positivity)]

end Discard.Excess
