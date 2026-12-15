module

public import Discard.HalfRows

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

namespace CliqueMoment

variable {f : V → ℝ} {a w : Finset V} {T D δ : ℝ}

/-- Sum over ordered cliques of page weights times the number of ordered
center tuples in their common neighborhood. Centers may repeat. -/
def count (G : SimpleGraph V) (f : V → ℝ) (l : ℕ) :
    ℕ → Finset V → Finset V → ℝ
  | 0, _, a => N a ^ l
  | r+1, w, a => ∑ v ∈ w, f v * count G f l r (link G w v) (link G a v)

lemma nonneg (hf : ∀ v ∈ w, 0 ≤ f v) (r l : ℕ) :
    0 ≤ count G f l r w a := by
  induction r generalizing w a with
  | zero => rw [count]; unfold N; positivity
  | succ r ih =>
    rw [count]
    exact sum_nonneg fun v hv => mul_nonneg (hf v hv)
      (ih (fun u hu => hf u (mem_filter.mp hu).1))

lemma upper (hf : ∀ v ∈ w, 0 ≤ f v) (hm : ∑ v ∈ w, f v ≤ 1)
    (hd : 0 ≤ D) (r l : ℕ) (sub : w ⊆ s) (centers : a ⊆ s) (cap : Links G r s D) :
    count G f l r w a ≤ D^l := by
  induction r generalizing w a s with
  | zero =>
    rw [count]; rw [Links] at cap
    exact pow_le_pow_left₀ (by unfold N; positivity) ((show N a ≤ N s from Nat.cast_le.mpr (card_le_card centers)).trans cap) _
  | succ r ih =>
    rw [count]
    rw [Links] at cap
    apply le_trans _ (mul_le_of_le_one_left (pow_nonneg hd l) hm)
    rw [sum_mul]
    refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (ih
      (fun u hu => hf u (mem_filter.mp hu).1) ?_ ?_ ?_ (cap v (sub hv))) (hf v hv)
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u hu _ => hf u hu)).trans hm
    · exact filter_subset_filter _ sub
    · exact filter_subset_filter _ centers

/-- All low-weight open neighborhoods can be covered by the closed
neighborhoods of an independent set. -/
lemma cover (hf : ∀ v ∈ w, 0 ≤ f v) (hd : 0 ≤ D)
    (h : ∀ v ∈ w, f v + ∑ u ∈ link G w v, f u ≤ D) :
    (∑ v ∈ w, f v) ≤ α G w * D := by
  induction w using Finset.strongInductionOn with
  | _ w ih =>
    rcases w.eq_empty_or_nonempty with rfl|hw
    · rw [sum_empty]; exact mul_nonneg (apos _ _) hd
    obtain ⟨v,hv⟩ := hw
    have sub : drop G w v ⊆ w := filter_subset _ _
    have lt : drop G w v ⊂ w := ⟨sub,fun b => by simpa [drop] using b hv⟩
    have prev := ih _ lt (fun u hu => hf u (sub hu)) (fun u hu =>
      le_trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ sub) (fun j hj _ => hf j (mem_filter.mp hj).1))) (h u (sub hu)))
    have eq : w \ drop G w v = insert v (link G w v) := by
      ext u
      by_cases e : v = u
      · subst u; simp [drop,hv]
      simp [drop,link,e,Ne.symm e]; tauto
    have b := sum_sdiff (f:=f) sub
    rw [eq,sum_insert (by simp [link])] at b
    linarith only [b,prev,h v hv,mul_le_mul_of_nonneg_right (takeA (G:=G) hv) hd]

lemma lower (hf : ∀ v ∈ w, 0 ≤ f v) (atom : ∀ v ∈ w, f v ≤ δ)
    (hp : 0 < δ) (ht : 1 ≤ T) (ha : α G w ≤ T) (hm : ∑ v ∈ w, f v ≤ 1) (r : ℕ) :
    (∑ v ∈ w, f v) ≤ (4*T)^r * δ + count G f 0 r w a / δ^r := by
  induction r generalizing w a with
  | zero => simp [count]; linarith
  | succ r ih =>
    let C := fun v => count G f 0 r (link G w v) (link G a v)
    let b := w.filter fun v => C v ≤ δ^(r+1)
    have sub : b ⊆ w := filter_subset _ _
    have tp : 1 ≤ (4*T)^r := one_le_pow₀ (by linarith)
    have g : δ ≤ (4*T)^r*δ := le_mul_of_one_le_left hp.le tp
    have low (v : V) (hv : v ∈ b) :
        f v + ∑ u ∈ link G b v, f u ≤ 4*((4*T)^r*δ) := by
      have su : link G w v ⊆ w := filter_subset _ _
      have f' := fun u hu => hf u (su hu)
      have z := ih (a:=link G a v) f' (fun u hu => atom u (su hu))
        ((monoA su).trans ha) ((sum_le_sum_of_subset_of_nonneg su (fun u hu _ => hf u hu)).trans hm)
      have cl : C v / δ^r ≤ δ := by
        rw [div_le_iff₀ (by positivity),← pow_succ']
        exact (mem_filter.mp hv).2
      have bb : (∑ u ∈ link G b v, f u) ≤ ∑ u ∈ link G w v, f u :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub) (fun u hu _ => f' u hu)
      unfold C at cl
      linarith only [g,bb,z,cl,atom v (sub hv),hp]
    have c := (cover (fun v hv => hf v (sub hv)) (by positivity) low).trans
      (mul_le_mul_of_nonneg_right ((monoA sub).trans ha) (by positivity))
    have high : (∑ v ∈ w \ b, f v) ≤ count G f 0 (r+1) w a / δ^(r+1) := by
      rw [le_div_iff₀ (by positivity),sum_mul,count]
      have pos (v : V) (hv : v ∈ w) : 0 ≤ f v*C v :=
        mul_nonneg (hf v hv) (nonneg (fun u hu => hf u (mem_filter.mp hu).1) _ _)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset : w \ b ⊆ w) (fun v hv _ => pos v hv))
      refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hf v (mem_sdiff.mp hv).1)
      exact le_of_not_ge fun e => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,e⟩)
    rw [pow_succ (4*T)]
    linarith only [high,c,sum_sdiff (f:=f) sub]

lemma exchange (G : SimpleGraph V) (f : V → ℝ) (l r : ℕ) (w a : Finset V) :
    count G f (l+1) r w a = ∑ i ∈ a, count G f l r (link G w i) a := by
  induction r generalizing w a with
  | zero => simp [count,N,pow_succ']
  | succ r ih =>
    simp only [count,ih,link,sum_filter,mul_sum]
    rw [sum_comm (s:=a)]
    refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
    rw [G.adj_comm (u:=v) (v:=i),filter_filter,filter_filter]
    simp [and_comm]

lemma moment (hf : ∀ v ∈ w, 0 ≤ f v) (atom : ∀ v ∈ w, f v ≤ δ)
    (hp : 0 < δ) (ht : 1 ≤ T) (ha : α G w ≤ T) (hm : ∑ v ∈ w, f v ≤ 1)
    (r l : ℕ) :
    (∑ v ∈ w, f v * deg G a v ^ l) ≤
    N a ^ l * ((4*T)^r * δ) + count G f l r w a / δ^r := by
  induction l generalizing w with
  | zero => simpa using lower (a:=a) hf atom hp ht ha hm r
  | succ l ih =>
    have b := sum_le_sum (s:=a) fun i _ => ih (w:=link G w i)
      (fun v hv => hf v (mem_filter.mp hv).1) (fun v hv => atom v (mem_filter.mp hv).1)
      ((monoA (filter_subset _ _)).trans ha)
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v hv _ => hf v hv)).trans hm)
    simp only [div_eq_mul_inv, sum_add_distrib, ← sum_mul] at b ⊢
    rw [← exchange,sum_const,nsmul_eq_mul,← mul_assoc,
      ← N,← pow_succ',mul_assoc (N a ^ (l+1))] at b
    refine le_trans (le_of_eq ?_) b
    simp only [link,sum_filter]
    rw [sum_comm (s:=a)]
    refine sum_congr rfl fun v _ => ?_
    rw [pow_succ,← mul_assoc,deg,mul_sum]
    exact sum_congr rfl fun i _ => by rw [asymm v i]; simp [Discard.a,mul_ite]


/-- Weighted common-page test. The threshold for the atom mass and the
order cap can be checked separately in logarithmic coordinates. -/
theorem heavy {z : ℝ} {r l : ℕ}
    (hf : ∀ v ∈ s, 0 ≤ f v) (atom : ∀ v ∈ s, f v ≤ δ)
    (hp : 0 < δ) (ht : 1 ≤ T) (ha : α G s ≤ T) (hm : ∑ v ∈ s, f v ≤ 1)
    (sub : a ⊆ s) (cap : Links G r s D) (hd : 0 ≤ D) (hz : 0 ≤ z)
    (dense : ∀ i ∈ a, 3*z ≤ ∑ v ∈ link G s i, f v)
    (small : (4*T)^r * δ ≤ z^(l+1)) :
    (z*N a)^(l+1)*δ^r ≤ D^(l+1) := by
  have na : 0 ≤ N a := by unfold N; positivity
  let y := z*N a
  have yp : 0 ≤ y := by unfold y; positivity
  have one : 3*y ≤ ∑ v ∈ s, f v * deg G a v := by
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
  have m := moment (a:=a) hf atom hp ht ha hm r (l+1)
  have u := upper hf hm hd r (l+1) (Subset.refl s) sub cap
  have b : N a ^ (l+1) * ((4*T)^r * δ) ≤ y^(l+1) := by
    unfold y; rw [mul_pow z,mul_comm _ (N a ^ _)]
    exact mul_le_mul_of_nonneg_left small (by positivity)
  apply le_trans _ u
  rw [← le_div_iff₀ (by positivity)]
  have c := mul_le_mul_of_nonneg_right one (pow_nonneg yp l)
  rw [mul_assoc,← pow_succ'] at c
  change y^(l+1) ≤ _
  linarith only [c,two,m,b,mul_le_of_le_one_left (pow_nonneg yp (l+1)) hm]

end CliqueMoment
end Discard.Hit
