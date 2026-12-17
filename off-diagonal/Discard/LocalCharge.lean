module

public import Discard.LocalBook

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 1600000

variable {V : Type} {G : SimpleGraph V} {s u w : Finset V}

namespace Local
variable {P : Plan} {x d q K B t : ℝ} {j r : ℕ} {p : Law s}

/-- Track live directed edges only, to release their charges on deletion. -/
def fee (G : SimpleGraph V) (P : Plan) (x : ℝ) (a b : V) (u : Finset V) :=
  (barrier P x ^ P.power)⁻¹ * co G u a b ^ P.power

def rowFee (G : SimpleGraph V) (P : Plan) (x : ℝ) (a : V) (u : Finset V) :=
  ∑ b ∈ u, Discard.a G a b * fee G P x a b u

def debt (G : SimpleGraph V) (P : Plan) (x : ℝ) (u : Finset V) :=
  ∑ a ∈ u, rowFee G P x a u

def dust (P : Plan) := 2*P.power*exp (-1)^P.power

lemma fee_nn (a b : V) : 0 ≤ fee G P x a b u := by
  have h := cp (G:=G) (s:=u) a b
  unfold fee barrier; positivity

lemma row_nn (a : V) : 0 ≤ rowFee G P x a u :=
  sum_nonneg fun _ _ => mul_nonneg (ap _ _) (fee_nn _ _)

lemma debt_nn : 0 ≤ debt G P x u := sum_nonneg fun _ _ => row_nn _

lemma co_sub (hs : w ⊆ u) (a b : V) : co G w a b ≤ co G u a b :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mul_nonneg (ap _ _) (ap _ _)

lemma row_sub (hs : w ⊆ u) (a : V) : rowFee G P x a w ≤ rowFee G P x a u := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun b => Discard.a G a b * fee G P x a b u)
    (fun _ _ _ => mul_nonneg (ap _ _) (fee_nn _ _)))
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (ap _ _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cp _ _) (co_sub hs a b) _)
    (by unfold barrier; positivity)

lemma debt_sub (hs : w ⊆ u) : debt G P x w ≤ debt G P x u := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f:=fun a => rowFee G P x a u)
    (fun _ _ _ => row_nn _))
  exact sum_le_sum fun a _ => row_sub hs a

lemma init_debt (cap : Cap G s (exp (P.H+P.h-P.D))) :
    debt G P 0 s ≤ dust P * M G s := by
  have e : exp (P.H+P.h-P.D) ≤ exp (-1)*barrier P 0 := by
    rw [barrier,← exp_add,exp_le_exp]; exact P.baseD
  simp only [debt,rowFee,M,deg,mul_sum]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  by_cases h : G.Adj a b
  · rw [show Discard.a G a b = 1 by simp [Discard.a,h],one_mul,mul_one]
    apply le_trans (b:=exp (-1)^P.power)
    · unfold fee
      rw [inv_mul_le_iff₀ (by unfold barrier; positivity),mul_comm,← mul_pow]
      exact pow_le_pow_left₀ (cp _ _) ((cap a ha b hb h).trans e) _
    · apply le_mul_of_one_le_left (by positivity)
      linarith [P.rlo,numExp (show (1:ℝ) ≤ P.h+6+1 by linarith [P.big])]
  · simp [Discard.a,h]

lemma fee_step (m : Margin P) (roots : LocalCap G s P.hits (exp P.A))
    (hu : u ⊆ s) (cap : Cap G u (barrier P x))
    (h0 : 0 ≤ x) (hx : x < threshold P) (hd : 0 < d)
    (hdr : d*P.power ≤ 1/2) (hl : exp (P.H-x-W P.g) ≤ q)
    (hk : 0 ≤ K) (hq : 1 ≤ q)
    (l : Law u) (hp : ∀ f, l.E f = f u - d/q * loss G K q f u)
    (a : V) (ha : a ∈ u) (b : V) (hb : b ∈ u) (e : G.Adj a b) :
    l.E (fee G P (x+d) a b) ≤ fee G P x a b u + d*dust P := by
  let v := link G (link G u a) b
  have pages : ∀ z ∈ v, G.Adj a z ∧ G.Adj b z := by
    intro z hz; simp [v,link] at hz; exact ⟨hz.1.2,hz.2⟩
  have eq (w : Finset V) (hw : w ⊆ u) : co G w a b ^ P.power = book v P.power w := by
    have h : v ∩ w = link G (link G w a) b := by
      ext z; simp only [v,link,mem_inter,mem_filter]
      exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,fun h => ⟨⟨⟨hw h.1.1,h.1.2⟩,h.2⟩,h.1.1⟩⟩
    rw [book,h,clink,dlink]
  apply le_trans (l.mono (H:=((barrier P (x+d)^P.power)⁻¹) • book v P.power)
    (by intro w hw; simp [fee,eq w hw]))
  rw [map_smul,smul_eq_mul,fee,eq _ Subset.rfl]
  apply (live_book m roots hu cap ha hb e pages h0 hx hd hdr hl hk hq l hp).trans
  unfold dust; exact le_of_eq (by ring)

lemma debt_step (m : Margin P) (roots : LocalCap G s P.hits (exp P.A))
    (hu : u ⊆ s) (cap : Cap G u (barrier P x))
    (h0 : 0 ≤ x) (hd : 0 < d)
    (hdr : d*P.power ≤ 1/2) (hl : exp (P.H-x-W P.g) ≤ q)
    (hk : 0 ≤ K) (hq : 1 ≤ q)
    (l : Law u) (hp : ∀ f, l.E f = f u - d/q * loss G K q f u) :
    l.E (debt G P (x+d)) ≤ debt G P x u + d*dust P*M G u := by
  rcases lt_or_ge x (threshold P) with hx|hx
  · let F : Finset V → ℝ :=
      ∑ a ∈ u, ∑ b ∈ u, Discard.a G a b • fee G P (x+d) a b
    apply le_trans (l.mono (H:=F) ?_)
    · simp only [F,map_sum,map_smul,smul_eq_mul,debt,rowFee,M,deg,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      by_cases e : G.Adj a b
      · simpa [Discard.a,e] using fee_step m roots hu cap h0 hx hd hdr hl hk hq l hp a ha b hb e
      · simp [Discard.a,e]
    · intro w hw
      simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply le_trans (sum_le_sum_of_subset_of_nonneg hw
        (f:=fun a => rowFee G P (x+d) a w) (fun _ _ _ => row_nn _))
      refine sum_le_sum fun a _ => ?_
      unfold rowFee
      exact sum_le_sum_of_subset_of_nonneg hw fun _ _ _ => mul_nonneg (ap _ _) (fee_nn _ _)
  · have eq : debt G P (x+d) = debt G P x := by
      ext; simp only [debt,rowFee,fee,P.freeze hx hd]
    rw [eq,hp]
    have qp : 0 < q := by linarith
    have z : 0 ≤ loss G K q (debt G P x) u := sum_nonneg fun i _ =>
      add_nonneg (sub_nonneg.mpr (debt_sub (filter_subset _ _)))
        (mul_nonneg (rate_pos u qp hk i) (sub_nonneg.mpr (debt_sub (filter_subset _ _))))
    exact (sub_le_self _ (mul_nonneg (by positivity) z)).trans
      (le_add_of_nonneg_right (mul_nonneg (by unfold dust; positivity) mp))

end Local
end Discard.Hit
