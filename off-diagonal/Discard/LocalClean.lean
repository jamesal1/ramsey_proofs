module

public import Discard.LocalCharge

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

def trim (G : SimpleGraph V) (B : ℝ) (u : Finset V) :=
  u.filter fun a => ∀ b ∈ u, G.Adj a b → co G u a b ≤ B

lemma trim_sub : trim G B u ⊆ u := filter_subset _ _

lemma trim_cap : Cap G (trim G B u) B := by
  intro a ha b hb e
  exact (co_sub trim_sub a b).trans ((mem_filter.mp ha).2 b (trim_sub hb) e)

/-- Removing both endpoints of a bad edge is affordable because the
sum includes both orientations. Each removed vertex has its own row. -/
lemma trim_bill (G : SimpleGraph V) (P : Plan) (x : ℝ) (u : Finset V) :
    N u - N (trim G (barrier P x) u) + debt G P x (trim G (barrier P x) u)
      ≤ debt G P x u := by
  let v := trim G (barrier P x) u
  have gone (a : V) (ha : a ∈ u \ v) : (1:ℝ) ≤ rowFee G P x a u := by
    obtain ⟨hu,hv⟩ := mem_sdiff.mp ha
    simp only [v,trim,mem_filter,hu,true_and] at hv
    push Not at hv
    obtain ⟨b,hb,e,lt⟩ := hv
    apply le_trans _ (single_le_sum (f:=fun b => Discard.a G a b * fee G P x a b u)
      (fun _ _ => mul_nonneg (ap _ _) (fee_nn _ _)) hb)
    rw [show Discard.a G a b = 1 by simp [Discard.a,e],one_mul,fee,
      le_inv_mul_iff₀ (by unfold barrier; positivity),mul_one]
    exact pow_le_pow_left₀ (by unfold barrier; positivity) lt.le _
  have sub : v ⊆ u := trim_sub
  have card : N u - N v = ∑ _ ∈ u \ v, (1:ℝ) := by
    simp [N,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  change N u - N v + debt G P x v ≤ _
  rw [card]
  exact (add_le_add (sum_le_sum gone) (sum_le_sum (s:=v)
    (fun a _ => row_sub (G:=G) (P:=P) (x:=x) sub a))).trans_eq (sum_sdiff sub)

lemma t_sub (h : w ⊆ u) : T G w ≤ T G u := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h (f:=row G u) (fun i _ _ => rp i))
  refine sum_le_sum fun a _ => ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h
    (f:=fun b => Discard.a G a b * co G u a b) (fun _ _ _ => mul_nonneg (ap _ _) (cp _ _)))
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (co_sub h _ _) (ap _ _)

/-- Push a law forward under simultaneous endpoint removal. -/
def clean (G : SimpleGraph V) (B : ℝ) (p : Law s) : Law s where
  E := p.E.comp (LinearMap.funLeft ℝ ℝ (trim G B))
  pos F hF := p.pos (fun u => F (trim G B u)) fun _ hu => hF _ (trim_sub.trans hu)

def Supported (p : Law s) (G : SimpleGraph V) (B : ℝ) : Prop :=
  ∀ {F H : Finset V → ℝ}, (∀ u ⊆ s, Cap G u B → F u ≤ H u) → p.E F ≤ p.E H

lemma clean_supported (G : SimpleGraph V) (B : ℝ) (p : Law s) :
    Supported (clean G B p) G B := by
  intro F H h
  exact p.mono (F:=fun u => F (trim G B u)) (H:=fun u => H (trim G B u))
    fun u hu => h _ (trim_sub.trans hu) trim_cap

lemma clean_le (G : SimpleGraph V) (B : ℝ) (p : Law s) {F : Finset V → ℝ}
    (h : ∀ {w u : Finset V}, w ⊆ u → F w ≤ F u) :
    (clean G B p).E F ≤ p.E F :=
  p.mono (F:=fun u => F (trim G B u)) fun _ _ => h trim_sub

lemma clean_bill (G : SimpleGraph V) (P : Plan) (x : ℝ) (p : Law s) :
    p.E N - (clean G (barrier P x) p).E N +
      (clean G (barrier P x) p).E (debt G P x) ≤ p.E (debt G P x) := by
  have h := p.mono (F:=N - (fun u => N (trim G (barrier P x) u)) +
      (fun u => debt G P x (trim G (barrier P x) u)))
    (H:=debt G P x) (fun u _ => trim_bill G P x u)
  rw [map_add,map_sub] at h
  exact h

lemma debt_avg (m : Margin P) (roots : LocalCap G s P.hits (exp P.A))
    (ok : Supported p G (barrier P x))
    (h0 : 0 ≤ x) (hd : 0 < d) (hdr : d*P.power ≤ 1/2)
    (hl : exp (P.H-x-W P.g) ≤ q) (hk : 0 ≤ K) (hq : 1 ≤ q)
    (hp : 0 ≤ d/q) (hc : d/q*(q*(N s*(2+K*N s^2))) ≤ 1)
    (norm : p.E unit = 1) :
    (p.step G hq hk hp hc).E (debt G P (x+d)) ≤ p.E (debt G P x) + d*dust P*M G s := by
  have h := ok (F:=debt G P (x+d) - (d/q) • loss G K q (debt G P (x+d)))
    (H:=debt G P x + (d*dust P*M G s) • unit) (by
      intro u hu cap
      have qp : 0 < q := by linarith
      have hn : N u ≤ N s := Nat.cast_le.mpr (card_le_card hu)
      have nn : 0 ≤ N u := by unfold N; positivity
      have hc' : d/q*(q*(N u*(2+K*N u^2))) ≤ 1 := by
        have ns := nn.trans hn
        exact le_trans (by gcongr) hc
      let l := (start u).step G hq hk hp hc'
      have eq (f) : l.E f = f u - d/q * loss G K q f u := by unfold l; rw [step_E]; rfl
      change l.E (debt G P (x+d)) ≤ debt G P x u + d*dust P*M G s*1
      rw [mul_one]
      exact (debt_step m roots hu cap h0 hd hdr hl hk hq l eq).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mmono hu) (by unfold dust; positivity))))
  rw [map_add,map_smul,norm,smul_eq_mul,mul_one] at h
  exact h

end Local
end Discard.Hit
