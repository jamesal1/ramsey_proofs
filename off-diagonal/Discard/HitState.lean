module

public import Discard.HitGap

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

variable {V : Type} {G : SimpleGraph V} {s w : Finset V}

variable {P : Plan} {x d q K : ℝ} {p : Law s}

def riskAt (G : SimpleGraph V) (s : Finset V) (P : Plan) (x : ℝ) :=
  risk (sets G s) P.power (barrier P x)

structure Frame (G : SimpleGraph V) (s : Finset V) (P : Plan) : Prop where
  ns : 0 < N s
  nu : N s ≤ exp (2*P.H)
  ha : 0 < threshold P → α G s ≤ exp P.A
  cap : Cap G s (exp (P.H+P.h-P.L))
  pad : M G s ≤ N s*exp P.H*(1-exp (-P.g-2))

structure State (G : SimpleGraph V) (P : Plan) (x : ℝ) (p : Law s) : Prop where
  norm : p.E unit = 1
  n : p.E N ≤ N s*exp (-x)
  a : p.E (α G) + x*(N s/exp P.H) ≤ α G s
  m : N s^2*exp P.H*reserve P x ≤ exp P.H*(p.E N)^2-N s*p.E (M G)
  t : p.E (T G) ≤ N s*exp (2*P.H+envelope P x)
  r : p.E (riskAt G s P x) ≤ (1+x)*exp (-80*P.H)

lemma rooted (hu : w ⊆ s) {B : ℝ} (hs : ∀ v ∈ sets G s, N (v ∩ w) ≤ B) :
    Cap G w B := by
  intro i hi j hj he
  have hw : link G (link G s i) j ∈ sets G s :=
    mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨hu hi,hu hj⟩,he⟩,rfl⟩
  have eq : link G (link G s i) j ∩ w = link G (link G w i) j := by
    ext v; simp only [link,mem_inter,mem_filter]
    exact ⟨fun a => ⟨⟨a.2,a.1.1.2⟩,a.1.2⟩,fun a => ⟨⟨⟨hu a.1.1,a.1.2⟩,a.2⟩,a.1.1⟩⟩
  rw [clink,dlink,← eq]
  exact hs _ hw

lemma small_risk (A : Frame G s P) :
    ((sets G s).card:ℝ) * (2*P.power*(exp (-1))^P.power) ≤ exp (-80*P.H) := by
  have h := sets_card (G:=G) (s:=s)
  have ns := A.ns
  have hh := h.trans (pow_le_pow_left₀ ns.le A.nu 2)
  have l : 100*P.H ≤ (P.power:ℝ) := by
    apply le_trans _ P.rlo
    rw [exp_add,P.scale,mul_comm]; apply mul_le_mul_of_nonneg_left _ P.hp.le
    rw [show (6:ℝ)=3*2 by norm_num, show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,exp_nat_mul]
    have h2 : (5:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      have h1 : (5:ℝ)/2 ≤ exp 1 := by
        rw [show (1:ℝ)=6*(1/6) by norm_num,show (6:ℝ)=(↑(6:ℕ):ℝ) by norm_num,exp_nat_mul]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/6+1) (add_one_le_exp (1/6)) 6]
      nlinarith
    exact le_trans (by norm_num : (100:ℝ) ≤ 5^3) (by gcongr)
  apply le_trans (mul_le_mul hh (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P.rhi
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) (by positivity) (by positivity))
  rw [show exp (2*P.H)^2*(2*exp (P.h+7)*exp (-1)^P.power) =
    2*(exp (2*P.H)^2*exp (P.h+7)*exp (-1)^P.power) by ring]
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add]
  apply mulExp; apply numExp; norm_num; linarith [P.big,P.span]

lemma initial (A : Frame G s P) : State G P 0 (start s) := by
  have ns := A.ns
  have hs : M G s ≤ N s*exp P.H := A.pad.trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le))
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · change N s ≤ _; simp
  · change α G s + _ ≤ _; simp
  · change _ ≤ exp P.H*N s^2-N s*M G s
    unfold reserve
    rw [mul_zero,exp_zero,one_mul]
    linarith only [mul_le_mul_of_nonneg_left A.pad ns.le,
      mul_le_mul_of_nonneg_left (P.cu (le_refl (0:ℝ))) (show 0 ≤ N s^2 * exp P.H by positivity)]
  · change T G s ≤ _
    apply (initT G s A.cap).trans
    apply le_trans (mul_le_mul_of_nonneg_left hs (exp_pos _).le)
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ ns.le
    rw [exp_le_exp]; unfold envelope bend
    linarith [exp_pos (min (0-stage P) 0),le_max_right (0-stage P) 0,exp_pos ((0-finish P)/2)]
  · change risk (sets G s) P.power (barrier P 0) s ≤ _
    rw [add_zero,one_mul]
    refine (risk_init (exp_pos _) (exp_pos (-1)).le ?_).trans ?_
    · intro w hw
      obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hw
      simp only [mem_filter,mem_product] at h
      apply le_trans (show N (link G (link G s i) j ∩ s) ≤ N (link G (link G s i) j)
        from Nat.cast_le.mpr (card_le_card inter_subset_left))
      rw [← dlink,← clink]
      apply (A.cap _ h.1.1 _ h.1.2 h.2).trans
      rw [← exp_add,exp_le_exp]; exact P.base
    · apply le_trans _ (small_risk A)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_mul_of_one_le_left (by positivity) (by linarith [P.rlo,
        (numExp (show (1:ℝ) ≤ P.h+6+1 by linarith [P.big]))])

lemma lowerQ (A : Frame G s P) (S : State G P x p) (hx : x ≤ finish P)
    (eq : q * N s = exp P.H * p.E N) : exp (P.H-x-W P.g) ≤ q := by
  have n := A.ns
  have a := p.pos (M G) (fun _ _ => mp)
  have b := p.pos N (fun _ _ => by unfold N; positivity)
  have w := mul_le_mul_of_nonneg_left (P.cl hx) (show 0 ≤ N s^2*exp P.H*exp (-2*x) by positivity)
  have h : N s*exp (-x-W P.g) ≤ p.E N := by
    by_contra! h
    have l := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h b (by decide : (2:ℕ) ≠ 0)) (exp_pos P.H)
    rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-x-W P.g) = -2*x + -2*W P.g by push_cast; ring,exp_add] at l
    have m := S.m
    unfold reserve at m
    linarith only [m,w,l,mul_nonneg n.le a]
  apply le_of_mul_le_mul_right _ n
  rw [eq,show P.H-x-W P.g=P.H+(-x-W P.g) by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos P.H).le]

end Discard.Hit
