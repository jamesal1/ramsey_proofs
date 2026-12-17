module

public import Discard.CrossSchedule

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

namespace Info
open Sample

variable {E : Type} [Fintype E] {x y : E → ℝ} {A : V → E → ℝ}
variable {u b D β γ B C d q : ℝ} {k : ℕ} {p : Law s}

namespace Half
variable {w : Finset V} {r : ℕ} {z : ℝ}

lemma init_vectors (E : Type) [Fintype E] [Nonempty E] {ρ : ℝ}
    (p : 0 < ρ) (u : ρ ≤ 1/100) :
    (∃ x : E → ℝ, Good ρ x ∧ mass x = ρ) ∧
    ∀ e : E, ∃ x : E → ℝ, Good ρ x ∧ 99/100 ≤ x e := by
  have n : 0 < (Fintype.card E:ℝ) := by exact_mod_cast Fintype.card_pos
  let x := fun _ : E => ρ/Fintype.card E
  have h : mass x = ρ := by simp [mass,x,mul_div_cancel₀ _ n.ne']
  have hp (e : E) : 0 < x e := by unfold x; positivity
  refine ⟨⟨x,⟨hp,h.ge,by linarith⟩,h⟩,fun e => ?_⟩
  let y := fun i => x i + if i = e then 99/100 else 0
  have a : mass y = ρ+99/100 := by unfold mass y; rw [sum_add_distrib]; simp [← h,mass]
  exact ⟨y,⟨fun i => by unfold y; split <;> linarith [hp i],by linarith,by linarith⟩,
    by simp [y,(hp e).le]⟩

namespace Window
variable (W : Window t L H)
include W

variable {K : ℝ}

lemma book (S : RankScale L K D) : let p := 4*H/t
    let b := exp H*p^(⌈K⌉₊-1)
    exp (H-2*K*L) ≤ b ∧ b ≤ exp H*p ∧ b ≤ exp H := by
  have lp := W.lp
  have pk : 0 < K := by linarith [S.lo]
  have j : 1 ≤ ⌈K⌉₊-1 := by
    have a : (2:ℝ) ≤ ⌈K⌉₊ := (by linarith [S.lo] : (2:ℝ) ≤ K).trans (Nat.le_ceil _)
    have b : 2 ≤ ⌈K⌉₊ := by exact_mod_cast a
    omega
  have ⟨l,u⟩ := W.factor
  have v := (exp_pos _).le.trans l
  refine ⟨?_,?_,mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ v u)⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le l _) (exp_pos H).le)
    rw [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_sub (Nat.ceil_pos.mpr pk),Nat.cast_one]
    nlinarith [(Nat.ceil_lt_add_one pk.le).le]
  · exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_of_le_one v u j) (exp_pos H).le

lemma order (hd : M G s ≤ N s*exp H) (ha : α G s ≤ exp L) :
    N s ≤ exp (H+2*L) := by
  have g := greedy G s (show 0 < 2*exp H by positivity)
  have b := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1/(2*exp H) by positivity)
  rw [show 1/(2*exp H)*(N s*exp H)=N s/2 by field_simp] at b
  have lb : 1 ≤ exp H := one_le_exp_iff.mpr W.hp.le
  have c : 6 ≤ exp L := by linarith [add_one_le_exp L,W.tall]
  rw [show H+2*L=H+L+L by ring,exp_add,exp_add]
  linarith only [g,b,mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+2*exp H by positivity),
    mul_le_mul_of_nonneg_right lb (exp_pos L).le,
    mul_le_mul_of_nonneg_left c (mul_pos (exp_pos H) (exp_pos L)).le]

lemma card (S : RankScale L K D) (G : SimpleGraph V) (ub : N s ≤ exp (H+2*L)) :
    ((marks G s ⌈K⌉₊).card:ℝ) ≤ exp (9*H*L) := by
  let r := ⌈K⌉₊
  have lp := W.lp
  have hp := W.hp
  have u (j : ℕ) (a : (j:ℝ) ≤ 2*L) :
      ((level G j s).card:ℝ) ≤ exp (8*H*L) := by
    apply le_trans ((level_size G s j).trans (pow_le_pow_left₀
      (by unfold N; positivity) ub _))
    rw [← exp_nat_mul,exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ H+2*L by positivity),
      mul_le_mul_of_nonneg_right W.lh lp.le,mul_pos hp lp]
  have a : ((marks G s r).card:ℝ) ≤
      ((level G 2 s).card:ℝ) + ((level G r s).card:ℝ) + 1 := by
    exact_mod_cast (card_insert_le s (level G 2 s ∪ level G r s)).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl)
  have b : 3*exp (8*H*L) ≤ exp (9*H*L) := by
    apply mulExp; apply numExp; nlinarith [W.tall,W.one]
  change ((marks G s r).card:ℝ) ≤ _
  linarith only [a,b,u 2 (by norm_num; linarith [W.tall]),
    u r (by unfold r; linarith [S.hi,Nat.ceil_lt_add_one (show 0 ≤ K by linarith [S.lo]),W.pos]),
    one_le_exp_iff.mpr (show 0 ≤ 8*H*L by positivity)]

lemma labels (card : (Fintype.card E:ℝ) ≤ exp (9*H*L))
    (g : Good (exp (-3*L)) x) :
    1/(100*H*L)*entropy x ≤ mass x/10 := by
  have lp := W.lp
  have hp := W.hp
  let a := exp (-(9*H*L+3*L))
  have aux (e : E) : ent (x e) ≤ (9*H*L+3*L)*x e+a := by
    have xp := g.1 e
    have ap : 0 < a := exp_pos _
    have z := log_le_sub_one_of_pos (show 0 < a/x e by positivity)
    rw [log_div ap.ne' xp.ne',show log a = -(9*H*L+3*L) from log_exp _] at z
    have m := mul_le_mul_of_nonneg_right z xp.le
    rw [sub_mul (a/x e),div_mul_cancel₀ _ xp.ne'] at m
    unfold ent; linarith
  have l := sum_le_sum (s:=univ) fun i _ => aux i
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at l
  have b : (Fintype.card E:ℝ)*a ≤ mass x := by
    refine le_trans (mul_le_mul_of_nonneg_right card (exp_pos _).le) (le_trans ?_ g.2.1)
    unfold a; rw [← exp_add,exp_le_exp]; linarith
  have u : 9*H*L+3*L+1 ≤ 10*H*L := by nlinarith [W.lh,W.tall]
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  change entropy x ≤ (9*H*L+3*L)*mass x + _ at l
  linarith only [l,b,mul_le_mul_of_nonneg_right u ((exp_pos _).le.trans g.2.1)]

lemma pages (S : RankScale L K D) {F : Finset (Finset V)} (bp : exp (H-2*K*L) ≤ B) (ub : N s ≤ exp (H+2*L))
    (bn : B ≤ N s) {y : ↥F → ℝ} (gy : Good (exp (-3*L)) y) (v : V) :
    exp (-(10*K*L)) ≤ wt (matrix s F B v) y := by
  have b := (exp_pos _).trans_le bp
  have n := b.trans_le bn
  have lower : exp (-(10*K*L)) ≤ B/(2*N s)*exp (-3*L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_left (exp_pos _).le (by positivity : 0 < 2*N s)
        (mul_le_mul_of_nonneg_left ub (by norm_num))).trans (div_le_div_of_nonneg_right bp (by positivity))) (exp_pos _).le)
    rw [show 2*exp (H+2*L) = exp (log 2+(H+2*L)) by rw [exp_add (log 2),exp_log (by norm_num : (0:ℝ)<2)],← exp_sub,← exp_add,exp_le_exp]
    nlinarith [W.tall,S.lo,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (lower.trans (mul_le_mul_of_nonneg_left gy.2.1 (by positivity)))
  rw [mass,mul_sum]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (limits b bn v e).1 (gy.1 e).le

end Window

end Half
end Info
end Discard.Hit
