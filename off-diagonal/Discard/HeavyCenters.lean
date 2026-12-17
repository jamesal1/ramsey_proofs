module

public import Discard.CliqueMoment

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

/-- Rank scale and logarithmic loss allowed on a heavy hit. -/
structure RankScale (L K D : ℝ) : Prop where
  lo : 32 ≤ K
  hi : K ≤ L
  dn : 0 ≤ D
  pay : 7*L ≤ K*(8+D)

namespace CliqueMoment

variable {q : ℝ}

lemma scales (A : Large t L) (hh : exp (L/25) ≤ H) :
    0 ≤ log H ∧ 10*L^4 ≤ H/(500*L) := by
  have lp := A.lp
  have p : 1 ≤ H := (one_le_exp_iff.mpr (by positivity)).trans hh
  refine ⟨log_nonneg p,?_⟩
  rw [le_div_iff₀ (by positivity),show 10*L^4*(500*L) = 5000*L^5 by ring]
  refine le_trans ?_ hh
  rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  norm_num
  have a : 1000*log L ≤ L := by
    have z := add_one_le_exp (log L/2)
    have b : exp (log L/2)^2 = L := by
      rw [sq,← exp_add,add_halves,exp_log lp]
    nlinarith [A.big,exp_pos (log L/2)]
  linarith [A.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5000)]

/-- The small-atom test with explicit rank, number of centers and density.
Formulated for open neighborhoods. -/
theorem few {K D : ℝ} (A : Large t L) (S : RankScale L K D) (lh : 0 ≤ log H) (qp : 0 < q)
    (ha : α G s ≤ exp L)
    (cap : Links G ⌈K⌉₊ s (q*exp (L + ((⌈K⌉₊:ℝ)-1)*(log H+2-L))))
    {f : V → ℝ} (hf : ∀ v ∈ s, 0 ≤ f v) (hm : ∑ v ∈ s, f v ≤ 1)
    (atom : ∀ v ∈ s, f v ≤ exp (-(30*K^2*L)))
    {a : Finset V} (sub : a ⊆ s)
    (dense : ∀ i ∈ a, 3*exp (log H+10-(L-D)) ≤ ∑ v ∈ link G s i, f v) :
    N a < q*exp (-3*L) := by
  let r := ⌈K⌉₊
  let l := ⌈10*K^2⌉₊
  let k := (l:ℝ)+1
  let x := log H+10-(L-D)
  let y := k*x - r*(L+4)
  let d := L + ((r:ℝ)-1)*(log H+2-L)
  have lp := A.lp
  have ll : 100 ≤ L := by linarith [A.big,A.wide]
  have ko := S.lo
  have kp₀ : 1 ≤ K := by linarith
  have pk : 0 < K := by linarith
  have dn := S.dn
  have rl : K ≤ (r:ℝ) := Nat.le_ceil _
  have ru : (r:ℝ) ≤ 2*K := by unfold r; linarith [Nat.ceil_lt_add_one (show 0 ≤ K by linarith)]
  have kl : 10*K^2 ≤ k := by unfold k l; linarith [Nat.le_ceil (10*K^2)]
  have kp : 0 < k := lt_of_lt_of_le (by positivity) kl
  have ku : k ≤ 20*K^2 := by
    unfold k l
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 10*K^2 by positivity),le_self_pow₀ kp₀ (show (2:ℕ) ≠ 0 by decide)]
  have yl : -(30*K^2*L) ≤ y := by
    have a := mul_le_mul ru (by linarith : L+4 ≤ 2*L) (by positivity) (by positivity)
    have b := mul_le_mul_of_nonneg_right ku lp.le
    have c := mul_le_mul_of_nonneg_left (show -L ≤ x by unfold x; linarith) kp.le
    unfold y
    linarith only [a,b,c,mul_le_mul_of_nonneg_right (le_self_pow₀ kp₀ (show (2:ℕ) ≠ 0 by decide)) lp.le,
      mul_nonneg (sq_nonneg K) lp.le]
  have small : (4*exp L)^r * exp y ≤ exp x^(l+1) := by
    rw [← exp_nat_mul x (l+1),← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_exp,
      log_pow,log_mul (by norm_num) (by positivity),log_exp]
    push_cast
    have z := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
      (Nat.cast_nonneg (α:=ℝ) r)
    unfold y k; linarith
  have m := heavy (D:=q*exp d) hf
    (fun v hv => (atom v hv).trans (exp_le_exp.mpr yl))
    (exp_pos y) (one_le_exp_iff.mpr lp.le) ha hm sub cap (by positivity)
    (exp_pos x).le dense small
  by_contra! bad
  have u := le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left bad (exp_pos x).le) (l+1))
    (by positivity : 0 ≤ exp y ^ r)) m
  rw [mul_left_comm (exp x),← exp_add,mul_pow,mul_assoc,mul_pow q (exp d),
      mul_le_mul_iff_right₀ (by positivity : 0 < q^(l+1)),← exp_nat_mul,← exp_nat_mul,
      ← exp_add,← exp_nat_mul,exp_le_exp] at u
  push_cast at u
  change k*(x + -3*L) + r*y ≤ k*d at u
  have main : L ≤ x - 3*L + r*x - d := by
    unfold x d
    linarith [S.pay,mul_le_mul_of_nonneg_right rl dn]
  have cost : (r:ℝ)^2*(L+4) ≤ 8*K^2*L := by
    have v := mul_le_mul (pow_le_pow_left₀ (by positivity) ru 2)
      (show L+4 ≤ 2*L by linarith) (by positivity) (by positivity)
    linarith
  unfold y at u
  linarith only [u,cost,mul_le_mul_of_nonneg_left main kp.le,
    mul_le_mul_of_nonneg_right kl lp.le,show 0 < K^2*L by positivity]

end CliqueMoment
end Discard.Hit
