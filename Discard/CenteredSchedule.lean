module

public import Discard.CenteredTail

/-! A price schedule for the centered calculation. The allocation for
tuple noise grows logarithmically in the inverse remaining clock. -/
@[expose] public section
noncomputable section
open Finset Real Discard.Hit Discard.Hit.Sample Discard.Hit.Info
open scoped Classical
namespace Discard.CenteredHits
open Five Law
set_option maxHeartbeats 2000000

structure Schedule where
  K : ℕ
  H : ℝ
  q : ℝ
  β : ℝ
  d : ℝ
  μ : ℝ
  M : ℝ
  qn : 0 ≤ q
  bp : 0 < β
  dp : 0 < d
  mp : 0 < μ
  width : 0 < M
  time : 1+K*q ≤ H
  cost : K*(8*(q+4*d)*q + 64*(q+4*d)^2/β) + (8*d*M/μ)*log H ≤ 1/5

namespace Schedule
variable (S : Schedule) {j k : ℕ}

def clock (j : ℕ) := S.H-j*S.q
def flat := 8*(S.q+4*S.d)*S.q + 64*(S.q+4*S.d)^2/S.β
def noisePrice := 8*S.d*S.M/S.μ
def C (j : ℕ) := 13/10 + j*S.flat + S.noisePrice*(log S.H-log (S.clock j))

lemma range (hj : j ≤ S.K) : 1 ≤ S.clock j ∧ S.clock j ≤ S.H := by
  unfold clock
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ S.K) S.qn
  exact ⟨by linarith only [S.time,h],sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) S.qn)⟩

lemma nn : 0 ≤ S.flat ∧ 0 ≤ S.noisePrice := by
  have := S.dp
  have := S.bp
  have := S.mp
  have := S.qn
  have := S.width
  unfold flat noisePrice
  constructor <;> positivity

lemma scale (hj : j ≤ S.K) : 13/10 ≤ S.C j ∧ S.C j ≤ 3/2 := by
  obtain ⟨cl,cu⟩ := S.range hj
  have l := log_le_log (by linarith : 0 < S.clock j) cu
  have p := S.nn.2
  have c : S.K*S.flat + S.noisePrice*log S.H ≤ 1/5 := S.cost
  unfold C
  constructor
  · linarith only [mul_nonneg p (sub_nonneg.mpr l),mul_nonneg (Nat.cast_nonneg j) S.nn.1]
  · linarith only [c,mul_nonneg p (log_nonneg cl),mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj : (j:ℝ) ≤ S.K) S.nn.1]

lemma decrement (hj : j < S.K) :
    S.q/S.clock j ≤ log (S.clock j) - log (S.clock (j+1)) := by
  have a : 0 < S.clock j := zero_lt_one.trans_le (S.range hj.le).1
  have b : 0 < S.clock (j+1) := zero_lt_one.trans_le (S.range hj).1
  have h := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne'] at h
  have e : S.clock (j+1)/S.clock j + S.q/S.clock j = 1 := by
    rw [← add_div,div_eq_iff a.ne']
    unfold clock
    push_cast; ring
  linarith only [e,h]

lemma slide (hj : j < S.K) (hk : 0 < k) (draws : S.clock j ≤ k*S.M) :
    8*fee S.q (S.q+4*S.d) (S.β/32) (k*S.μ) S.q ≤ S.C (j+1)-S.C j := by
  have cp : 0 < S.clock j := zero_lt_one.trans_le (S.range hj.le).1
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have mp := S.mp
  have bp := S.bp
  have dp := S.dp
  have qn := S.qn
  have h : 8*S.d*S.q/(k*S.μ) ≤ S.noisePrice*(S.q/S.clock j) := by
    unfold noisePrice
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left draws (show 0 ≤ 8*S.d*S.q*S.μ by positivity)]
  have eq : 8*fee S.q (S.q+4*S.d) (S.β/32) (k*S.μ) S.q =
      S.flat + 8*S.d*S.q/(k*S.μ) := by
    rw [fee_mean,flat]; field_simp; ring
  rw [eq,C,C,Nat.cast_succ]
  linarith only [h,mul_le_mul_of_nonneg_left (S.decrement hj) S.nn.2]

end Schedule

end Discard.CenteredHits
