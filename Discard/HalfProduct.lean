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

/-- The single-row estimate used by the transfer. It only needs two ranks
of clique caps. The index on the second rank is one less than its size. -/
def CrossingEstimate (c : ℝ) (t : ℕ) (L : ℝ) : Prop :=
  ∀ {H : ℝ}, exp (L/25) ≤ H → H^2*L^3*log L ≤ c*exp L →
  ∀ {V : Type} (G : SimpleGraph V) (s : Finset V),
    exp H ≤ N s → α G s ≤ exp L → M G s ≤ N s*exp H →
    Cap G s (exp H*(4*H/t)) →
    Links G ⌈L⌉₊ s (exp H*(4*H/t)^(⌈L⌉₊-1)) →
    (H-H/(100*L))*(N s/(exp H*(1+1/(10*L)))) ≤ α G s

lemma row_gain (A : Large t L) (hp : 0 < H) {n : ℝ} (hn : 0 ≤ n) :
    (H-H/(8*L))*(n/exp H) ≤ (H-H/(100*L))*(n/(exp H*(1+1/(10*L)))) := by
  have lp := A.lp
  rw [← div_div n (exp H),← mul_div_assoc (H-H/(100*L)),le_div_iff₀ (by positivity),mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  field_simp
  linarith

lemma transfer_half (A : Large t L) (hc : c ≤ 1) (est : CrossingEstimate c t L)
    (hm : HalfRange c L m) : Bound (m+2) t (reduced t L m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases small : InRange L m
    · exact reduced_uniform A (small_wide A small)
    match m with
    | 0 => exact absurd (by simpa [InRange] using (exp_pos L).le) small
    | i+1 =>
      have lp := A.lp
      have tp := A.tp
      let H := log (reduced t L i)
      have h := hm.room A hc
      have up := (room_reduced A (h.mono lp.le (show i ≤ i+1 by omega))).1
      have eu : exp H = reduced t L i := exp_log up
      obtain ⟨lo,hi,big,gain⟩ := height A h small (rfl : H = _)
      have hp := (exp_pos _).trans_le big
      have idx := A.large_index small
      push_cast at idx
      have il : ⌈L⌉₊ ≤ i := Nat.ceil_le.mpr (by nlinarith [A.pos])
      have ip : 1 ≤ i := le_trans (Nat.ceil_pos.mpr lp) il
      have d := (all_divisors A h lo (le_refl i)).1
      have ineq : H^2*L^3*log L ≤ c*exp L := by
        have ll : 0 ≤ log L := by linarith [A.big]
        refine le_trans ?_ hm
        push_cast
        rw [show ((i:ℝ)+1)^2*L^5*log L = (((i:ℝ)+1)*L)^2*L^3*log L by ring]
        gcongr
      have old (j : ℕ) (hj : j ≤ i) : Bound (j+2) t (reduced t L j) :=
        ih j (by omega) (hm.mono A (by omega))
      rw [reduced_step,← eu]
      intro G s free ind
      by_cases ns : N s < exp H
      · have hh : H^2 ≤ exp L := (pow_le_pow_left₀ hp.le hi 2).trans
          (by simpa [RowRoom] using h)
        have lt : divisor L i < t := by
          rw [← A.eq]
          nlinarith [A.big,A.wide,add_one_le_exp (L/25),div_pos hp (by positivity : 0 < 8*L)]
        apply ns.trans
        rw [lt_div_iff₀ d,mul_comm]
        exact mul_lt_mul_of_pos_right lt (exp_pos _)
      have caps := row_links A h lo old free ind
      have hd : M G s ≤ N s*exp H := by
        rw [eu]
        apply mean_le
        intro v hv
        rw [dlink]
        exact (old i le_rfl G _ (link_free free hv) ind).le
      have edge := (caps 1 ip).edge
      rw [pow_one,← eu] at edge
      have clique := caps (⌈L⌉₊-1) (by omega)
      rw [Nat.sub_add_cancel (Nat.ceil_pos.mpr lp),← eu] at clique
      have al := alpha_lt (s:=s) ind
      have z := est big ineq G s (le_of_not_gt ns) (by rw [A.eq]; exact al.le) hd edge clique
      have nn : 0 ≤ N s := by unfold N; positivity
      have b := (mul_le_mul_of_nonneg_right gain (show 0 ≤ N s/exp H by positivity)).trans
        ((row_gain A hp nn).trans z)
      rw [lt_div_iff₀ d]
      have b' := b.trans_lt al
      rw [← mul_div_assoc,div_lt_iff₀ (exp_pos _)] at b'
      linarith only [b']

end Discard.Hit

namespace Discard
open Hit

theorem ramsey_half_of_estimate {t m : ℕ} {c : ℝ}
    (ht : exp (exp 5000) ≤ (t:ℝ)) (hc : c ≤ 1)
    (est : CrossingEstimate c t (log t))
    (hm : (m:ℝ)^2 * (log t)^5 * log (log t) ≤ c*t) :
    let L := log (t:ℝ)
    let n := ⌈(t:ℝ)^(m+1)/((m.factorial:ℝ)*
        ∏ i ∈ range m, (L-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*L))) *
        exp (-(4*max ((m:ℝ)-100*L^2) 0/(5*L)))⌉₊
    Forces (m+2) t n ∧ ramsey (m+2) t ≤ n := by
  have A := big_input ht
  have B : Bound (m+2) t (reduced t (log t) m) :=
    transfer_half A hc est (by unfold HalfRange; rw [A.eq]; exact hm)
  rw [reduced,size_product] at B
  exact B.force

end Discard
