module

public import Discard.AdaptiveWindow

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit.Adaptive
open Info.Half
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H B Y : ℝ}

/-- The row update uses the actual log of the preceding ceiling. -/
def height (t : ℕ) (L : ℝ) : ℕ → ℝ
  | 0 => L
  | i+1 => height t L i + L - log (height t L i - lossAt t L (height t L i))

variable (A : Large t L) (M₀ : HalfRange (exp (-100)) L m)
include A M₀

lemma at_height (j : ℕ) (jm : j < m)
    (lo : L ≤ H) (hi : H ≤ ((j:ℝ)+1)*L) : Window t L H := by
  have lp := A.lp
  have hp := lp.trans_le lo
  have ll : 0 < log L := by linarith [A.big]
  have jr : (j:ℝ)+1 ≤ m := by exact_mod_cast jm
  have room : ((m:ℝ)*L)^2*L^3*log L ≤ exp (-100)*exp L := by
    unfold HalfRange at M₀
    linarith only [M₀]
  refine ⟨A,lo,le_trans ?_ room⟩
  have hu := hi.trans (mul_le_mul_of_nonneg_right jr lp.le)
  gcongr

omit M₀ A in
lemma divisor_ok (W : Window t L H) :
    1 ≤ H-lossAt t L H ∧ H-lossAt t L H ≤ H ∧ log (H-lossAt t L H) ≤ L/2 := by
  obtain ⟨n,le,_⟩ := loss_bounds W
  have p : 1 ≤ H-lossAt t L H := by linarith [W.tall,W.lh]
  have u := log_le_log (by linarith : 0 < H-lossAt t L H) (sub_le_self H n)
  exact ⟨p,by linarith,by linarith [W.hu,u]⟩

lemma sizes (jm : j ≤ m) : L+j*(L/2) ≤ height t L j ∧ height t L j ≤ ((j:ℝ)+1)*L := by
  have lp := A.lp
  induction j with
  | zero => simp [height]
  | succ j ih =>
    obtain ⟨lo,hi⟩ := ih (by omega)
    have w := at_height A M₀ j jm (le_trans (le_add_of_nonneg_right
      (show 0 ≤ (j:ℝ)*(L/2) by positivity)) lo) hi
    obtain ⟨p,_,up⟩ := divisor_ok w
    rw [height,Nat.cast_succ]
    exact ⟨by linarith,by linarith [log_nonneg p]⟩

lemma window (jm : j < m) : Window t L (height t L j) := by
  have lp := A.lp
  obtain ⟨lo,hi⟩ := sizes A M₀ jm.le
  exact at_height A M₀ j jm (le_trans (le_add_of_nonneg_right (by positivity)) lo) hi

lemma mono (ji : j ≤ i) (im : i ≤ m) : height t L j ≤ height t L i := by
  induction i with
  | zero => simp [Nat.eq_zero_of_le_zero ji]
  | succ i ih =>
    by_cases e : j = i+1
    · rw [e]
    apply (ih (by omega) (by omega)).trans
    rw [height]
    linarith [(divisor_ok (window A M₀ (show i < m from im))).2.2,A.lp]

lemma ratio (jm : j < m) :
    exp (height t L (j+1)) = exp (height t L j)*t/(height t L j-lossAt t L (height t L j)) := by
  have p := (divisor_ok (window A M₀ jm)).1
  rw [height,exp_sub,exp_add,A.eq,exp_log (by linarith)]

/-- Both clique caps come from the same induction. The row at one
uses the triangle-free estimate with a loss of four. -/
theorem transfer (jm : j ≤ m) : Bound (j+2) t (exp (height t L j)) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have lp := A.lp
    have tp := A.tp
    intro V
    match j with
    | 0 => rw [height,A.eq]; exact two t
    | i+1 =>
      have im : i < m := jm
      have W := window A M₀ im
      have hp := W.hp
      obtain ⟨p,u,lg⟩ := divisor_ok W
      rw [ratio A M₀ im]
      by_cases iz : i = 0
      · subst i
        rw [height,lossAt,ite_eq_left rfl,A.eq]
        exact ofThree A.eq (by linarith [W.tall]) (by linarith [W.tall]) le_rfl
      have ip : 1 ≤ i := by omega
      have large : 3*L ≤ 2*height t L i := by
        have r : (1:ℝ) ≤ i := by exact_mod_cast ip
        nlinarith [(sizes A M₀ im.le).1]
      have old (k : ℕ) (ki : k ≤ i) : Bound (k+2) t (exp (height t L k)) :=
        ih k (by omega) (by omega)
      have step (k : ℕ) (ki : k < i) :
          exp (height t L k) ≤ exp (height t L (k+1))*(height t L i/t) := by
        have km := ki.trans im
        obtain ⟨pk,uk,_⟩ := divisor_ok (window A M₀ km)
        have pos : 0 < height t L k-lossAt t L (height t L k) := by linarith
        rw [ratio A M₀ km]
        field_simp
        exact uk.trans (mono A M₀ ki.le im.le)
      have dp : 0 < height t L i-lossAt t L (height t L i) := by linarith
      intro G s free ind
      by_cases ns : N s < exp (height t L i)
      · apply ns.trans
        rw [lt_div_iff₀ dp]
        apply mul_lt_mul_of_pos_left _ (exp_pos _)
        rw [← A.eq,← log_lt_iff_lt_exp dp]
        linarith
      have hd : M G s ≤ N s*exp (height t L i) := by
        apply mean_le
        intro v hv
        rw [dlink]
        exact (old i le_rfl G _ (link_free free hv) ind).le
      have edge := (links_of_rows (by positivity) old step free ind 1 ip).edge
      rw [pow_one] at edge
      have al := alpha_lt (s:=s) ind
      have z := independence W large (le_of_not_gt ns)
        (by rw [A.eq]; exact al.le) hd edge
      have b : (height t L i-lossAt t L (height t L i))*(N s/exp (height t L i)) < t := by
        refine lt_of_le_of_lt (z ?_) al
        intro big
        have il : ⌈L⌉₊ ≤ i := by
          apply Nat.ceil_le.mpr
          by_contra! bad
          nlinarith [beyond W big,(sizes A M₀ im.le).2,W.tall]
        have rank : 1 ≤ rankAt t L (height t L i) ∧ rankAt t L (height t L i) ≤ i := by
          rw [rankAt,ite_eq_right big]
          split
          · exact ⟨Nat.ceil_pos.mpr lp,il⟩
          exact ⟨Nat.ceil_pos.mpr (by norm_num),le_trans
            (Nat.ceil_mono (show (32:ℝ) ≤ L by linarith [W.tall])) il⟩
        have caps := links_of_rows (by positivity : 0 ≤ 4*height t L i/t) old
          (fun k ki => (step k ki).trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) tp.le) (exp_pos _).le))
          free ind (rankAt t L (height t L i)-1) (by omega)
        rwa [Nat.sub_add_cancel rank.1] at caps
      rw [lt_div_iff₀ dp]
      rw [← mul_div_assoc,div_lt_iff₀ (exp_pos _)] at b
      linarith only [b]

end Discard.Hit.Adaptive
