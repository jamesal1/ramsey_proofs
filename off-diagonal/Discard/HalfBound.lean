module

public import Discard.CrossLabels
public import Discard.HalfProduct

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

/-- Common crossing argument for the product and the ideal recurrence. -/
theorem run_window (W : Window t L H) {X R F₀ J K : ℝ} (S : RankScale L K D)
    (xl : 1 ≤ X) (left : 50*K^2*L ≤ H-X)
    (jl : log L ≤ J) (width : log H-log (H-X) ≤ 20*J)
    (room : H^2*L^3*J ≤ exp (-100)*exp (L-D))
    (rp : 0 < R) (r1 : R ≤ 1)
    (tiny₀ : 10000*exp (-3*L) ≤ R) (es : 100000*X*exp (-3*L) ≤ R)
    (fl : exp H ≤ F₀) (slack : exp H ≤ F₀*(1-4*R))
    (big : 10000*X ≤ F₀*exp (-X)*R) (price : 4 ≤ R*exp L)
    (edge : 4*(exp H*(4*H/t)) ≤ F₀*(R/(2000*X)))
    (ns : exp H ≤ N s) (ha : α G s ≤ exp L) (hd : M G s ≤ N s*exp H)
    (hc : Cap G s (exp H*(4*H/t)))
    (hr : Links G ⌈K⌉₊ s (exp H*(4*H/t)^(⌈K⌉₊-1))) :
    X*(N s/F₀) ≤ α G s := by
  have pk : 0 < K := by linarith [S.lo]
  have jp : 0 < J := by linarith [W.big]
  have fp := (exp_pos _).trans_le fl
  let F := marks G s ⌈K⌉₊
  let B := exp H*(4*H/t)^(⌈K⌉₊-1)
  let A := matrix s F B
  have lp := W.lp
  have hp := W.hp
  have tp := W.tp
  have ll := W.tall
  have sp := (exp_pos _).trans_le ns
  have bp : 0 < B := by unfold B; positivity
  have bn : B ≤ N s := (W.book S).2.2.trans ns
  have ub := W.order hd ha
  have ne : s ∈ F := mem_insert_self _ _
  let : Nonempty (↥F) := ⟨⟨s,ne⟩⟩
  have au (v : V) (e : ↥F) : A v e ≤ 1 := (limits bp bn v e).2
  have init : M G s ≤ N s * F₀ * (1-4*R) := by
    rw [mul_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_left slack sp.le)
  have tiny : exp (-3*L) ≤ 1/100 := by linarith
  obtain ⟨base,pt⟩ := init_vectors (↥F) (exp_pos _) tiny
  have mat (x : ↥F → ℝ) (gx : Good (exp (-3*L)) x) (v : V) :
      exp (-(10*K*L)) ≤ wt (A v) x := W.pages S (W.book S).1 ub bn gx v
  let P : Data G s (↥F) := {
    A := A
    β := 1/(100*L^2)
    γ := 1/(100*H*L)
    ρ := exp (-3*L)
    ε := exp (-3*L)
    B := fun z => B*exp (-z)
    C := cost H J
    F := F₀
    X := X
    R := R
    fp := by positivity
    xp := by linarith
    rp := by positivity
    r1 := r1
    pos := exp_pos _
    tiny := tiny₀
    ep := (exp_pos _).le
    es := es
    ns := sp
    init := init
    big := big
    bp := by positivity
    bu := by field_simp; nlinarith
    gp := by positivity
    an := fun v _ e => le_trans (by positivity) (limits bp bn v e).1
    au := fun v _ => au v
    top := fun e => by simpa using matrix_top bp bn e
    constant := base
    base := pt
    pages := by
      intro x gx v _
      have p := mat x gx v
      have z := log_le_log (exp_pos _) p
      rw [log_exp] at z
      refine ⟨(exp_pos _).trans_le p,?_⟩
      field_simp; nlinarith [S.hi]
    labels := fun _ gx => W.labels (by rw [Fintype.card_coe]; exact W.card S G ub) gx
    scale := fun _ hz zx => ⟨by positivity,Window.cost_size jp (lt_of_lt_of_le (by positivity) left) width hz zx⟩
    order := fun _ _ _ _ _ ok => (matrix_limit bp bn ok s ne).1
    edge := by
      intro z _ _ w sub ok
      have inc : level G 2 s ⊆ F :=
        fun _ h => mem_insert_of_mem (mem_union_left _ h)
      have c := matrix_links bp bn ok sub inc (cap_two hc) (W.book S).2.1
        (le_refl (4*(exp H*(4*H/t))*exp (-z)))
      apply (initT G w c.edge).trans
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => dp _)
      linarith only [mul_le_mul_of_nonneg_right edge (exp_pos (-z)).le]
    slide := by
      intro z d q hz dp zx _ ql
      have qp := lt_of_lt_of_le (by positivity) ql
      have l : z+d < H := by linarith [show 0 < 50*K^2*L by positivity]
      have hl : 0 < H-z := by linarith
      have k : 0 < samples H L z := Nat.ceil_pos.mpr (by positivity)
      have kp : 0 < (samples H L z:ℝ) := by exact_mod_cast k
      have eq : (samples H L z:ℝ)/(12800*H*L)/samples H L z =
          1/(12800*H*L) := by field_simp
      refine ⟨?_,samples H L z,4*exp (log H+10-(L-D)),
        (samples H L z:ℝ)/(12800*H*L),exp (10*K*L),exp (-(30*K^2*L)),
        k,by positivity,by positivity,by rw [eq]; exact W.hit_rate jl room,
        exp_pos _,by rw [eq]; field_simp; norm_num,W.cost_incr jp room hz dp l,
        W.atoms S (by linarith) (W.book S).1,?_,?_⟩
      · rw [neg_add,exp_add,← mul_assoc B,mul_comm (1-d)]
        exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-d)]) (by positivity)
      · intro x gx v _
        have a := mat x gx v
        rw [exp_neg] at a
        simpa using one_div_le_one_div_of_le (by positivity) a
      · intro w sub ok p step
        have inc : level G ⌈K⌉₊ s ⊆ F :=
          fun _ h => mem_insert_of_mem (mem_union_right _ h)
        exact diffuse_move_small W.toLarge S (log_nonneg W.one) qp dp.le step ((monoA sub).trans ha)
          (matrix_links bp bn ok sub inc hr le_rfl (W.clique_price pk rp fl price ql))
  }
  exact P.run xl

theorem estimate (T : Large t L) :
    CrossingEstimate (exp (-100)) t L := by
  intro H hh range V G s ns ha hd hc hr
  have lp := T.lp
  have sz := (CliqueMoment.scales T hh).2
  have lt : 100 ≤ L := by linarith [T.big,T.wide]
  have l4 := pow_le_pow_right₀ T.pos (by decide : 3 ≤ 4)
  have large : 50*L^3 ≤ H/(100*L) := by
    rw [show H/(100*L)=5*(H/(500*L)) by ring]
    linarith
  have lh : L ≤ H := by
    rw [le_div_iff₀ (by positivity)] at large
    linarith [le_self_pow₀ T.pos (show (4:ℕ) ≠ 0 by decide),T.pos]
  let W : Window t L H := ⟨T,lh,range⟩
  have hp := W.hp
  have rp : 0 < 1/(100*L) := by positivity
  have r1 : 1/(100*L) ≤ 1 := div_le_self zero_le_one (by linarith)
  have fl := le_mul_of_one_le_right (exp_pos H).le
    (le_add_of_nonneg_right (show 0 ≤ 1/(10*L) by positivity))
  have S : RankScale L L 0 := ⟨by linarith,le_rfl,le_rfl,by linarith⟩
  refine run_window W S (W.tail hh).1 (by linarith) (le_refl (log L)) ?_
    (by simpa using range) rp r1
    W.tiny.1 W.tiny.2 fl ?_ (W.tail hh).2.2 ?_ ?_ ns ha hd hc hr
  · rw [sub_sub_cancel,log_div hp.ne' (by positivity),log_mul (by norm_num) lp.ne']
    linarith [T.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  · rw [mul_assoc]
    exact le_mul_of_one_le_right (exp_pos _).le (by field_simp; linarith)
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),← log_le_iff_le_exp (by positivity),
      log_mul (by norm_num) (by positivity),log_mul (by norm_num) lp.ne']
    linarith [T.big,T.wide,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  · refine (W.edge hh).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have xp : 0 < H-H/(100*L) := by linarith [(W.tail hh).1]
    apply (div_le_div_of_nonneg_right (show (1/(100*L))^2 ≤ 1/(100*L) by nlinarith)
      (by positivity)).trans
    exact div_le_div_of_nonneg_left rp.le (by positivity) (by linarith)

end Half
end Info
end Discard.Hit

namespace Discard
open Hit

/-- Growing-clique product, including the exponential saving. -/
theorem ramsey_half {t m : ℕ} (ht : exp (exp 5000) ≤ (t:ℝ))
    (hm : (m:ℝ)^2 * (log t)^5 * log (log t) ≤ exp (-100)*t) :
    let L := log (t:ℝ)
    let n := ⌈(t:ℝ)^(m+1)/((m.factorial:ℝ)*
        ∏ i ∈ range m, (L-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*L))) *
        exp (-(4*max ((m:ℝ)-100*L^2) 0/(5*L)))⌉₊
    Forces (m+2) t n ∧ ramsey (m+2) t ≤ n := by
  exact ramsey_half_of_estimate ht (exp_le_one_iff.mpr (by norm_num))
    (Info.Half.estimate (big_input ht)) hm

/-- Uniform in all m up to t^β, with the saving inside the ceiling. -/
theorem ramsey_half_eventually {β : ℝ} (hb : β < 1/2) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ m : ℕ, (m:ℝ) ≤ (t:ℝ)^β →
      let L := log (t:ℝ)
      let n := ⌈(t:ℝ)^(m+1)/((m.factorial:ℝ)*
          ∏ i ∈ range m, (L-(1+5/((i:ℝ)+1))*log (((i:ℝ)+1)*L))) *
          exp (-(4*max ((m:ℝ)-100*L^2) 0/(5*L)))⌉₊
      Forces (m+2) t n ∧ ramsey (m+2) t ≤ n := by
  have ep : 0 < 1-2*β := by linarith
  obtain ⟨q,hq⟩ := exists_nat_gt (exp (exp (max 5000 (28/(1-2*β)))))
  filter_upwards [Filter.eventually_ge_atTop q] with t ht
  intro m hm
  have h := hq.le.trans (Nat.cast_le.mpr ht)
  have h0 : exp (exp 5000) ≤ (t:ℝ) :=
    (exp_le_exp.mpr (exp_le_exp.mpr (le_max_left _ _))).trans h
  have A := big_input h0
  have tp := A.tp
  have lp := A.lp
  have tall := (le_max_right _ _).trans
    ((le_log_iff_exp_le lp).mpr ((le_log_iff_exp_le tp).mpr h))
  have cut : 7*log (log t) ≤ (1-2*β)*log t := by
    let v := log (log t)
    have vp : 0 ≤ v := le_trans (by norm_num) A.big
    have bound : v^2 ≤ 4*log t := by
      have z := pow_le_pow_left₀ (show 0 ≤ v/2+1 by positivity) (add_one_le_exp (v/2)) 2
      rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(v/2)=log (log t) by unfold v; push_cast; ring,exp_log lp] at z
      change v^2 ≤ _
      nlinarith only [z,vp]
    have k : 28 ≤ v*(1-2*β) := (div_le_iff₀ ep).mp tall
    change 7*v ≤ _
    linarith only [mul_le_mul_of_nonneg_right k vp,mul_le_mul_of_nonneg_left bound ep.le]
  apply ramsey_half h0
  have ll : 0 < log (log t) := by linarith [A.big]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) (by positivity : 0 ≤ log t ^ 5)) ll.le).trans
  rw [Real.rpow_def_of_pos tp,← exp_nat_mul]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) ll.ne',log_mul (by positivity) (by positivity),log_exp,
    log_pow,log_mul (exp_pos _).ne' tp.ne',log_exp]
  push_cast
  linarith only [cut,A.big,log_le_sub_one_of_pos ll]

end Discard
