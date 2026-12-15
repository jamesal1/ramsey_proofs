module

public import Discard.CenteredScale

/-! Discharge the numerical link and atom tests across the whole
active interval of a rank. -/
@[expose] public section
noncomputable section
open Finset Real
namespace Discard.CenteredHits.Scale
set_option maxHeartbeats 2200000
variable (W : Scale) {r j : ℕ} {T D n ε : ℝ}

def atom := exp (-(20*W.s^2*W.L))
def draws := ⌈4*W.s^2⌉₊
def sample (j : ℕ) := ⌈W.schedule.clock j/W.width⌉₊
def threshold := W.q+W.excess/2

lemma sq : 1 ≤ W.s^2 := one_le_pow₀ (W.logSize.trans W.rank)

lemma rates : W.q ≤ 1/2 ∧ W.excess ≤ 1 ∧ W.threshold ≤ 1 := by
  have a : 1 ≤ W.H*W.s := one_le_mul_of_one_le_of_one_le W.hp (W.logSize.trans W.rank)
  have b : W.rate ≤ 1/2 := by
    unfold rate
    rw [div_le_iff₀ (by linarith : 0 < 100000*W.H*W.s)]
    linarith
  unfold threshold
  constructor
  · linarith only [W.low,b,W.dp]
  constructor <;> linarith only [W.low,b,W.qp,W.dp]

lemma threshold_pos : 0 < W.threshold := by
  have := W.qp
  have := W.dp
  unfold threshold; positivity

lemma depth : 4*W.s^2 ≤ W.draws ∧ (W.draws:ℝ) ≤ 5*W.s^2 := by
  unfold draws
  have h := Nat.ceil_lt_add_one (show 0 ≤ 4*W.s^2 by positivity)
  exact ⟨Nat.le_ceil _,by linarith [W.sq]⟩

lemma four : (4:ℝ) ≤ exp (3*W.L) := by linarith [add_one_le_exp (3*W.L), W.logSize]

lemma floor_price (q : exp (-W.L) ≤ W.q) (s : W.s ≤ exp W.L) :
    exp (-(5*W.L)) ≤ W.excess/4 := by
  have sp := W.sp
  have cp := W.cp
  have qp := W.qp
  have lp := W.lp
  unfold excess
  rw [div_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ exp (-(5*W.L)) * (exp W.L * exp (3*W.L)) := by
      have := W.four
      gcongr
    _ = exp (-W.L) := by rw [← exp_add,← exp_add]; congr 1; ring
    _ ≤ _ := q.trans ((le_mul_of_one_le_left qp.le W.coef).trans
      (le_mul_of_one_le_right (by positivity) W.logSize))

lemma error_floor (q : exp (-W.L) ≤ W.q) (err : exp (-(5*W.L)) ≤ ε) :
    exp (-(7*W.L)) ≤ W.q*ε/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  have h : (2:ℝ) ≤ exp W.L := by linarith [W.logSize,add_one_le_exp W.L]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [← exp_add,show -(7*W.L)+W.L = -W.L + -(5*W.L) by ring,exp_add]
  exact mul_le_mul q err (exp_pos _).le W.qp.le

lemma rare (q : exp (-W.L) ≤ W.q) (s : W.s ≤ exp W.L) (err : exp (-(5*W.L)) ≤ ε) :
    W.atom ≤ W.excess ∧ W.atom ≤ W.excess^2*(W.q*ε/2) := by
  have dl : exp (-(5*W.L)) ≤ W.excess := by linarith only [W.floor_price q s, W.dp]
  have h := le_mul_of_one_le_left W.lp.le W.sq
  constructor
  · exact le_trans (exp_le_exp.mpr (by linarith only [h,W.lp])) dl
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le dl 2)
    (W.error_floor q err) (exp_pos _).le (sq_nonneg _))
  unfold atom
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [h,W.lp]

/-- This threshold in the moment argument is deliberately larger
than the permitted atom. Its exact power of the base is essential. -/
def η := exp (-(9*W.s*W.L))*W.threshold^W.draws

lemma atom_le (q : exp (-W.L) ≤ W.q) : W.atom ≤ W.η := by
  have z : exp (-W.L) ≤ W.threshold := q.trans (by unfold threshold; linarith [W.dp])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le z W.draws) (exp_pos _).le)
  unfold atom
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have ru := le_self_pow₀ (W.logSize.trans W.rank) (show (2:ℕ) ≠ 0 by decide)
  linarith only [mul_le_mul_of_nonneg_right ru W.lp.le,
    mul_le_mul_of_nonneg_right W.depth.2 W.lp.le, mul_pos W.sp W.lp]

lemma small (q : exp (-W.L) ≤ W.q) (s : W.s ≤ exp W.L)
    (hr : (r:ℝ) ≤ W.s) (tn : 0 ≤ T) (tu : T ≤ exp W.L) :
    (4*T)^r * W.η ≤ W.excess/4 * W.threshold^W.draws := by
  unfold η
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg W.threshold_pos.le _)
  have a := mul_le_mul W.four tu tn (exp_pos _).le
  rw [← exp_add] at a
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a r)
    (exp_pos _).le).trans (le_trans ?_ (W.floor_price q s))
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hr W.lp.le,
    le_mul_of_one_le_left W.lp.le (W.logSize.trans W.rank)]

lemma moment_room {e : ℝ} (q : exp (-W.L) ≤ W.q) (s : W.s ≤ exp W.L)
    (ep : 0 < e) (hr : (r:ℝ) ≤ W.s) (np : 0 < n) (dn : 0 ≤ D)
    (cmp : D ≤ (e*n)*(W.threshold^r*exp (-(13*W.L)))) :
    D^(W.draws+1) < (e*n)^(W.draws+1)*
      (W.excess/4*W.threshold^W.draws)*W.η^r := by
  have tp := W.threshold_pos
  have z : exp (-W.L) ≤ W.threshold := q.trans (by unfold threshold; linarith [W.dp])
  have b : exp (-(13*W.L))^(W.draws+1) <
      (W.excess/4*W.threshold^W.draws)*exp (-(9*W.s*W.L))^r := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (mul_le_mul (W.floor_price q s)
      (pow_le_pow_left₀ (exp_pos _).le z W.draws) (by positivity) (by linarith [W.dp]))
      (pow_nonneg (exp_pos _).le r))
    rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_lt_exp,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right hr (mul_nonneg W.sp.le W.lp.le)
    linarith only [h,mul_le_mul_of_nonneg_right W.depth.1 W.lp.le,
      mul_nonneg (sq_nonneg W.s) W.lp.le,W.lp]
  refine lt_of_le_of_lt (pow_le_pow_left₀ dn cmp _) ?_
  rw [mul_pow,mul_pow (W.threshold^r),mul_assoc ((e*n)^(W.draws+1))]
  apply mul_lt_mul_of_pos_left _ (pow_pos (mul_pos ep np) _)
  unfold η
  rw [mul_pow,← mul_assoc (W.excess/4*W.threshold^W.draws),mul_comm _ ((W.threshold^W.draws)^r)]
  have a : (W.threshold^r)^(W.draws+1) ≤ (W.threshold^W.draws)^r := by
    rw [← pow_mul,← pow_mul,mul_comm W.draws r]
    exact pow_le_pow_of_le_one tp.le W.rates.2.2 (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right a (by positivity))
    (mul_lt_mul_of_pos_left b (by positivity))

lemma link_room (q : exp (-W.L) ≤ W.q) (s : W.s ≤ exp W.L) (err : exp (-(5*W.L)) ≤ ε)
    (hr : (r:ℝ) ≤ W.s) (np : 0 < n) (dn : 0 ≤ D)
    (cap : D ≤ n*W.threshold^r*exp (-(20*W.L))) :
    D^(W.draws+1) < (W.q*ε/2*n)^(W.draws+1)*
      (W.excess/4*W.threshold^W.draws)*W.η^r := by
  have tp := W.threshold_pos
  have ep := (exp_pos _).trans_le (W.error_floor q err)
  have cmp : D ≤ (W.q*ε/2*n)*(W.threshold^r*exp (-(13*W.L))) := by
    refine cap.trans ?_
    rw [show -(20*W.L) = -(7*W.L)+ -(13*W.L) by ring,exp_add]
    linarith only [mul_le_mul_of_nonneg_right (W.error_floor q err)
      (show 0 ≤ n*W.threshold^r*exp (-(13*W.L)) by positivity)]
  exact W.moment_room q s ep hr np dn cmp

lemma sample_size (hj : j < W.K) :
    0 < W.sample j ∧ W.schedule.clock j ≤ W.sample j*W.width ∧
      (W.sample j:ℝ) < W.schedule.clock j/W.width+1 := by
  have p : 0 < W.schedule.clock j := zero_lt_one.trans_le (W.schedule.range hj.le).1
  have w : 0 < W.width := W.schedule.width
  unfold sample
  exact ⟨Nat.ceil_pos.mpr (div_pos p w),(div_le_iff₀ w).mp (Nat.le_ceil _),
    Nat.ceil_lt_add_one (div_pos p w).le⟩

lemma tuple_cost {a b : ℝ} (hj : j < W.K) (err : exp (-(5*W.L)) ≤ ε)
    (active : 1000*W.s^2*W.L ≤ W.schedule.clock j)
    (an : 0 ≤ a) (au : a ≤ exp (20*W.s*W.L))
    (bl : exp (W.schedule.clock j-20*W.s*W.L) ≤ b) :
    2*a^W.sample j ≤ W.atom*(b*ε) := by
  have m : (2:ℝ) ≤ exp W.L := by linarith only [W.logSize,add_one_le_exp W.L]
  refine (mul_le_mul m (pow_le_pow_left₀ an au _) (pow_nonneg an _) (exp_pos _).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul bl err (exp_pos _).le ((exp_pos _).le.trans bl)) (exp_pos _).le))
  unfold atom
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  have h := (mul_lt_mul_of_pos_right (W.sample_size hj).2.2
    (show 0 < W.width from W.schedule.width))
  rw [add_mul,div_mul_cancel₀ _ (show 0 < W.width from W.schedule.width).ne'] at h
  unfold width at h
  have sl := mul_le_mul_of_nonneg_right
    (le_self_pow₀ (W.logSize.trans W.rank) (show (2:ℕ) ≠ 0 by decide)) W.lp.le
  linarith only [h,active,sl,le_mul_of_one_le_left W.lp.le W.sq,W.lp]

end Discard.CenteredHits.Scale
