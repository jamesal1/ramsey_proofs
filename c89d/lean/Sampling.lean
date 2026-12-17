module
public import Mass
public import Box89

/- Sampling identities for a finite symmetric colour kernel. All sums are
   over labels, rather than injective positions. The two roots need not
   have distinct labels. -/
@[expose] public noncomputable section
namespace Comparison.Sampling
open Box89 Forms Data89

variable {α : Type} [Fintype α]

structure Kernel (W : α → α → ℝ) : Prop where
  symm : Sym W
  lo : ∀ i j, 0 ≤ W i j
  hi : ∀ i j, W i j ≤ 1

omit [Fintype α] in
theorem Kernel.flip {W : α → α → ℝ} (w : Kernel W) : Kernel (opp W) :=
  ⟨opp_sym w.symm, fun i j => sub_nonneg.mpr (w.hi i j),
    fun i j => sub_le_self 1 (w.lo i j)⟩

def mass (p : α → ℝ) := ∑ i, p i
def degree (W : α → α → ℝ) (p : α → ℝ) (s : α) := mass (pin W p s)
def both (W : α → α → ℝ) (p : α → ℝ) (s t : α) := pin W (pin W p s) t
def cross (W : α → α → ℝ) (p : α → ℝ) (s t : α) := pin (opp W) (pin W p s) t
def common (W : α → α → ℝ) (p : α → ℝ) (s t : α) := mass (both W p s t)
def mixed (W : α → α → ℝ) (p : α → ℝ) (s t : α) := mass (cross W p s t)

theorem decompose (W : α → α → ℝ) (p : α → ℝ) (s t : α) :
    common W p s t + mixed W p s t = degree W p s := by
  unfold common mixed degree mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold both cross pin opp
  ring

theorem deg_flip {p : α → ℝ} (hp : Law p) (W : α → α → ℝ) (s : α) :
    degree (opp W) p s = 1-degree W p s := by
  simp only [degree,mass,pin,opp,mul_sub,mul_one,Finset.sum_sub_distrib,hp.2]

theorem mixed_flip (W : α → α → ℝ) (p : α → ℝ) (s t : α) :
    mixed (opp W) p t s = mixed W p s t := by
  unfold mixed mass
  apply Finset.sum_congr rfl
  intro i _
  unfold cross pin opp
  ring

theorem K_scale (W : α → α → ℝ) (p : α → ℝ) (b : ℝ) (n : ℕ) :
    K W (fun x => b*p x) n = b^n * K W p n := by
  induction n generalizing p with
  | zero => simp [K]
  | succ n ih =>
    rw [K,K, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have q : pin W (fun x => b*p x) i = fun x => b * pin W p i x := by
      funext x; simp [pin,mul_assoc]
    rw [q,ih,pow_succ]
    ring

theorem normalized {p : α → ℝ} (hp : Law p) (q : α → ℝ) (hq : ∀ i, 0 ≤ q i) :
    ∃ r, Law r ∧ ∀ W n, K W q n = mass q ^ n * K W r n := by
  suffices ∃ r, Law r ∧ q = fun i => mass q * r i by
    obtain ⟨r,hr,e⟩ := this
    refine ⟨r,hr,fun W n => ?_⟩
    exact (congrArg (fun f => K W f n) e).trans (K_scale W r _ n)
  have m : 0 ≤ mass q := Finset.sum_nonneg (fun i _ => hq i)
  rcases m.eq_or_lt with h | h
  · refine ⟨p,hp,?_⟩
    funext i
    have z := Finset.single_le_sum (f := q) (fun i _ => hq i) (Finset.mem_univ i)
    change q i ≤ mass q at z
    rw [← h, zero_mul]
    exact le_antisymm (z.trans h.ge) (hq i)
  refine ⟨fun i => q i / mass q, ⟨fun i => div_nonneg (hq i) m, ?_⟩, ?_⟩
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ h.ne'
  · funext i; exact (mul_div_cancel₀ _ h.ne').symm

variable {W : α → α → ℝ} {p : α → ℝ}

omit [Fintype α] in
theorem pin_nn (w : Kernel W) (hp : ∀ i, 0 ≤ p i) (s i : α) :
    0 ≤ pin W p s i := mul_nonneg (hp _) (w.lo _ _)

theorem K_nn (w : Kernel W) (hp : ∀ i, 0 ≤ p i) (n : ℕ) : 0 ≤ K W p n := by
  induction n generalizing p with
  | zero => simp [K]
  | succ n ih =>
    rw [K]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (ih (pin_nn w hp i))

theorem range (w : Kernel W) (hp : Law p) (s t : α) :
    0 ≤ common W p s t ∧ 0 ≤ mixed W p s t ∧ degree W p s ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => pin_nn w (pin_nn w hp.1 s) t i,
    Finset.sum_nonneg fun i _ => pin_nn w.flip (pin_nn w hp.1 s) t i, ?_⟩
  exact (Finset.sum_le_sum (fun i _ =>
    mul_le_of_le_one_right (hp.1 i) (w.hi s i))).trans hp.2.le

-- The three published small-order inequalities on arbitrary laws.
structure Inputs (W : α → α → ℝ) : Prop where
  five : ∀ p, Law p → A ≤ K W p 5 + K (opp W) p 7
  twice : ∀ p, Law p → B ≤ K W p 5 + 2*K (opp W) p 7
  six : ∀ p, Law p → D ≤ mono W p 6

def commonCharge (W : α → α → ℝ) (p : α → ℝ) (s t : α) :=
  let q := both W p s t
  P (degree W p s) (mixed W p s t) * K W q 5 + beta (mass q) * K (opp W) q 7

def mixedCharge (W : α → α → ℝ) (p : α → ℝ) (s t : α) :=
  Q weight (degree W p s) (mixed W p s t) * mono W (cross W p s t) 6

-- In the nested count, blue contributions have one extra normalized draw.
def nestedCharge (W : α → α → ℝ) (p : α → ℝ) (s t : α) :=
  let q := both W p s t
  let r := cross W p s t
  let d := degree W p s
  mass q * K W q 5 + L / d * K (opp W) q 7 +
    K W r 6 + L * (mass r / d) * K (opp W) r 6

theorem mixed_bound (w : Kernel W) (hp : Law p) (h : Inputs W) (s t : α)
    (hg : 0 ≤ Q weight (degree W p s) (mixed W p s t)) :
    D * mixed W p s t ^ 6 * Q weight (degree W p s) (mixed W p s t) ≤
      mixedCharge W p s t := by
  obtain ⟨r,hr,e⟩ := normalized hp (cross W p s t) (pin_nn w.flip (pin_nn w hp.1 s) t)
  rw [mixedCharge,mono,e W 6,e (opp W) 6,← mul_add, mul_comm D,mul_comm _ (Q _ _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.six _ hr)
    (pow_nonneg (range w hp s t).2.1 6)) hg

theorem common_bound (w : Kernel W) (hp : Law p) (h : Inputs W) (s t : α) :
    let a := common W p s t
    a^5 * envelope A B (P (degree W p s) (mixed W p s t)) (a^2*beta a) ≤
      commonCharge W p s t := by
  obtain ⟨r,hr,e⟩ := normalized hp (both W p s t) (pin_nn w (pin_nn w hp.1 s) t)
  obtain ⟨ha,hh,hd⟩ := range w hp s t
  have hb : 0 ≤ beta (common W p s t) := by
    unfold beta; linarith [decompose W p s t]
  have hP : 0 ≤ P (degree W p s) (mixed W p s t) := by unfold P; positivity
  have aux := common_cost ha hP hb (K_nn w hr.1 5) (K_nn w.flip hr.1 7)
    (h.five _ hr) (h.twice _ hr)
  dsimp only [commonCharge]
  rw [e W 5, e (opp W) 7]
  apply aux.trans
  unfold common
  exact le_of_eq (by ring)

def inner (d u : ℝ) :=
  (d*u)^6 * envelope A B 1 (L*u) + D*(d*(1-u))^6 * min 1 (L*(1-u))

theorem nested_bound (w : Kernel W) (hp : Law p) (h : Inputs W) (s t : α)
    {d u : ℝ} (hd : d = degree W p s) (ha : d*u = common W p s t)
    (hh : d*(1-u) = mixed W p s t) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    inner d u ≤ nestedCharge W p s t := by
  obtain ⟨r,hr,e⟩ := normalized hp (both W p s t) (pin_nn w (pin_nn w hp.1 s) t)
  obtain ⟨q,hq,f⟩ := normalized hp (cross W p s t) (pin_nn w.flip (pin_nn w hp.1 s) t)
  have aux := inner_cost hu hu' (show 0 ≤ L by unfold L; norm_num)
    (K_nn w hr.1 5) (K_nn w.flip hr.1 7) (K_nn w hq.1 6) (K_nn w.flip hq.1 6)
    (h.five _ hr) (h.twice _ hr) (h.six _ hq)
  have bound := mul_le_mul_of_nonneg_left aux (show 0 ≤ d^6 by positivity)
  dsimp only [nestedCharge,inner]
  rw [e W 5, e (opp W) 7, f W 6, f (opp W) 6]
  unfold common at ha
  unfold mixed at hh
  rw [← ha, ← hh, ← hd]
  by_cases h0 : d = 0
  · simp [h0]
  have rewrite₁ : L/d * ((d*u)^7*K (opp W) r 7) = d^6*(L*u^7*K (opp W) r 7) := by
    field_simp
  have rewrite₂ : d*(1-u)/d = 1-u := by field_simp
  rw [rewrite₁,rewrite₂]
  linarith only [bound]

def moments (d h : ℝ) := Q moment0 d h + Q moment1 d h

def charge (W : α → α → ℝ) (p : α → ℝ) (s t : α) :=
  κ/c * nestedCharge W p s t + mixedCharge W p s t + commonCharge W p s t

theorem charged (w : Kernel W) (hp : Law p) (h : Inputs W) (s t : α) :
    let d := degree W p s
    let m := mixed W p s t
    moments d m + N d m - 49/100*margin ≤ 10^8 * charge W p s t := by
  obtain ⟨ha,hh,hd⟩ := range w hp s t
  let d := degree W p s
  let a := common W p s t
  let u := a/d
  have e : a + mixed W p s t = d := decompose _ _ _ _
  have d0 : 0 ≤ d := e ▸ add_nonneg ha hh
  have au : d*u = a := by
    rcases d0.eq_or_lt with h0 | h0
    · rw [← h0,zero_mul]; change 0 = a; change 0 ≤ a at ha; linarith
    exact mul_div_cancel₀ a h0.ne'
  have hm : d*(1-u) = mixed W p s t := by linarith
  have hu : 0 ≤ u := div_nonneg ha d0
  have hu' : u ≤ 1 := by
    rcases d0.eq_or_lt with h0 | h0
    · simp [u,← h0]
    exact (div_le_iff₀ h0).mpr (by linarith)
  obtain ⟨hg,hf⟩ := continuous_bound d0 hd hu hu'
  rw [hm] at hg
  have lo := add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left (nested_bound w hp h s t rfl au hm hu hu')
        (show 0 ≤ κ/c by unfold κ c; norm_num))
      (mixed_bound w hp h s t hg)) (common_bound w hp h s t)
  dsimp only [inner] at lo
  dsimp only [F] at hf
  rw [au,hm] at hf lo
  dsimp only [charge, moments]
  change 0 ≤ common W p s t at ha
  dsimp only [d,a] at hf lo
  linarith only [hf,lo]

theorem positive_K (w : Kernel W) (hp : ∀ x, 0 ≤ p x) (s : α)
    (hs : 0 < p s) (he : 0 < W s s) (n : ℕ) : 0 < K W p n := by
  induction n generalizing p with
  | zero => simp [K]
  | succ n ih =>
    rw [K]
    exact lt_of_lt_of_le (mul_pos hs (ih (pin_nn w hp s) (mul_pos hs he)))
      (Finset.single_le_sum (f := fun i => p i * K W (pin W p i) n)
        (fun i _ => mul_nonneg (hp i) (K_nn w (pin_nn w hp i) _)) (Finset.mem_univ s))

theorem mono_pos (w : Kernel W) (hp : Law p) (n : ℕ) : 0 < mono W p n := by
  obtain ⟨s,hs⟩ : ∃ i, 0 < p i := by
    by_contra! h
    have e : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith [hp.2]
  unfold mono
  rcases (w.lo s s).eq_or_lt with h|h
  · exact add_pos_of_nonneg_of_pos (K_nn w hp.1 n)
      (positive_K w.flip hp.1 s hs (by unfold opp; linarith) n)
  exact add_pos_of_pos_of_nonneg (positive_K w hp.1 s hs h n) (K_nn w.flip hp.1 n)

end Comparison.Sampling
