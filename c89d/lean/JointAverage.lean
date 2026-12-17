module
public import SortMask
meta import SortMask
meta import FastScore

/- For a fixed ordering, average over all labellings preserving the
prefix. Conjugation transports that average to the canonical prefix.
A second average removes the choice of ordering. -/
@[expose] public noncomputable section
namespace Comparison.Relabel
open Numeric Marks Witness Finset

def stab (y z : M) := Direct.stabilizer y.val z.val

theorem mem_stab (y z : M) (p : Small) :
    p ∈ stab y z ↔ act p y = y ∧ act p z = z := by
  simp only [stab,Direct.stabilizer,mem_filter,mem_univ,true_and,Direct.legal,
    Bool.and_eq_true,beq_iff_eq,move_act,Fin.val_inj]

theorem conj (y z : M) (t p : Small) (hp : p ∈ stab y z) :
    t⁻¹*p*t ∈ stab (act t y) (act t z) := by
  obtain ⟨hy,hz⟩ := (mem_stab _ _ _).mp hp
  rw [mem_stab,← act_mul,← act_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
    act_mul,act_mul,hy,hz]
  exact ⟨rfl,rfl⟩

theorem transport (y z : M) (t : Small) (f : Small → ℤ) :
    ∑ p ∈ stab y z, f (p*t) = ∑ q ∈ stab (act t y) (act t z), f (t*q) := by
  refine sum_bij' (fun p _ => t⁻¹*p*t) (fun q _ => t*q*t⁻¹) (conj y z t)
    ?_ ?_ ?_ ?_
  · intro q hq
    have h := conj _ _ t⁻¹ q hq
    simpa only [inv_inv,← act_mul,mul_inv_cancel,act_one] using h
  · intro p _; simp [mul_assoc]
  · intro q _; simp [mul_assoc]
  · intro p _; simp [← mul_assoc]

theorem card_stab (y z : M) (t : Small) :
    (stab y z).card = (stab (act t y) (act t z)).card := by
  simpa using transport y z t (fun _ => 1)

def lab (y z : M) (p : Small) : Small := p * sortBy (act p y) (act p z)

theorem lab_prefix (y z : M) (p : Small) :
    prefixMasks (hits y.val) (hits z.val) (overlap y z) =
      ((act (lab y z p) y).val, (act (lab y z p) z).val) := by
  have h := sorted_prefix (act p y) (act p z)
  simp only [hits_act,overlap_act,← act_mul] at h
  exact h

theorem lab_stab (y z : M) (p q : Small) (hq : q ∈ stab y z) :
    lab y z (q*p) = q*lab y z p := by
  obtain ⟨hy,hz⟩ := (mem_stab _ _ _).mp hq
  rw [lab,act_mul,act_mul,hy,hz,mul_assoc]
  rfl

def directEntry (b : ℕ) (w r : M) (l m : Fin 4) (p : Small) : ℤ :=
  matrix 4 b (4*masks.idxOf (sent (act p w).val)+l.val)
    (4*masks.idxOf (sent (act p r).val)+m.val)

def query (y z w r : M) (e : Fin 2) (l m : Fin 4) : ℤ :=
  jointPay scores.shared y.val z.val w.val r.val (hits y.val) (hits z.val) (overlap y z)
    e.val l.val m.val

def weight (y z : M) : ℤ := if hits y.val == hits z.val then 1 else 2

theorem prefix_average (y z w r : M) (e : Fin 2) (l m : Fin 4)
    (hb : block y z e.val < 20) (p : Small) :
    ((stab y z).card : ℤ) * query y z w r e l m =
    weight y z * (Z/10^24) *
      ∑ q ∈ stab y z, directEntry (block y z e.val) w r l m (lab y z (q*p)) := by
  let t := lab y z p
  let f := directEntry (block y z e.val) w r l m
  have hsum : ∑ q ∈ stab y z, f (lab y z (q*p)) =
      ∑ q ∈ stab (act t y) (act t z), f (t*q) :=
    (sum_congr rfl (fun q hq => congrArg f (lab_stab y z p q hq))).trans (transport y z t f)
  obtain ⟨i,hi⟩ := (sent_table (act t w)).2
  obtain ⟨j,hj⟩ := (sent_table (act t r)).2
  have h := Direct.canonical ((sorted y z).2.2.2 e hb) i j l m
  rw [lab_prefix y z p] at h
  have hc := h.2
  change ((stab (act t y) (act t z)).card : ℤ) *
    jointPay scores.shared (act t y).val (act t z).val (Direct.mask i) (Direct.mask j)
      (hits y.val) (hits z.val) (overlap y z) e.val l.val m.val =
      weight y z * (Z/10^24) * ∑ q ∈ stab (act t y) (act t z),
        matrix 4 (block y z e.val) (Direct.col q i l) (Direct.col q j m) at hc
  have sid : ∀ x : M, sent (sent x.val) = sent x.val := by native_decide
  simp only [Direct.col,hi,hj,← sent_act,← act_mul,jointPay,sid,key_eq] at hc
  change _ = weight y z * (Z/10^24) * ∑ q ∈ stab y z, f (lab y z (q*p))
  rw [hsum,card_stab y z t]
  exact hc

theorem double_count (y z : M) (f : Small → ℤ) (a d : ℤ)
    (h : ∀ p, ((stab y z).card : ℤ) * a = d * ∑ q ∈ stab y z, f (q*p)) :
    5040 * a = d * ∑ p, f p := by
  have b : (stab y z).Nonempty := ⟨1,by simp [mem_stab]⟩
  have hp : (0:ℤ) < (stab y z).card := by exact_mod_cast card_pos.mpr b
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => h p)
  have eq (q : Small) : ∑ p : Small, f (q*p) = ∑ p, f p :=
    Equiv.sum_comp (Equiv.mulLeft q) f
  rw [← Finset.mul_sum _ _ d,Finset.sum_comm (s := Finset.univ) (t := stab y z)] at hs
  simp only [eq,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at hs
  norm_num [Nat.factorial] at hs
  apply mul_left_cancel₀ hp.ne'
  linear_combination hs

theorem joint_average (y z w r : M) (e : Fin 2) (l m : Fin 4)
    (hb : block y z e.val < 20) :
    5040 * query y z w r e l m = weight y z * (Z/10^24) *
      ∑ p : Small, directEntry (block y z e.val) w r l m (lab y z p) :=
  double_count y z (fun p => directEntry (block y z e.val) w r l m (lab y z p))
    _ _ (prefix_average y z w r e l m hb)

#print axioms joint_average
end Comparison.Relabel
