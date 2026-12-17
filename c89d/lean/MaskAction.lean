module
public import Canonical
meta import Canonical
meta import FastScore
meta import FastJoint

/- The same relabelling acts on all four masks. The seven positions
are the source of the action, including when a report is suppressed. -/
@[expose] public section
namespace Comparison.Relabel
open Numeric Marks

abbrev M := Fin 128
abbrev I := Fin 7

def bits (x : M) (i : I) : Bool := digit x.val i.val == 1
def pack (f : I → Bool) : ℕ :=
  (List.ofFn fun i => if f i then 2^i.val else 0).sum

theorem coding :
    (∀ f : I → Bool, pack f < 128 ∧
       ∀ i : I, digit (pack f) i.val = (if f i then 1 else 0)) ∧
    (∀ x : M, pack (bits x) = x.val ∧
       (∀ i : I, digit x.val i.val = if bits x i then 1 else 0) ∧
       count x.val = ∑ i : I, digit x.val i.val) := by native_decide

def encode (f : I → Bool) : M := ⟨pack f,(coding.1 f).1⟩
@[simp] theorem decode (f : I → Bool) : bits (encode f) = f := by
  funext i
  unfold bits encode
  simp only [(coding.1 f).2 i]
  cases f i <;> rfl

theorem ext {x y : M} (e : bits x = bits y) : x = y := by
  apply Fin.ext
  rw [← (coding.2 x).1,← (coding.2 y).1,e]

def act (p : Small) (x : M) := encode (bits x ∘ p)

@[simp] theorem act_bits (p : Small) (x : M) (i : I) :
    bits (act p x) i = bits x (p i) := by simp [act]

theorem digit_act (p : Small) (x : M) (i : I) :
    digit (act p x).val i.val = digit x.val (p i).val := by
  rw [(coding.2 _).2.1,(coding.2 x).2.1,act_bits]

@[simp] theorem act_one (x : M) : act 1 x = x := by
  apply ext; funext i; rw [act_bits]; rfl

theorem act_mul (p q : Small) (x : M) : act (p*q) x = act q (act p x) := by
  apply ext; funext i; simp

theorem move_act (p : Small) (x : M) : Direct.move p x.val = (act p x).val := by
  have h : x.val ≠ 128 := by omega
  simp only [Direct.move,beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false,
    act,encode,pack,Function.comp_apply]
  congr 2
  funext i
  rw [(coding.2 x).2.1]
  split <;> simp_all

@[simp] theorem count_act (p : Small) (x : M) : count (act p x).val = count x.val := by
  rw [(coding.2 _).2.2,(coding.2 x).2.2]
  simp only [digit_act]
  exact Equiv.sum_comp p (fun i : I => digit x.val i.val)

@[simp] theorem hits_act (p : Small) (x : M) :
    Witness.hits (act p x).val = Witness.hits x.val := by simp [Witness.hits]

def overlap (x y : M) := count (x.val &&& y.val)
def common (x y : M) := count ((127-x.val) &&& (127-y.val))

theorem intersections : ∀ x y : M,
    overlap x y = (∑ i : I, digit x.val i.val * digit y.val i.val) ∧
    common x y = (∑ i : I, (1-digit x.val i.val) * (1-digit y.val i.val)) := by
  native_decide

@[simp] theorem overlap_act (p : Small) (x y : M) :
    overlap (act p x) (act p y) = overlap x y := by
  rw [(intersections _ _).1,(intersections x y).1]
  simp only [digit_act]
  exact Equiv.sum_comp p (fun i : I => digit x.val i.val * digit y.val i.val)

@[simp] theorem common_act (p : Small) (x y : M) :
    common (act p x) (act p y) = common x y := by
  rw [(intersections _ _).2,(intersections x y).2]
  simp only [digit_act]
  exact Equiv.sum_comp p (fun i : I => (1-digit x.val i.val)*(1-digit y.val i.val))

theorem sent_table : ∀ x : M, (count x.val = 7 ↔ x.val = 127) ∧
    ∃ i : Fin 31, Direct.mask i = sent x.val := by native_decide

theorem sent_act (p : Small) (x : M) :
    sent (act p x).val = Direct.move p (sent x.val) := by
  have e : (act p x).val = 127 ↔ x.val = 127 := by
    rw [← (sent_table _).1,count_act,(sent_table x).1]
  simp only [sent,count_act,bne_iff_ne,ne_eq,e,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rfl
  · exact (move_act p x).symm

end Comparison.Relabel
