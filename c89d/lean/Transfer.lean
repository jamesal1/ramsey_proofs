module
public import TransitionRead

@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

open Sampling Local89

def frame : Tests.Two ⊕ Fin 8 → Vertex :=
  p_transfer ∘ mix empty id ∘ bindPos ∘ bindPos ∘
    Sum.map id (fun j => finSumFinEquiv (Sum.inl j : Fin 8 ⊕ Fin 1))

def window (a : Host) := sub (bit a) frame

theorem frame_pos (i : Fin 6) :
    frame (.inr (front 2 i)) = front7 i.succ := by fin_cases i <;> rfl

theorem window_tone (a : Host) (i : Bool) (x y) :
    tone i (window a) x y = tone i (bit a) (frame x) (frame y) := by cases i <;> rfl

theorem transfer_window (a : Host) : evaluate Support.transfer (pull a p_transfer) =
    crossEdge a 0 0 * ((tTest true (window a) + tTest false (window a))*1) := by rfl

def Scene.fee (F : Scene) (b : Bool) (i : I) :=
  pay (row (idx b (Witness.hits (F.mask 0).val - (D (F.mask 0) i).val)))
    ((D (F.mask 1) i).val + 2*(F.edge 0 1).val)
    ((D (F.mask 2) i).val + 2*(F.edge 0 2).val)

def Scene.atRoot (F : Scene) (i : I) :=
  F.fee ((D (F.mask 0) i).val == 1) i

variable {a : Host} {b : Bool} {F : Scene} (h : Shows a b F)
include h

theorem test_off (i : Bool) (ne : i ≠ b) : tTest i (window a) = 0 := by
  by_contra he
  have e := track_fits (m := 2) 6 _ _ _ (show track i 6 (restrict (unit Two) Tests.s i)
      Tests.t (fun k => uTest i (row (idx i k))) (window a) ≠ 0 from he)
  have bad := e.edge 0 1 (by decide)
  rw [window_tone,frame_pos,frame_pos,tone_front h.front _ _ _ (by decide),
    ite_eq_right ne] at bad
  exact bad rfl

theorem test_on : tTest b (window a) = (F.fee b 0 : ℝ) / 10^12 := by
  have pin (u : Fin 6) : restrict (unit Two) Tests.s b
      (sub (window a) (extend Sum.inl (.inr (front 2 u)))) = 1 := by
    have e : tone b (window a) (.inl Tests.s) (.inr (front 2 u)) = 1 := by
      rw [window_tone,frame_pos]
      exact (tone_front h.front b 0 u.succ (Fin.succ_pos _).ne).trans (ite_eq_left rfl)
    rw [restrict,unit,one_mul]
    cases b <;> exact e
  have edges (u v : Fin 6) (ne : u < v) :
      tone b (window a) (.inr (front 2 u)) (.inr (front 2 v)) = 1 := by
    rw [window_tone,frame_pos,frame_pos,tone_front h.front _ _ _
      (Fin.succ_lt_succ_iff.mpr ne).ne,ite_eq_left rfl]
  have hits (u : Fin 6) :
      tone b (window a) (.inl Tests.t) (.inr (front 2 u)) =
        ((D (F.mask 0) u.succ).val : ℝ) := by
    rw [window_tone,frame_pos]
    exact rev_tone h 0 u.succ
  unfold tTest
  rw [track_point _ _ _ _ _ _ (fun u => (D (F.mask 0) u.succ).val)
    pin edges hits (fun u => Nat.le_of_lt_succ (D _ _).isLt),D_sum]
  apply read_u b _ _ (D (F.mask 1) 0) (F.edge 0 1) (D (F.mask 2) 0) (F.edge 0 2)
  · cases b <;> exact cross_tone h 0 1
  · cases b <;> exact link_tone h (u := 0) (v := 1) (by decide)
  · cases b <;> exact cross_tone h 0 2
  · cases b <;> exact link_tone h (u := 0) (v := 2) (by decide)

theorem transfer_one : evaluate Support.transfer (pull a p_transfer) =
    (if b then H (F.mask 0) 0 else 1-H (F.mask 0) 0) * ((F.fee b 0 : ℝ) / 10^12) := by
  rw [transfer_window,gate_tone h,mul_one]
  cases b
  · rw [test_off h true (by decide),test_on h,zero_add]
  · rw [test_off h false (by decide),test_on h,add_zero]

theorem transfer_both : evaluate Support.transfer (pull a p_transfer) +
    evaluate Support.transfer (pull (inv a) p_transfer) = (F.atRoot 0 : ℝ) / 10^12 := by
  rw [transfer_one h,transfer_one (flipped h),Scene.atRoot]
  change (if b then ((D (F.mask 0) 0).val:ℝ) else 1-((D (F.mask 0) 0).val:ℝ)) * _ +
    (if !b then ((D (F.mask 0) 0).val:ℝ) else 1-((D (F.mask 0) 0).val:ℝ)) * _ = _
  generalize D (F.mask 0) 0 = d
  cases b <;> fin_cases d <;> norm_num

end Comparison.Relabel
