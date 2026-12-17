module
public import Seven89
public import FastEight
meta import Seven89
meta import FastEight

@[expose] public section
namespace Comparison.Eight
open Flags Gram Cover89

def layout0 : Layout (Fin 8) 0 4 where
  order := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  key := fun a =>
    (if a (.inr 0) (.inr 1) then 1 else 0) +
    (if a (.inr 0) (.inr 2) then 2 else 0) +
    (if a (.inr 1) (.inr 2) then 4 else 0) +
    (if a (.inr 0) (.inr 3) then 8 else 0) +
    (if a (.inr 1) (.inr 3) then 16 else 0) +
    (if a (.inr 2) (.inr 3) then 32 else 0)

def layout2 : Layout (Fin 8) 2 3 where
  order := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  key := fun a =>
    (if a (.inl 0) (.inl 1) then 1 else 0) +
    (if a (.inl 0) (.inr 0) then 2 else 0) +
    (if a (.inl 1) (.inr 0) then 4 else 0) +
    (if a (.inl 0) (.inr 1) then 8 else 0) +
    (if a (.inl 1) (.inr 1) then 16 else 0) +
    (if a (.inr 0) (.inr 1) then 32 else 0) +
    (if a (.inl 0) (.inr 2) then 64 else 0) +
    (if a (.inl 1) (.inr 2) then 128 else 0) +
    (if a (.inr 0) (.inr 2) then 256 else 0) +
    (if a (.inr 1) (.inr 2) then 512 else 0)

def layout4 : Layout (Fin 8) 4 2 where
  order := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  key := fun a =>
    (if a (.inl 0) (.inl 1) then 1 else 0) +
    (if a (.inl 0) (.inl 2) then 2 else 0) +
    (if a (.inl 1) (.inl 2) then 4 else 0) +
    (if a (.inl 0) (.inl 3) then 8 else 0) +
    (if a (.inl 1) (.inl 3) then 16 else 0) +
    (if a (.inl 2) (.inl 3) then 32 else 0) +
    (if a (.inl 0) (.inr 0) then 64 else 0) +
    (if a (.inl 1) (.inr 0) then 128 else 0) +
    (if a (.inl 2) (.inr 0) then 256 else 0) +
    (if a (.inl 3) (.inr 0) then 512 else 0) +
    (if a (.inl 0) (.inr 1) then 1024 else 0) +
    (if a (.inl 1) (.inr 1) then 2048 else 0) +
    (if a (.inl 2) (.inr 1) then 4096 else 0) +
    (if a (.inl 3) (.inr 1) then 8192 else 0) +
    (if a (.inr 0) (.inr 1) then 16384 else 0)

def layout6 : Layout (Fin 8) 6 1 where
  order := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  key := fun a =>
    (if a (.inl 0) (.inl 1) then 1 else 0) +
    (if a (.inl 0) (.inl 2) then 2 else 0) +
    (if a (.inl 1) (.inl 2) then 4 else 0) +
    (if a (.inl 0) (.inl 3) then 8 else 0) +
    (if a (.inl 1) (.inl 3) then 16 else 0) +
    (if a (.inl 2) (.inl 3) then 32 else 0) +
    (if a (.inl 0) (.inl 4) then 64 else 0) +
    (if a (.inl 1) (.inl 4) then 128 else 0) +
    (if a (.inl 2) (.inl 4) then 256 else 0) +
    (if a (.inl 3) (.inl 4) then 512 else 0) +
    (if a (.inl 0) (.inl 5) then 1024 else 0) +
    (if a (.inl 1) (.inl 5) then 2048 else 0) +
    (if a (.inl 2) (.inl 5) then 4096 else 0) +
    (if a (.inl 3) (.inl 5) then 8192 else 0) +
    (if a (.inl 4) (.inl 5) then 16384 else 0) +
    (if a (.inl 0) (.inr 0) then 32768 else 0) +
    (if a (.inl 1) (.inr 0) then 65536 else 0) +
    (if a (.inl 2) (.inr 0) then 131072 else 0) +
    (if a (.inl 3) (.inr 0) then 262144 else 0) +
    (if a (.inl 4) (.inr 0) then 524288 else 0) +
    (if a (.inl 5) (.inr 0) then 1048576 else 0)

def reverse {t m : ℕ} (l : Layout (Fin 8) t m) : Layout (Fin 8) t m :=
  {l with key := fun a => l.key (fun i j => !(a i j))}

def ordered (A B C D : Lookup) (a : G 8) : ℤ :=
  10^24 * (if Seven.complete 6 2 a true then 1 else 0) -
    A.fn (pickL layout0 a) (pickR layout0 a) -
    B.fn (pickL layout2 a) (pickR layout2 a) -
    C.fn (pickL layout4 a) (pickR layout4 a) -
    D.fn (pickL layout6 a) (pickR layout6 a)

def both (d : Data) (a : G 8) : ℤ :=
  let f := ordered d.a.prepare d.b.prepare d.c.prepare d.d.prepare
  f a + f (fun i j => !(a i j)) - 8280981029 * 4000000000

def perms := (orders 8).map Vector.ofFn
def total (f : G 8 → ℤ) (g : ℕ) : ℤ :=
  (perms.map fun σ => f (pull (graph 8 g) σ.get)).sum

theorem batch_eq (p : ℕ → Bool) (n : ℕ) (xs : List ℕ) :
    batch p n xs = xs.all p := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [batch,join,Task.spawn,ih]
    rw [← List.all_append,List.take_append_drop]

theorem grid_eq (g : ℕ) (i j : Fin 8) : ((grid g).get i).get j = graph 8 g i j := by
  simp [grid,Vector.get]
  rfl

set_option maxHeartbeats 4000000 in
theorem compiled_eq (d : Data) (xs : List ℕ) :
    check8 d perms xs = xs.all (fun g => decide (0 ≤ total (both d) g)) := by
  simp only [check8,batch_eq,grid_eq]
  rfl

noncomputable section
open Catalogue
def family (d : Data) :=
  rows d.a layout0 (10^12) ++ rows d.b layout2 (10^12) ++
  rows d.c layout4 (10^12) ++ rows d.d layout6 (10^12)

def flipped (d : Data) :=
  rows d.a (reverse layout0) (10^12) ++ rows d.b (reverse layout2) (10^12) ++
  rows d.c (reverse layout4) (10^12) ++ rows d.d (reverse layout6) (10^12)

theorem flip_eq (d : Data) (a : G 8) : sos (flipped d) a = sos (family d) (inv a) := by
  simp only [flipped,family,sos_append,sos_eq]
  rfl

theorem ordered_eq (d : Data) (a : G 8) :
    (ordered d.a.prepare d.b.prepare d.c.prepare d.d.prepare a : ℝ) =
      10^24 * (firstClique 6 2 a - sos (family d) a) := by
  simp only [family,sos_append,sos_eq,ordered,Int.cast_sub,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat,Seven.complete_eq,Table.kernel]
  ring

theorem both_eq (d : Data) (a : G 8) :
    (both d a : ℝ) = 10^24 * (six a - sos (family d ++ flipped d) a) := by
  simp only [both,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,ordered_eq,
    six,Box89.D,sos_append,flip_eq,show inv a = (fun i j => !(a i j)) from rfl]
  ring

theorem total_eq (f : G 8 → ℤ) (g : ℕ) :
    total f g = ∑ σ : Equiv.Perm (Fin 8), f (pull (graph 8 g) σ) := by
  rw [total,perms,List.map_map,← orders_eq 8 (fun σ => f (pull (graph 8 g) σ))]
  congr 1
  apply List.map_congr_left
  intro σ _
  have h : (Vector.ofFn σ).get = σ := by
    funext i; simp [Vector.get]; rfl
  simp [h]

theorem valid {d : Data} (ok : check8 d perms (reps 8).toList) :
    OnReps (reps 8) six := by
  rw [compiled_eq] at ok
  refine ⟨family d ++ flipped d,?_⟩
  intro j hj
  let g := (reps 8)[j]?.getD 0
  have hm : g ∈ (reps 8).toList := by
    unfold g; rw [Array.getElem?_eq_getElem hj]; simp
  have a := of_decide_eq_true (List.all_eq_true.mp ok g hm)
  rw [total_eq] at a
  have b := Int.cast_nonneg (R := ℝ) a
  rw [Int.cast_sum] at b
  simp only [both_eq,← Finset.mul_sum] at b
  exact nonneg_of_mul_nonneg_right b (by norm_num)

end
end Comparison.Eight
