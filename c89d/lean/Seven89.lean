module
public import Gram89
meta import Gram89

@[expose] public section
namespace Comparison.Seven
open Flags Gram Cover89

def layout1 : Layout (Fin 7) 1 3 where
  order := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  key := fun a =>
    (if a (.inl 0) (.inr 0) then 1 else 0) +
    (if a (.inl 0) (.inr 1) then 2 else 0) +
    (if a (.inr 0) (.inr 1) then 4 else 0) +
    (if a (.inl 0) (.inr 2) then 8 else 0) +
    (if a (.inr 0) (.inr 2) then 16 else 0) +
    (if a (.inr 1) (.inr 2) then 32 else 0)

def layout3 : Layout (Fin 7) 3 2 where
  order := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  key := fun a =>
    (if a (.inl 0) (.inl 1) then 1 else 0) +
    (if a (.inl 0) (.inl 2) then 2 else 0) +
    (if a (.inl 1) (.inl 2) then 4 else 0) +
    (if a (.inl 0) (.inr 0) then 8 else 0) +
    (if a (.inl 1) (.inr 0) then 16 else 0) +
    (if a (.inl 2) (.inr 0) then 32 else 0) +
    (if a (.inl 0) (.inr 1) then 64 else 0) +
    (if a (.inl 1) (.inr 1) then 128 else 0) +
    (if a (.inl 2) (.inr 1) then 256 else 0) +
    (if a (.inr 0) (.inr 1) then 512 else 0)

def layout5 : Layout (Fin 7) 5 1 where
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
    (if a (.inl 0) (.inr 0) then 1024 else 0) +
    (if a (.inl 1) (.inr 0) then 2048 else 0) +
    (if a (.inl 2) (.inr 0) then 4096 else 0) +
    (if a (.inl 3) (.inr 0) then 8192 else 0) +
    (if a (.inl 4) (.inr 0) then 16384 else 0)


def complete (k r : ℕ) (a : G (k+r)) (z : Bool) : Bool :=
  let f := fun i : Fin k => finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin r)
  decide (∀ i j : Fin k, i ≠ j → a (f i) (f j) = z)

def ordered (va vb vc : Lookup) (price target : ℤ) : G 7 → ℤ :=
  let A := va.fn
  let B := vb.fn
  let C := vc.fn
  fun a => 10^16 * ((if complete 5 2 a true then 1 else 0) +
    price * (if complete 7 0 a false then 1 else 0)) - 10^4*target -
      A (pickL layout1 a) (pickR layout1 a) -
      B (pickL layout3 a) (pickR layout3 a) -
      C (pickL layout5 a) (pickR layout5 a)

def perms := (orders 7).map Vector.ofFn
def total (f : G 7 → ℤ) (g : ℕ) : ℤ :=
  (perms.map fun σ => f (pull (graph 7 g) σ.get)).sum

def certify (d : Data) (m t : ℤ) (hosts : List ℕ) : Bool :=
  let f := ordered d.a.prepare d.b.prepare d.c.prepare m t
  hosts.all fun g => 0 ≤ total f g

noncomputable section
open Catalogue
def family (d : Data) :=
  (rows d.a layout1 (10^8)) ++ (rows d.b layout3 (10^8)) ++ (rows d.c layout5 (10^8))

theorem complete_eq (k r : ℕ) (a : G (k+r)) :
    (↑(if complete k r a true then (1:ℤ) else 0) : ℝ) = firstClique k r a := by
  have e : complete k r a true = true ↔ full a (fun i : Fin k =>
      finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin r)) := by
    unfold complete full
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  classical
  unfold firstClique yes
  rw [if_congr e rfl rfl]
  split <;> simp
theorem empty_eq (k r : ℕ) (a : G (k+r)) :
    (↑(if complete k r a false then (1:ℤ) else 0) : ℝ) = firstClique k r (inv a) := by
  have e : complete k r a false = true ↔ full (inv a) (fun i : Fin k =>
      finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin r)) := by
    unfold complete full inv
    simp only [Bool.not_eq_true']
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  classical
  unfold firstClique yes
  rw [if_congr e rfl rfl]
  split <;> simp

theorem ordered_eq (d : Data) (m t : ℤ) (a : G 7) :
    (ordered d.a.prepare d.b.prepare d.c.prepare m t a : ℝ) =
      10^16 * (price m ((t : ℝ)/10^12) a - sos (family d) a) := by
  simp only [family,sos_append,sos_eq,price,ordered,Int.cast_sub,Int.cast_mul,
    Int.cast_add,Int.cast_pow,Int.cast_ofNat,complete_eq,empty_eq,Table.kernel]
  ring

theorem total_eq (f : G 7 → ℤ) (g : ℕ) :
    total f g = ∑ σ : Equiv.Perm (Fin 7), f (pull (graph 7 g) σ) := by
  rw [total,perms,List.map_map,← orders_eq 7 (fun σ => f (pull (graph 7 g) σ))]
  congr 1
  apply List.map_congr_left
  intro σ _
  have h : (Vector.ofFn σ).get = σ := by
    funext i; simp [Vector.get]; rfl
  simp [h]

theorem valid {d : Data} {m t : ℤ} (ok : certify d m t (reps 7).toList) :
    OnReps (reps 7) (price m ((t:ℝ)/10^12)) := by
  refine ⟨family d,?_⟩
  intro j hj
  let g := (reps 7)[j]?.getD 0
  have hm : g ∈ (reps 7).toList := by
    unfold g; rw [Array.getElem?_eq_getElem hj]; simp
  have a := of_decide_eq_true (List.all_eq_true.mp ok g hm)
  rw [total_eq] at a
  have b := Int.cast_nonneg (R := ℝ) a
  rw [Int.cast_sum] at b
  simp only [ordered_eq,← Finset.mul_sum] at b
  exact nonneg_of_mul_nonneg_right b (by norm_num)

end
end Comparison.Seven
