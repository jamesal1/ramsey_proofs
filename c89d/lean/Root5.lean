module
public import RootData
meta import RootData

/- The two symmetry corrections use a common five-position table.
   The externally generated entries are checked on all 2^10 graphs. -/
@[expose] public section
namespace Comparison.RootData
open Flags Tests
abbrev G := Graph (Fin 5)
def bits (a : G) : Fin 10 → Bool
  | 0 => a 0 1
  | 1 => a 0 2
  | 2 => a 1 2
  | 3 => a 0 3
  | 4 => a 1 3
  | 5 => a 2 3
  | 6 => a 0 4
  | 7 => a 1 4
  | 8 => a 2 4
  | 9 => a 3 4
def decode (v : Fin 10 → Bool) : G
  | 0,1 => v 0
  | 1,0 => v 0
  | 0,2 => v 1
  | 2,0 => v 1
  | 1,2 => v 2
  | 2,1 => v 2
  | 0,3 => v 3
  | 3,0 => v 3
  | 1,3 => v 4
  | 3,1 => v 4
  | 2,3 => v 5
  | 3,2 => v 5
  | 0,4 => v 6
  | 4,0 => v 6
  | 1,4 => v 7
  | 4,1 => v 7
  | 2,4 => v 8
  | 4,2 => v 8
  | 3,4 => v 9
  | 4,3 => v 9
  | _,_ => false

def code (a : G) : ℕ :=
  (if a 0 1 then 1 else 0) +
  (if a 0 2 then 2 else 0) +
  (if a 1 2 then 4 else 0) +
  (if a 0 3 then 8 else 0) +
  (if a 1 3 then 16 else 0) +
  (if a 2 3 then 32 else 0) +
  (if a 0 4 then 64 else 0) +
  (if a 1 4 then 128 else 0) +
  (if a 2 4 then 256 else 0) +
  (if a 3 4 then 512 else 0)
def entry (a : G) := table[code a]?.getD 0
def sum5 (a : G) : ℤ :=
  ∑ i : Fin 5, entry (fun j k => a (Equiv.swap 0 i j) (Equiv.swap 0 i k))

theorem tables : table.size = 1024 ∧ ∀ v : Fin 10 → Bool, sum5 (decode v) = 0 := by
  native_decide

set_option maxHeartbeats 800000 in
theorem decode_edge (a : G) (ha : Catalogue.Symmetric a) (i j : Fin 5) (h : i ≠ j) :
    decode (bits a) i j = a i j := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) | rfl | exact ha _ _

theorem sum_zero (a : G) (ha : Catalogue.Symmetric a) : sum5 a = 0 := by
  rw [← tables.2 (bits a)]
  apply Finset.sum_congr rfl
  intro i _
  have e (j k : Fin 5) (ne : j ≠ k) :=
    decode_edge a ha _ _ ((Equiv.swap 0 i).injective.ne ne)
  unfold entry code
  simp only [e 0 1 (by decide),e 0 2 (by decide),e 1 2 (by decide),e 0 3 (by decide),e 1 3 (by decide),e 2 3 (by decide),e 0 4 (by decide),e 1 4 (by decide),e 2 4 (by decide),e 3 4 (by decide)]

noncomputable section
def pos : Fin 5 → One ⊕ Fin 4 := Fin.cases (Sum.inl none) Sum.inr
def correction : Test One 4 := fun a =>
  (entry (fun i j => decide (a (pos i) (pos j) = 1)) : ℝ) / den

theorem reading (a : G) :
    evaluate (fresh correction) a = (entry a : ℝ) / den := by
  let f := mix empty (id : Fin 5 → Fin 5) ∘ bindPos ∘ pos
  have e (i : Fin 5) : f i = i := by fin_cases i <;> rfl
  change (entry (fun i j => decide (Catalogue.bit a (f i) (f j) = 1)) : ℝ) / den = _
  have iden : (fun i j => decide (Catalogue.bit a (f i) (f j) = 1)) = a := by
    funext i j
    rw [e,e]
    cases h : a i j <;> simp [Catalogue.bit,h]
  rw [iden]

theorem centered : zeroRoot correction := by
  intro a ha
  let z (σ : Equiv.Perm (Fin 5)) := (entry (pull a σ) : ℝ) / den
  have h (σ : Equiv.Perm (Fin 5)) : ∑ i : Fin 5, z (σ * Equiv.swap 0 i) = 0 := by
    have s := sum_zero (pull a σ) (fun i j => ha _ _)
    simp only [z, div_eq_mul_inv, ← Finset.sum_mul,← Int.cast_sum]
    change (↑(sum5 (pull a σ)) : ℝ) * _ = 0
    rw [s,Int.cast_zero,zero_mul]
  have s : ∑ σ : Equiv.Perm (Fin 5), ∑ i : Fin 5, z (σ * Equiv.swap 0 i) = 0 := by simp [h]
  rw [Finset.sum_comm] at s
  have rel (i : Fin 5) : ∑ σ, z (σ * Equiv.swap 0 i) = ∑ σ, z σ :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 i)) z
  simp only [rel,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  simp only [reading]
  change ∑ σ, z σ = 0
  exact (mul_eq_zero.mp s).resolve_left (by norm_num)

def score11 (a : Graph (Fin 11)) := raw11 a - evaluate (anchored correction) a

theorem record_of_four_checks
    (a : Checks (price 1 Box89.A)) (b : Checks (price 2 Box89.B))
    (d : Checks six) (m : Checks score11) {C : ℝ}
    (h : Filter.Tendsto Catalogue.minimum Filter.atTop (nhds C)) :
    2231/100000000000 ≤ C :=
  from_host_checks a b d ⟨correction, centered, m⟩ h

#print axioms record_of_four_checks
end
end Comparison.RootData
