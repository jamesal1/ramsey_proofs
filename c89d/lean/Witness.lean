module
public import Bridge

/- Explicit row witnesses. Each flag uses one shared prefix and one
independent extension. No flag may read the edge between extensions. -/
@[expose] public noncomputable section
open scoped Classical
namespace Comparison.Witness
open Support Flags Numeric Marks Gram

variable {t m : ℕ}

structure Shape (t m : ℕ) where
  place : (Fin t ⊕ Fin m ⊕ Fin m) ≃ Vertex
  q : Fin 7 → Fin t
  first : ∀ i, place (.inl (q i)) = Align.front7 i

def single : Shape 9 1 where
  place := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  q i := ⟨i.val,by omega⟩
  first _ := rfl

def paired : Shape 7 2 where
  place := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  q := id
  first _ := rfl

abbrev Read (t m : ℕ) := Graph (Fin t ⊕ Fin m)
def ok (s : Shape t m) (a : Read t m) :=
  let e := fun i j => a (.inl (s.q i)) (.inl (s.q j))
  ∀ i j : Fin 7, i < j → e i j = e 0 1

structure Feature where
  block : ℕ
  column : ℕ
  weight : ℝ := 1

def key (d : Table) (x : Feature) := x.block*(d.width+1)+x.column
def coeff (d : Table) (i : d.Index) (x : Feature) :=
  x.weight * (d.component i (d.idx (key d x)) : ℝ) / 10^12

def row (s : Shape t m) (d : Table) (f : Read t m → Feature) (i : d.Index) :
    Row Vertex := ⟨t,m,s.place,fun a => if ok s a then coeff d i (f a) else 0⟩
def group (s : Shape t m) (k : ℕ) (f : Read t m → Feature) :=
  Finset.univ.toList.map (row s (table k) f)

def sideL (s : Shape t m) (a : Host) : Read t m := pull (pull a s.place) left
def sideR (s : Shape t m) (a : Host) : Read t m := pull (pull a s.place) right

theorem no_clique (s : Shape t m) {a : Host} (h : Off a Align.front7) :
    ¬ok s (sideL s a) := by
  intro z
  apply h (a (Align.front7 0) (Align.front7 1))
  intro i j ne
  have e := z i j ne
  change a (s.place (.inl (s.q i))) (s.place (.inl (s.q j))) =
    a (s.place (.inl (s.q 0))) (s.place (.inl (s.q 1))) at e
  simp only [s.first] at e
  cases hx : a (Align.front7 0) (Align.front7 1) <;> simp [Tests.tone,Catalogue.bit,opp,e,hx]

theorem support (s : Shape t m) (k : ℕ) (f : Read t m → Feature) :
    Supported (sos (group s k f)) := by
  intro a h
  have e (i : (table k).Index) : (row s (table k) f i).value a = 0 := by
    change (if ok s (sideL s a) then _ else (0 : ℝ)) * _ = 0
    rw [ite_eq_right (no_clique s h),zero_mul]
  simp [sos,group,Function.comp_def,e]

def dot (d : Table) (x y : Feature) : ℝ :=
  x.weight * y.weight * (d.kernel (key d x) (key d y) : ℝ) / 10^24

theorem gram (s : Shape t m) (k : ℕ) (f : Read t m → Feature) (a : Host)
    (h : ok s (sideL s a)) :
    sos (group s k f) a = dot (table k) (f (sideL s a)) (f (sideR s a)) := by
  have e (i : (table k).Index) : (row s (table k) f i).value a =
      coeff (table k) i (f (sideL s a)) * coeff (table k) i (f (sideR s a)) := by
    have hr : ok s (sideR s a) := h
    change (if ok s (sideL s a) then _ else (0 : ℝ)) *
      (if ok s (sideR s a) then _ else (0 : ℝ)) = _
    rw [ite_eq_left h,ite_eq_left hr]
    rfl
  simp only [group,sos,List.map_map,Function.comp_def,e]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,
    dot,Table.kernel_eq,Int.cast_sum,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeff,Int.cast_mul]
  ring


def miss (s : Shape t m) (a : Read t m) (v : Fin t ⊕ Fin m) : ℕ :=
  let c := a (.inl (s.q 0)) (.inl (s.q 1))
  ((List.finRange 7).map fun i => if a (.inl (s.q i)) v = c then 0 else 2^i.val).sum

def reportEdge (s : Shape t m) (a : Read t m) (x y : Fin t ⊕ Fin m) : ℕ :=
  if a x y = a (.inl (s.q 0)) (.inl (s.q 1)) then 1 else 0

structure Report where
  y : ℕ
  z : ℕ
  w : ℕ
  e : ℕ
  l : ℕ

def read (a : Read 9 1) : Report :=
  let y : Fin 9 ⊕ Fin 1 := .inl 7
  let z : Fin 9 ⊕ Fin 1 := .inl 8
  let w : Fin 9 ⊕ Fin 1 := .inr 0
  ⟨miss single a y,miss single a z,miss single a w,reportEdge single a y z,
    reportEdge single a y w + 2*reportEdge single a z w⟩

def hits (m : ℕ) := 7-count m

def scalar (r : Report) : Feature := ⟨0,hits r.w,1⟩
def centered (i : Fin 7) (r : Report) : Feature :=
  ⟨1,hits r.w,(1-(digit r.w i.val : ℝ)) - (hits r.w : ℝ)/7⟩
def pivot (r : Report) : Feature := ⟨hits r.y,2*hits r.w+r.l%2,1⟩
def two (r : Report) : Feature :=
  ⟨16*hits r.y+2*hits r.z+r.e,4*basic (hits r.w)+r.l,1⟩
def fine (r : Report) : Feature :=
  ⟨2*count (r.y &&& r.z)+r.e,4*fineId r.y r.z r.w+r.l,
    if hits r.y = 5 ∧ hits r.z = 5 then 1 else 0⟩

-- The permutation used to rank the mask depends only on y,z. The
-- extensions therefore see the same order, including ties inside a part.
def sharedOrder (y z : ℕ) :=
  let part := fun i => 2*(1-digit y i)+(1-digit z i)
  (List.range 7).mergeSort (fun i j => decide (part i ≤ part j))

def rank (y z w : ℕ) :=
  let bits := ((sharedOrder y z).zipIdx.map fun (i,j) => digit w i * 2^j).sum
  masks.idxOf (sent bits)

def shared (extra : Bool) (r : Report) : Feature :=
  let j := hits r.y
  let k := hits r.z
  let b := jointIndex[prefixCode j k (count (r.y &&& r.z)) r.e]?.getD 1024
  ⟨b,4*rank r.y r.z r.w+r.l,if b < 20 ∧ (extra = false ∨ j < k) then 1 else 0⟩

def splitPair (a : Read 7 2) : Feature :=
  let y := miss paired a (.inr 0)
  let z := miss paired a (.inr 1)
  ⟨0,splitId (hits y) (hits z) (count (y &&& z)) (reportEdge paired a (.inr 0) (.inr 1)),1⟩

def rows : List (Row Vertex) :=
  group single 0 (scalar ∘ read) ++
  group single 0 (centered 0 ∘ read) ++
  group single 0 (centered 1 ∘ read) ++
  group single 0 (centered 2 ∘ read) ++
  group single 0 (centered 3 ∘ read) ++
  group single 0 (centered 4 ∘ read) ++
  group single 0 (centered 5 ∘ read) ++
  group single 0 (centered 6 ∘ read) ++
  group single 1 (pivot ∘ read) ++
  group single 2 (two ∘ read) ++
  group single 3 (fine ∘ read) ++
  group single 4 (shared false ∘ read) ++
  group single 4 (shared true ∘ read) ++
  group paired 5 splitPair

theorem supported : Supported (sos rows) := by
  intro a ha
  have h {t m : ℕ} (s : Shape t m) (k : ℕ) (f : Read t m → Feature) :
      sos (group s k f) a = 0 := support s k f a ha
  simp only [rows,Gram.sos_append,h,add_zero]

theorem bound (identity : Bridge.Identity rows) : 2231/100000000000 ≤ Catalogue.c7 :=
  Bridge.lower_bound rows supported identity

#print axioms bound

end Comparison.Witness
