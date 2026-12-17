module
public import Reduction
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Powerset

/- Passage to the catalogue convention: unordered seven-element
   subsets, denominator choose(n,7), arbitrary diagonal for iid draws. -/
@[expose] public noncomputable section
open scoped Classical Topology
open Filter Finset
namespace Comparison.Catalogue
open Sampling
variable {α : Type} [Fintype α] {k n : ℕ}

def bit (b : α → α → Bool) (i j : α) : ℝ := if b i j then 1 else 0
def inv (b : α → α → Bool) (i j : α) : Bool := !(b i j)
def Symmetric (b : α → α → Bool) := ∀ i j, b i j = b j i

omit [Fintype α] in
theorem bit_opp (b : α → α → Bool) : bit (inv b) = opp (bit b) := by
  funext i j
  cases h : b i j <;> simp [bit, inv, opp, h]

omit [Fintype α] in
theorem bit_kernel {b : α → α → Bool} (hb : Symmetric b) : Kernel (bit b) := by
  constructor
  · intro i j; unfold bit; rw [hb]
  · intro i j; unfold bit; split <;> norm_num
  · intro i j; unfold bit; split <;> norm_num

def full (b : α → α → Bool) (f : Fin k → α) : Prop :=
  ∀ i j, i ≠ j → b (f i) (f j) = true

omit [Fintype α] in
theorem full_cons {b : α → α → Bool} (hb : Symmetric b) (s : α) (f : Fin k → α) :
    full b (Fin.cons (α := fun _ => α) s f) ↔ (∀ i, b s (f i) = true) ∧ full b f := by
  constructor
  · intro h
    constructor
    · intro i; simpa using h 0 i.succ (Fin.succ_ne_zero i).symm
    · intro i j hij; simpa using h i.succ j.succ (by simpa)
  · rintro ⟨a,e⟩ i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (hij rfl)
    · simpa using a _
    · rw [hb]; simpa using a _
    · simp only [Fin.cons_succ]; apply e; simpa using hij

theorem K_iid {b : α → α → Bool} (hb : Symmetric b) (p : α → ℝ) (k : ℕ) :
    K (bit b) p k = ∑ f : Fin k → α, if full b f then ∏ i, p (f i) else 0 := by
  induction k generalizing p with
  | zero => simp [K,full]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => α)).sum_comp, Fintype.sum_prod_type,K]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih,Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    change p s * (if full b f then ∏ i, pin (bit b) p s (f i) else 0) =
      if full b (Fin.cons (α := fun _ => α) s f) then
        ∏ i, p (Fin.cons (α := fun _ => α) s f i) else 0
    have eq (i : Fin k) : pin (bit b) p s (f i) = if b s (f i) then p (f i) else 0 := by
      simp [pin,bit]
    simp only [full_cons hb, Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      eq,Finset.prod_ite_zero,Finset.mem_univ,forall_const]
    by_cases e : full b f <;> simp [e]

def yes (a : Prop) : ℝ := if a then 1 else 0

def monoTuple (b : Fin n → Fin n → Bool) (f : Fin 7 → Fin n) :=
  full b f ∨ full (inv b) f

theorem two (b : Fin n → Fin n → Bool) (f : Fin 7 → Fin n) :
    yes (monoTuple b f) = yes (full b f) + yes (full (inv b) f) := by
  by_cases h : full b f
  · have he : ¬ full (inv b) f := by
      intro e
      have t := e 0 1 (by decide)
      simp [inv,h 0 1 (by decide)] at t
    simp [yes,monoTuple,h,he]
  · simp [yes,monoTuple,h]

def uniform (n : ℕ) : Fin n → ℝ := fun _ => 1/n

theorem uniform_law (hn : 0 < n) : Law (uniform n) := by
  have h : (n:ℝ) ≠ 0 := by positivity
  exact ⟨fun _ => by unfold uniform; positivity, by simp [uniform,h]⟩

theorem iid_total {b : Fin n → Fin n → Bool} (hb : Symmetric b) (hn : 0 < n) :
    mono (bit b) (uniform n) 7 * (n:ℝ)^7 = ∑ f : Fin 7 → Fin n, yes (monoTuple b f) := by
  have hi : Symmetric (inv b) := by intro i j; unfold inv; rw [hb]
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [mono,← bit_opp,K_iid hb,K_iid hi,← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [two,add_mul]
  simp [uniform,yes,ite_mul,h]

def sets (n : ℕ) := Finset.powersetCard 7 (Finset.univ : Finset (Fin n))
def monoSet (b : Fin n → Fin n → Bool) (s : Finset (Fin n)) : Prop :=
  ∃ t : Bool, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i j = t
def density (b : Fin n → Fin n → Bool) : ℝ :=
  ((sets n).filter (monoSet b)).card / (n.choose 7 : ℝ)
def image7 (f : Fin 7 → Fin n) := Finset.univ.image f
def inj7 (n : ℕ) := (Finset.univ : Finset (Fin 7 → Fin n)).filter Function.Injective

theorem set_tuple (b : Fin n → Fin n → Bool) (f : Fin 7 → Fin n) (hf : Function.Injective f) :
    monoTuple b f ↔ monoSet b (image7 f) := by
  have aux (t : Bool) :
      (∀ i j, i ≠ j → b (f i) (f j) = t) ↔
      ∀ i ∈ image7 f, ∀ j ∈ image7 f, i ≠ j → b i j = t := by
    constructor
    · intro h i hi j hj ne
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hj
      exact h a c (fun e => ne (congrArg f e))
    · intro h i j ne
      exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hf.ne ne)
  simp only [monoSet,← aux,monoTuple,full,inv,Bool.not_eq_true',Bool.exists_bool]
  exact or_comm

-- Count all orderings of a fixed seven-set.
theorem fiber (s : Finset (Fin n)) (hs : s ∈ sets n) :
    ((inj7 n).filter (fun f => image7 f = s)).card = Nat.factorial 7 := by
  have e : Fintype.card (Fin 7) = Fintype.card ↥s := by
    rw [Fintype.card_fin,Fintype.card_coe,(Finset.mem_powersetCard.mp hs).2]
  let F := fun (q : Fin 7 ≃ ↥s) (i : Fin 7) => (q i).val
  have hf : Function.Injective F := by
    intro u v h
    apply Equiv.ext
    intro i
    exact Subtype.ext (congrFun h i)
  have eq : (inj7 n).filter (fun f => image7 f = s) = Finset.univ.image F := by
    ext f
    simp only [inj7,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨hi,he⟩
      let g : Fin 7 → ↥s := fun i =>
        ⟨f i,by rw [← he]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      have hg : Function.Injective g := fun _ _ h => hi (congrArg Subtype.val h)
      exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,e⟩),rfl⟩
    · rintro ⟨q,rfl⟩
      refine ⟨fun i j h => q.injective (Subtype.ext h),?_⟩
      ext x
      constructor
      · intro h
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact (q i).property
      · intro hx
        exact Finset.mem_image.mpr ⟨q.symm ⟨x,hx⟩,Finset.mem_univ _,by simp [F]⟩
  rw [eq,Finset.card_image_of_injective _ hf,Finset.card_univ,
    Fintype.card_equiv (Fintype.equivOfCardEq e),Fintype.card_fin]

theorem orderings (r : Finset (Fin n) → ℝ) :
    ∑ f ∈ inj7 n, r (image7 f) = ∑ s ∈ sets n, (Nat.factorial 7:ℝ)*r s := by
  have hm : ∀ f ∈ inj7 n, image7 f ∈ sets n := by
    intro f hf
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [image7,Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2,
      Finset.card_univ,Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro s hs
  calc
    _ = ∑ _f ∈ (inj7 n).filter (fun f => image7 f = s), r s :=
      Finset.sum_congr rfl fun f hf => congrArg r (Finset.mem_filter.mp hf).2
    _ = _ := by rw [Finset.sum_const, fiber s hs,nsmul_eq_mul]

theorem inj_card (n : ℕ) : ((inj7 n).card:ℝ) = (n.descFactorial 7:ℝ) := by
  have a := orderings (n := n) (fun _ => 1)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  simpa [sets,Finset.card_powersetCard,mul_comm] using a

theorem ordered_good (b : Fin n → Fin n → Bool) :
    ∑ f ∈ inj7 n, yes (monoTuple b f) = (Nat.factorial 7:ℝ) *
      ((sets n).filter (monoSet b)).card := by
  calc
    _ = ∑ f ∈ inj7 n, yes (monoSet b (image7 f)) := by
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [set_tuple b f (Finset.mem_filter.mp hf).2]
    _ = _ := by
      rw [orderings (fun s => yes (monoSet b s)),← Finset.mul_sum]
      simp [yes, Finset.sum_boole]

theorem collision (n : ℕ) (hn : 7 ≤ n) :
    (n:ℝ)^7 - (n.descFactorial 7:ℝ) ≤ 21*(n:ℝ)^6 := by
  simp only [show (7:ℕ) = 6+1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_zero]
  simp only [Nat.cast_mul,Nat.cast_sub (show 6 ≤ n by omega),
    Nat.cast_sub (show 5 ≤ n by omega),Nat.cast_sub (show 4 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ n by omega),Nat.sub_zero]
  have e : (n:ℝ) = ((n-7:ℕ):ℝ)+7 := by rw [Nat.cast_sub hn]; norm_num
  rw [e, ← sub_nonneg]
  ring_nf
  positivity

theorem finite_error {b : Fin n → Fin n → Bool} (hb : Symmetric b) (hn : 7 ≤ n) :
    mono (bit b) (uniform n) 7 ≤ density b + 21/n := by
  have n0 : 0 < n := by omega
  have h0 : (0:ℝ) < n := by positivity
  have h1 : 0 < (n.choose 7 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have h2 := inj_card n
  have h3 : (n.descFactorial 7:ℝ) ≤ (n:ℝ)^7 := by
    rw [← h2]
    have h : (inj7 n).card ≤ (univ : Finset (Fin 7 → Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
    exact_mod_cast h
  have num : (Nat.factorial 7:ℝ) * ((sets n).filter (monoSet b)).card =
      density b * (n.descFactorial 7:ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,density]
    field_simp
  have d0 : 0 ≤ density b := by unfold density; positivity
  have extra : ∑ f ∈ (univ : Finset (Fin 7 → Fin n)) \ inj7 n, yes (monoTuple b f)
      ≤ (n:ℝ)^7 - (n.descFactorial 7:ℝ) := by
    apply le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun f _ => ?_))
    · rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Nat.cast_sub (Finset.card_le_card (Finset.subset_univ _)),h2,
        Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
    · unfold yes; split <;> norm_num
  apply le_of_mul_le_mul_right _ (pow_pos h0 7)
  rw [iid_total hb n0,← Finset.sum_sdiff (Finset.subset_univ (inj7 n)),add_comm (∑ _f ∈ _ , _),ordered_good,num,
    add_mul,show 21/(n:ℝ)*n^7 = 21*(n:ℝ)^6 by field_simp]
  exact add_le_add (mul_le_mul_of_nonneg_left h3 d0) (extra.trans (collision n hn))

def minimum (n : ℕ) : ℝ :=
  sInf {r | ∃ b : Fin n → Fin n → Bool, Symmetric b ∧ r = density b}

-- Universal obligations are restricted to Boolean matrices. No
-- graphon approximation or distinctness of iid labels is assumed.
def SmallGraphs : Prop :=
  ∀ (n : ℕ) (b : Fin n → Fin n → Bool), Symmetric b → Inputs (bit b)

def MarkedGraphs : Prop :=
  ∀ (n : ℕ) (b : Fin n → Fin n → Bool), Symmetric b → GraphStep (bit b)

theorem lower_minimum (h : SmallGraphs) (g : MarkedGraphs) (n : ℕ) (hn : 7 ≤ n) :
    2231/100000000000 - 21/n ≤ minimum n := by
  unfold minimum
  refine le_csInf ⟨_,(fun _ _ => true),fun _ _ => rfl,rfl⟩ ?_
  rintro _ ⟨b,hb,rfl⟩
  have hi : Symmetric (inv b) := by intro i j; unfold inv; rw [hb]
  have oppI := h n _ hi
  rw [bit_opp] at oppI
  have bound := finite_bound (bit_kernel hb) (uniform_law (show 0 < n by omega))
    (h n _ hb) oppI (g _ _ hb)
  linarith only [bound,finite_error hb hn]

theorem catalogue_bound (h : SmallGraphs) (g : MarkedGraphs) {C : ℝ}
    (hC : Tendsto minimum atTop (𝓝 C)) : 2231/100000000000 ≤ C := by
  have hlim := hC.add (tendsto_const_div_atTop_nhds_zero_nat (21:ℝ))
  rw [add_zero] at hlim
  apply ge_of_tendsto hlim
  exact (eventually_ge_atTop 7).mono fun n hn => sub_le_iff_le_add.mp (lower_minimum h g n hn)

#print axioms catalogue_bound
end Comparison.Catalogue
