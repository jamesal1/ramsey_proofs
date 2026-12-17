module
public import Support

/- Reindex each contribution separately. After reindexing every
nonzero contribution requires the same seven positions to be monochromatic. -/
@[expose] public noncomputable section
namespace Comparison.Align
open Tests Flags Catalogue Support Sampling Box89
abbrev Perm := Equiv.Perm (Fin 11)
def front7 : Fin 7 → Fin 11 := slots 0 7

theorem off_perm {a : Host} {f : Fin 7 → Fin 11} (h : Off a front7) (p : Perm)
    (e : ∀ j, p (f j) = front7 j) : Off (pull a p) f := by
  intro i g
  apply h i
  intro j l hj
  rw [← e j,← e l]
  cases i <;> exact g j l hj

def p_transfer : Perm :=
  Equiv.ofBijective ![0,7,1,2,3,4,5,6,8,9,10] (Finite.injective_iff_bijective.mp (by decide))

theorem z_transfer {a : Host} (h : Off a front7) :
    evaluate transfer (pull a p_transfer) = 0 :=
  transfer_zero (off_perm h p_transfer (by intro j; fin_cases j <;> rfl))

def p_twoRed : Perm :=
  Equiv.ofBijective ![0,1,7,8,2,3,4,5,6,9,10] (Finite.injective_iff_bijective.mp (by decide))

theorem z_twoRed {a : Host} (h : Off a front7) :
    evaluate twoRed (pull a p_twoRed) = 0 :=
  twoRed_zero (off_perm h p_twoRed (by intro j; fin_cases j <;> rfl))

def p_twoBlue : Perm :=
  Equiv.ofBijective ![7,8,9,0,1,2,3,4,5,6,10] (Finite.injective_iff_bijective.mp (by decide))

theorem z_twoBlue {a : Host} (h : Off a front7) :
    evaluate twoBlue (pull a p_twoBlue) = 0 :=
  twoBlue_zero (off_perm h p_twoBlue (by intro j; fin_cases j <;> rfl))

def p_nestFive : Perm :=
  Equiv.ofBijective ![0,1,7,2,3,4,5,6,8,9,10] (Finite.injective_iff_bijective.mp (by decide))

theorem z_nestFive {a : Host} (h : Off a front7) :
    evaluate nestFive (pull a p_nestFive) = 0 :=
  nestFive_zero (off_perm h p_nestFive (by intro j; fin_cases j <;> rfl))

def p_nestSix : Perm :=
  Equiv.ofBijective ![0,7,1,2,3,4,5,6,8,9,10] (Finite.injective_iff_bijective.mp (by decide))

theorem z_nestSix {a : Host} (h : Off a front7) :
    evaluate nestSix (pull a p_nestSix) = 0 :=
  nestSix_zero (off_perm h p_nestSix (by intro j; fin_cases j <;> rfl))

def p_nestSeven : Perm :=
  Equiv.ofBijective ![7,0,1,2,3,4,5,6,8,9,10] (Finite.injective_iff_bijective.mp (by decide))

theorem z_nestSeven {a : Host} (h : Off a front7) :
    evaluate nestSeven (pull a p_nestSeven) = 0 :=
  nestSeven_zero (off_perm h p_nestSeven (by intro j; fin_cases j <;> rfl))

def p_lossSix : Perm :=
  Equiv.ofBijective ![7,8,0,9,1,2,3,4,5,6,10] (Finite.injective_iff_bijective.mp (by decide))

theorem z_lossSix {a : Host} (h : Off a front7) :
    evaluate lossSix (pull a p_lossSix) = 0 :=
  lossSix_zero (off_perm h p_lossSix (by intro j; fin_cases j <;> rfl))

def p_lossSeven : Perm :=
  Equiv.ofBijective ![7,8,9,0,1,2,3,4,5,6,10] (Finite.injective_iff_bijective.mp (by decide))

theorem z_lossSeven {a : Host} (h : Off a front7) :
    evaluate lossSeven (pull a p_lossSeven) = 0 :=
  lossSeven_zero (off_perm h p_lossSeven (by intro j; fin_cases j <;> rfl))

def aligned (a : Host) : ℝ :=
  evaluate Support.transfer (pull a p_transfer) +
  (-κ) * (evaluate nestFive (pull a p_nestFive) + evaluate nestSix (pull a p_nestSix) +
    L * (evaluate nestSeven (pull a p_nestSeven) -
      (evaluate lossSix (pull a p_lossSix) - evaluate lossSeven (pull a p_lossSeven)))) +
  (-c) * (evaluate twoRed (pull a p_twoRed) + evaluate twoBlue (pull a p_twoBlue))

def paid (a : Host) : ℝ :=
  aligned a + aligned (inv a) - margin * (firstClique 7 4 a + firstClique 7 4 (inv a)) -
    evaluate (anchored RootData.correction) a

theorem aligned_zero {a : Host} (h : Off a front7) : aligned a = 0 := by
  rw [aligned,z_transfer h,
    z_twoRed h,
    z_twoBlue h,
    z_nestFive h,
    z_nestSix h,
    z_nestSeven h,
    z_lossSix h,
    z_lossSeven h]
  ring

theorem paid_zero {a : Host} (h : Off a front7) : paid a = 0 := by
  have he : cons 0 (slots 1 6) = front7 := by funext i; fin_cases i <;> rfl
  rw [paid,aligned_zero h,aligned_zero (off_inv h),first_zero h,first_zero (off_inv h),
    anchor_zero (he.symm ▸ h : Off a (cons 0 (slots 1 6)))]
  ring

set_option maxHeartbeats 3000000 in
theorem expand (a : Host) : evaluate oneColor a =
  evaluate Support.transfer a +
  (-κ) * (evaluate nestFive a + evaluate nestSix a +
    L * (evaluate nestSeven a - (evaluate lossSix a - evaluate lossSeven a))) +
  (-c) * (evaluate twoRed a + evaluate twoBlue a) := by
  simp only [evaluate,oneColor,Support.transfer,nestTest,cascadeTest,redTest,lossTest,
    nestFive,nestSix,nestSeven,lossSix,lossSeven,base,commonTest,twoRed,twoBlue,
    oneEdge,pad,plus,times,linear,fresh,summation,gate]
  ring

theorem move (a : Host) (p : Perm) (f : Host → ℝ) :
    (∑ σ : Perm, f (pull (pull a σ) p)) = ∑ σ : Perm, f (pull a σ) :=
  Equiv.sum_comp (Equiv.mulRight p) (fun σ : Perm => f (pull a σ))

theorem same (a : Host) : (∑ σ : Perm, aligned (pull a σ)) =
    ∑ σ : Perm, evaluate oneColor (pull a σ) := by
  simp only [aligned,expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,move]

theorem equal_total (a : Host) : (∑ σ : Perm, paid (pull a σ)) =
    ∑ σ : Perm, RootData.score11 (pull a σ) := by
  have comm (σ : Perm) : inv (pull a σ) = pull (inv a) σ := rfl
  simp only [paid,RootData.score11,raw11,Finset.sum_sub_distrib,Finset.sum_add_distrib,comm,same]

#print axioms equal_total
end Comparison.Align
