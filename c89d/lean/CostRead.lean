module
public import AnchorRead
meta import FastScore
meta import Witness

@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

open Witness

def zeroF (j : ℕ) : ℝ := if j = 0 then 1 else 0
def oneF (j : ℕ) : ℝ := if j = 1 then 1 else 0
def noHits (x : M) : ℝ := zeroF (hits x.val)
def misses (x : M) := (1-H x 0)*(1-H x 1)*(1-H x 2)*(1-H x 3)*(1-H x 4)*(1-H x 5)*(1-H x 6)
def lone (x : M) := H x 0*(1-H x 1)*(1-H x 2)*(1-H x 3)*(1-H x 4)*(1-H x 5)*(1-H x 6)

theorem mask_flags : ∀ x : M,
    Numeric.digit x.val 0 * Numeric.digit x.val 1 * Numeric.digit x.val 2 * Numeric.digit x.val 3 * Numeric.digit x.val 4 * Numeric.digit x.val 5 * Numeric.digit x.val 6 =
      (if hits x.val = 0 then 1 else 0) ∧
    (1-Numeric.digit x.val 0) * Numeric.digit x.val 1 * Numeric.digit x.val 2 * Numeric.digit x.val 3 * Numeric.digit x.val 4 * Numeric.digit x.val 5 * Numeric.digit x.val 6 =
      (1-Numeric.digit x.val 0) * (if hits x.val = 1 then 1 else 0) := by native_decide

theorem miss_H (x : M) (i : I) : 1-H x i = (Numeric.digit x.val i.val:ℝ) := by
  rw [H,← center_bit]; ring

theorem misses_eq (x : M) : misses x = noHits x := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (mask_flags x).1
  simp only [Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at h
  simp only [misses,miss_H]
  exact h

theorem lone_eq (x : M) : lone x = H x 0 * oneF (hits x.val) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (mask_flags x).2
  simp only [Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at h
  simp only [lone,miss_H]
  exact h

def redTestValue (a : Host) :=
  evaluate nestFive (pull a p_nestFive) + evaluate nestSix (pull a p_nestSix)
def blueTestValue (a : Host) := evaluate nestSeven (pull a p_nestSeven)
def lossTestValue (a : Host) :=
  evaluate lossSix (pull a p_lossSix) - evaluate lossSeven (pull a p_lossSeven)
def affineTestValue (a : Host) := evaluate twoRed (pull a p_twoRed)
def betaTestValue (a : Host) := evaluate twoBlue (pull a p_twoBlue)

def redValue (x : M) := H x 0*H x 1 + H x 0 * oneF (hits x.val)
def affValue (x y : M) :=
  3984334688014/10^12 * (PairMoments.factor (H x) 0 1 * PairMoments.factor (H y) 0 1 / 10000)
def betaValue (x y : M) (e f g : B) :=
  (1-(e.val:ℝ)) * noHits x * noHits y *
    (3013409216036/10^12 + (-27762054705/10^12)*(1-(f.val:ℝ))*(1-(g.val:ℝ)))
def lossValue (x y : M) (e f : B) :=
  (30/9 + (-25/9)*(1-(f.val:ℝ))) * (1-(e.val:ℝ)) *
    noHits x * (1-H y 0 - noHits y)

def Scene.beta (F : Scene) :=
  betaValue (F.mask 0) (F.mask 1) (F.edge 0 1) (F.edge 0 2) (F.edge 1 2)
def Scene.loss (F : Scene) :=
  lossValue (F.mask 0) (F.mask 2) (F.edge 0 2) (F.edge 0 1)

variable {a : Host} {F : Scene} (h : Shows a true F)
include h
theorem cross_eq (i : I) (u : U) : crossEdge a i u = H (F.mask u) i := cross_tone h i u
theorem reverse_eq (u : U) (i : I) : reverseEdge a u i = H (F.mask u) i := rev_tone h u i
theorem link_eq {u v : U} (ne : u ≠ v) :
    linkEdge a u v = ((F.edge u v).val : ℝ) := link_tone h ne

omit h in
theorem cross_inv (i : I) (u : U) : crossEdge (inv a) i u = 1-crossEdge a i u := by
  unfold crossEdge; rw [bit_opp]; rfl
omit h in
theorem reverse_inv (u : U) (i : I) : reverseEdge (inv a) u i = 1-reverseEdge a u i := by
  unfold reverseEdge; rw [bit_opp]; rfl
omit h in
theorem link_inv (u v : U) : linkEdge (inv a) u v = 1-linkEdge a u v := by
  unfold linkEdge; rw [bit_opp]; rfl

theorem red_eq : redTestValue a + redTestValue (inv a) = redValue (F.mask 0) := by
  have g : Front (inv a) false := (flipped h).front
  rw [redValue,← lone_eq]
  simp (disch := decide) [redTestValue,five,six,group5_eq h.front,group6_eq h.front,
    group5_eq g,group6_eq g,inside_eq h.front,inside_eq g,cross_eq h,reverse_eq h,lone,mul_assoc]

theorem blue_eq : blueTestValue a + blueTestValue (inv a) = noHits (F.mask 0) := by
  have g : Front (inv a) false := (flipped h).front
  rw [← misses_eq]
  simp [blueTestValue,seven,group7_eq h.front,group7_eq g,reverse_inv,reverse_eq h,misses,mul_assoc]

theorem affine_eq : affineTestValue a + affineTestValue (inv a) =
    affValue (F.mask 0) (F.mask 1) := by
  have g : Front (inv a) false := (flipped h).front
  simp (disch := decide) [affineTestValue,reduce_red,group5_eq h.front,
    inside_eq h.front,inside_eq g,cross_eq h,affValue,PairMoments.factor]
  ring

theorem beta_eq : betaTestValue a + betaTestValue (inv a) = F.beta := by
  have g : Front (inv a) false := (flipped h).front
  simp (disch := decide) [betaTestValue,reduce_blue,group7_eq h.front,group7_eq g,
    reverse_inv,reverse_eq h,link_inv,link_eq h,Scene.beta,betaValue,← misses_eq,misses,
    ← mul_assoc]
  ac_rfl

theorem loss_eq : lossTestValue a + lossTestValue (inv a) = F.loss := by
  have g : Front (inv a) false := (flipped h).front
  simp (disch := decide) [lossTestValue,short_loss,long_loss,group6_eq h.front,group6_eq g,
    group7_eq h.front,group7_eq g,inside_eq g,cross_inv,cross_eq h,reverse_inv,reverse_eq h,
    link_inv,link_eq h,Scene.loss,lossValue,← misses_eq,misses]
  conv => rhs; rw [mul_sub]
  congr 1 <;> ac_rfl
end Comparison.Relabel
