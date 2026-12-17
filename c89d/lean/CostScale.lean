module
public import CostRead
meta import FastScore
meta import MaskAction

/- Compare the exact integer scaling with the closed moments before
casting. All three counts are in [0,7] and the three links are bits. -/
@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

open Numeric Witness Box89

def redMean (j : ℕ) :=
  ((j:ℝ)*j-j+6*j*oneF j)/42
def lossMean (j k : ℕ) (e f : B) :=
  (30/9 + (-25/9)*(1-(f.val:ℝ))) * (1-(e.val:ℝ)) *
    zeroF j * (1-(k:ℝ)/7-zeroF k)
def betaMean (j k : ℕ) (e f g : B) :=
  (1-(e.val:ℝ)) * zeroF j * zeroF k *
    (3013409216036/10^12 + (-27762054705/10^12)*(1-(f.val:ℝ))*(1-(g.val:ℝ)))
def affMean (j k n : ℕ) :=
  3984334688014/10^12 * ((Numeric.affine j k n : ℝ)/(42*10000))

def meanCost (j k n : ℕ) (e f g : B) :=
  κ * (redMean j + L*(zeroF j - lossMean j k e f)) +
  c * (affMean j k n + betaMean j k e f g)

section
def zf (j : ℕ) : ℤ := if j = 0 then 1 else 0
def oflag (j : ℕ) : ℤ := if j = 1 then 1 else 0

def scaledCost (j k n : ℕ) (e f g : B) : ℤ :=
  let red := (j:ℤ)*j-j+6*j*oflag j
  let blue := 63*zf j - (30-25*(1-(f.val:ℤ))) * (1-(e.val:ℤ)) *
    zf j * (7-(k:ℤ)-7*zf k)
  let beta := (1-(e.val:ℤ)) * zf j * zf k *
    (3013409216036 - 27762054705*(1-(f.val:ℤ))*(1-(g.val:ℤ)))
  273248658486 * (red*(Z/(42*10^12)) + blue*(Z/(28*10^12))) +
    2231*(3984334688014 * Numeric.affine j k n * (Z/(42*10000*10^12*1000)) +
      beta*(Z/(10^12*1000)))

def numericCost (j k n e l : ℕ) : ℤ :=
  let v := if j ≥ 2 then j*(7-j) else 0
  let red := (6*(j:Int)-v) * (Z/42)
  let blue := if j == 0 then
      9*(Z/4) - (if e == 0 && k > 0 then
        (7-(k:Int))*(30-25*(1-((l%2:Int))))*(Z/28) else 0)
    else 0
  let term := 3984334688014 * Numeric.affine j k n * (Z/(42*10000*10^12))
  let charge := if j == 0 && k == 0 && e == 0 then
      (if l == 0 then 2985647161331 else 3013409216036) * (Z/10^12)
    else 0
  273248658486 * ((red+blue)/10^12) + 2231*((term+charge)/1000)

theorem exact_cost : ∀ j k n : Fin 8, ∀ e f g : B,
    numericCost j.val k.val n.val e.val (f.val + 2*g.val) =
      scaledCost j.val k.val n.val e f g := by native_decide

theorem common_lt : ∀ x y : M, common x y < 8 := by native_decide
end

set_option maxHeartbeats 1000000 in
theorem cast_cost (j k n : ℕ) (e f g : B) :
    (scaledCost j k n e f g : ℝ) = (Z:ℝ) * meanCost j k n e f g := by
  have hz (t : ℕ) : (zf t : ℝ) = zeroF t := by simp [zf,zeroF]
  have ho (t : ℕ) : (oflag t : ℝ) = oneF t := by simp [oflag,oneF]
  norm_num [scaledCost,meanCost,redMean,lossMean,betaMean,affMean,κ,L,c,hz,ho,Z]
  ring

def Scene.mean (F : Scene) :=
  meanCost (hits (F.mask 0).val) (hits (F.mask 1).val) (common (F.mask 0) (F.mask 1))
    (F.edge 0 1) (F.edge 0 2) (F.edge 1 2)

theorem mean_eq (F : Scene) : (F.cost : ℝ) = (Z:ℝ) * F.mean := by
  have bound (x : M) : hits x.val < 8 := by unfold hits; omega
  let j : Fin 8 := ⟨_,bound (F.mask 0)⟩
  let k : Fin 8 := ⟨_,bound (F.mask 1)⟩
  let n : Fin 8 := ⟨_,common_lt (F.mask 0) (F.mask 1)⟩
  unfold Scene.mean
  rw [← cast_cost]
  apply congrArg (Int.cast : ℤ → ℝ)
  have e := exact_cost j k n (F.edge 0 1) (F.edge 0 2) (F.edge 1 2)
  simp only [j,k,n,Scene.cost,Numeric.cost,numericCost,common,Scene.links] at e ⊢
  exact e

end Comparison.Relabel
