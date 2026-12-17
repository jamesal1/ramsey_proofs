module
public import CostScale

@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

open Finset Witness PairMoments Box89

theorem H_sum (x : M) : ∑ i, H x i = (hits x.val : ℝ) := total x.isLt

theorem red_avg (x : M) :
    (∑ p : Small, redValue (act p x)) = 5040 * redMean (hits x.val) := by
  have hp : distinctSum (fun i j => H x i * H x j) =
      (hits x.val : ℝ) * (hits x.val : ℝ) - (hits x.val : ℝ) := by
    have idemH (i : I) : H x i * H x i = H x i := idem x.val i
    simp only [distinctSum,sum_erase_eq_sub (mem_univ _),idemH,sum_sub_distrib,
      ← Finset.mul_sum,← Finset.sum_mul,H_sum]
  simp only [redValue,H_act,hits_act,sum_add_distrib,← Finset.sum_mul,
    pair_average (fun i j => H x i * H x j),hp,single_average (H x),H_sum,redMean]
  ring

theorem aff_avg (x y : M) :
    (∑ p : Small, affValue (act p x) (act p y)) =
      5040 * affMean (hits x.val) (hits y.val) (common x y) := by
  have h (z : M) (p : Small) : factor (H (act p z)) 0 1 = factor (hit z.val) (p 0) (p 1) := by
    simp only [factor,H_act]; rfl
  simp only [affValue,h,div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul,
    affine_average x.isLt y.isLt,affMean,hits,common]
  ring

theorem small_card : Fintype.card Small = 5040 := by
  norm_num [Fintype.card_perm,Nat.factorial]

theorem loss_avg (x y : M) (e f : B) :
    (∑ p : Small, lossValue (act p x) (act p y) e f) =
      5040 * lossMean (hits x.val) (hits y.val) e f := by
  simp only [lossValue,noHits,hits_act,H_act,← Finset.mul_sum,sum_sub_distrib,
    sum_const,card_univ,small_card,nsmul_eq_mul,Nat.cast_ofNat,
    single_average (H y),H_sum,lossMean]
  ring

def Scene.point (F : Scene) :=
  κ * (redValue (F.mask 0) + L*(noHits (F.mask 0) - F.loss)) +
  c * (affValue (F.mask 0) (F.mask 1) + F.beta)

def Scene.adjusted (F : Scene) :=
  κ * (redValue (F.mask 0) + L*(noHits (F.mask 0) -
    lossValue (F.mask 0) (F.mask 1) (F.edge 0 1) (F.edge 0 2))) +
  c * (affValue (F.mask 0) (F.mask 1) + F.beta)

theorem aligned_true {a : Host} {F : Scene} (h : Shows a true F) :
    aligned a + aligned (inv a) = transferValue a - F.point := by
  have hr := red_eq h
  have hb := blue_eq h
  have hl := loss_eq h
  have ha := affine_eq h
  have ht := beta_eq h
  unfold Scene.point
  rw [← hr,← hb,← hl,← ha,← ht]
  unfold aligned transferValue redTestValue blueTestValue lossTestValue affineTestValue betaTestValue
  ring

theorem aligned_eq {a : Host} {F : Scene} {b : Bool} (h : Shows a b F) :
    aligned a + aligned (inv a) = transferValue a - F.point := by
  cases b
  · have hh := aligned_true (flipped h)
    have eq : inv (inv a) = a := by funext i j; simp [inv]
    unfold transferValue at hh ⊢
    rw [eq,add_comm (aligned _),add_comm (evaluate _ _)] at hh
    exact hh
  · exact aligned_true h

def exchange : Outer := Equiv.ofBijective ![0,2,1,3]
  (Finite.injective_iff_bijective.mp (by decide))

theorem adjust (F : Scene) (p : Small) :
    ∑ q : Outer, (F.reindex p q).point = ∑ q : Outer, (F.reindex p q).adjusted := by
  have h : (∑ q : Outer, (F.reindex p q).loss) =
      ∑ q : Outer, lossValue ((F.reindex p q).mask 0) ((F.reindex p q).mask 1)
        ((F.reindex p q).edge 0 1) ((F.reindex p q).edge 0 2) := by
    rw [← Equiv.sum_comp (Equiv.mulRight exchange) (fun q => (F.reindex p q).loss)]
    rfl
  simp only [Scene.point,Scene.adjusted,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,h]

theorem adjust_avg (F : Scene) :
    ∑ p : Small, (F.reindex p 1).adjusted = 5040 * F.mean := by
  have hb (p : Small) : (F.reindex p 1).beta = F.beta := by
    simp [Scene.beta,Scene.reindex,betaValue,noHits]
  have hn (p : Small) : noHits ((F.reindex p 1).mask 0) = noHits (F.mask 0) := by
    simp [noHits,Scene.reindex]
  simp only [Scene.adjusted,hb,hn]
  simp only [Scene.reindex,Equiv.Perm.one_apply,← Finset.mul_sum,
    sum_add_distrib,sum_sub_distrib,red_avg,aff_avg,loss_avg,sum_const,card_univ,
    small_card,nsmul_eq_mul,Nat.cast_ofNat,Scene.mean,meanCost]
  have he : F.beta = betaMean (hits (F.mask 0).val) (hits (F.mask 1).val)
      (F.edge 0 1) (F.edge 0 2) (F.edge 1 2) := rfl
  rw [he,noHits]
  ring

theorem point_sum (F : Scene) :
    (Numeric.Z : ℝ) * (∑ p : Small, ∑ q : Outer, (F.reindex p q).point) =
      5040 * (↑(∑ q : Outer, (F.select q).cost) : ℝ) := by
  simp only [adjust]
  rw [Finset.sum_comm,Int.cast_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [reindex_eq F,adjust_avg,mean_eq]
  ring

end Comparison.Relabel
