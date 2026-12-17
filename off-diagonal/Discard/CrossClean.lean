module

public import Discard.CrossPlan

@[expose] public section

open Finset Real
noncomputable section
open scoped Classical
namespace Discard.Hit
open Five Law

set_option maxHeartbeats 2400000
variable {V : Type} {G : SimpleGraph V} {s : Finset V}
variable {t i j m : ℕ} {L H c : ℝ}

namespace Info
open Sample

variable {E : Type} [Fintype E] {x y : E → ℝ} {A : V → E → ℝ}
variable {u b D β γ B C d q : ℝ} {k : ℕ} {p : Law s}

namespace Data
variable {P : Data G s E} {z r : ℝ}


def Valid (P : Data G s E) (Y : Finset V → E → ℝ) := ∀ w ⊆ s, Good P.ρ (Y w)
def Budget (P : Data G s E) (z r : ℝ) (p : Law s) :=
  ∀ Y, Valid P Y → p.E (fun w => P.value z w (Y w)) + r/4 ≤ 12*z*P.ε

def Supported (p : Law s) (f : Finset V → Prop) :=
  ∀ g h, (∀ w ⊆ s, f w → g w ≤ h w) → p.E g ≤ p.E h

lemma small (hz : 0 ≤ z) (zx : z ≤ P.X) (pu : p.E unit ≤ 1) (h : Budget P z r p) :
    100*r ≤ P.R := by
  obtain ⟨y,gy,eq⟩ := P.constant
  have b := p.mono (F:=(-(3/2)*P.ρ) • unit) (H:=fun w => P.value z w y)
    (fun w hw => by simpa only [Pi.smul_apply,smul_eq_mul,unit,mul_one,eq] using P.lower hz zx hw gy)
  rw [map_smul,smul_eq_mul] at b
  linarith only [b,h (fun _ => y) (fun _ _ => gy),P.tiny,P.es,P.rp,
    mul_le_mul_of_nonneg_right zx P.ep,mul_le_mul_of_nonneg_left pu P.pos.le]

def trim (p : Law s) (f : Finset V → Prop) : Law s where
  E := {
    toFun := fun g => p.E (fun w => if f w then g w else 0)
    map_add' := fun g h => by
      rw [← Eadd]; congr 1; ext w; split <;> simp
    map_smul' := fun c g => by
      rw [RingHom.id_apply,smul_eq_mul,← Emul]; congr 1; ext w; split <;> simp }
  pos := fun g hg => p.pos _ (fun w hw => by split; exact hg w hw; exact le_rfl)

lemma trimmed (p : Law s) (f : Finset V → Prop) :
    Supported (trim p f) f := by
  intro g h le
  apply p.mono
  intro w hw
  split
  · exact le w hw (by assumption)
  · exact le_rfl

lemma remove {f : Finset V → Prop} {g : Finset V → ℝ}
    (h : ∀ w ⊆ s, 0 ≤ g w) : (trim p f).E g ≤ p.E g :=
  p.mono fun w hw => by split; exact le_rfl; exact h w hw

def excess (p : Law s) (f : Finset V → Prop) :=
  p.E (fun w => if f w then 0 else (1:ℝ))

lemma excess_pos (p : Law s) (f : Finset V → Prop) : 0 ≤ excess p f :=
  p.pos _ fun _ _ => by split <;> norm_num

lemma clean_budget (hz : 0 ≤ z) (zx : z ≤ P.X) (h : Budget P z r p) :
    let f := Safe P.A (P.B z)
    Budget P z (r+excess p f) (trim p f) := by
  intro f Y hy
  have pick (w : Finset V) : ∃ x, w ⊆ s → Good P.ρ x ∧
      (if f w then P.value z w (Y w) else 0) + (1/4)*(if f w then 0 else 1) ≤
      P.value z w x := by
    by_cases hw : w ⊆ s
    · by_cases a : f w
      · exact ⟨Y w,fun _ => ⟨hy w hw,by simp [a]⟩⟩
      obtain ⟨x,gx,l⟩ := P.alarm hz zx hw a
      exact ⟨x,fun _ => ⟨gx,by simpa [a] using l⟩⟩
    · exact ⟨Y w,fun u => (hw u).elim⟩
  choose X hx using pick
  have le := p.mono (F:=fun w => (if f w then P.value z w (Y w) else 0) +
    (1/4)*(if f w then 0 else 1)) (H:=fun w => P.value z w (X w)) (fun w hw => (hx w hw).2)
  rw [Eadd,Emul] at le
  change (trim p f).E (fun w => P.value z w (Y w)) + (1/4)*excess p f ≤ _ at le
  linarith only [le,h X (fun w hw => (hx w hw).1)]

lemma advance_budget (hz : 0 ≤ z) (hd : 0 < d) (zx : z+d ≤ P.X) (ds : d ≤ 1/2)
    (ql : P.F*exp (-z)*P.R ≤ q) (pu : p.E unit ≤ 1)
    (supp : Supported p (Safe P.A (P.B z))) (h : Budget P z r p)
    {l : Law s} (step : ∀ g, l.E g = p.E g - d/q*p.E (loss G 0 q g))
    (hq : 1 ≤ q) (mesh : d*(N s*2) ≤ 1) :
    Budget P (z+d) r l := by
  intro Y hy
  let F := fun w => P.value (z+d) w (Y w)
  let H := F - (d/q) • loss G 0 q F
  obtain ⟨y,gy,_⟩ := P.constant
  have pick (w : Finset V) : ∃ x, Good P.ρ x ∧ (w ⊆ s → Safe P.A (P.B z) w →
      H w ≤ P.value z w x + 12*d*P.ε) := by
    by_cases hw : w ⊆ s ∧ Safe P.A (P.B z) w
    · have b : N w ≤ N s := Nat.cast_le.mpr (card_le_card hw.1)
      obtain ⟨a,ha⟩ := transition G hq hd.le (s:=w)
        (le_trans (by gcongr) mesh)
      obtain ⟨x,gx,v⟩ := P.update hz hd zx ds ql hw.1 hw.2 a ha Y hy
      rw [ha] at v
      exact ⟨x,gx,fun _ _ => v⟩
    exact ⟨y,gy,fun b c => (hw ⟨b,c⟩).elim⟩
  choose X hx using pick
  have a := supp H ((fun w => P.value z w (X w)) + (12*d*P.ε) • unit)
    (fun w hw b => by simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit,mul_one] using (hx w).2 hw b)
  have eq : p.E H = l.E F := by unfold H; rw [map_sub,map_smul,smul_eq_mul,step]
  rw [eq,map_add,map_smul,smul_eq_mul] at a
  change l.E F + _ ≤ _
  have := P.ep
  linarith only [a,h X (fun w _ => (hx w).1),
    mul_le_of_le_one_right (show 0 ≤ 12*d*P.ε by positivity) pu]


lemma order_cost {l : Law s} (supp : Supported p (Safe P.A (P.B z)))
    (hz : 0 ≤ z) (zx : z ≤ P.X)
    (step : ∀ g, l.E g = p.E g - d/q*p.E (loss G 0 q g))
    (hq : 1 ≤ q) (hd : 0 < d) (mesh : d*(N s*2) ≤ 1) (f : Finset V → Prop) :
    l.E N - (trim l f).E N ≤ (4*N s*exp (-z))*excess l f := by
  let a := 4*N s*exp (-z)
  let H := fun w => (if f w then N w else 0) + a*(if f w then 0 else 1)
  have h : l.E N ≤ l.E H := by
    have lem (g) : l.E g = p.E (g - (d/q) • loss G 0 q g) := by
      rw [step,map_sub,map_smul,smul_eq_mul]
    rw [lem,lem]
    apply supp
    intro w hw safe
    have b : N w ≤ N s := Nat.cast_le.mpr (card_le_card hw)
    obtain ⟨u,hu⟩ := transition G hq hd.le (s:=w) (le_trans (by gcongr) mesh)
    have z : u.E N ≤ u.E H := by
      refine u.mono fun v hv => ?_
      unfold H
      split
      · simp
      · simp only [mul_one,zero_add]
        exact (show N v ≤ N w from Nat.cast_le.mpr (card_le_card hv)).trans
          (P.order _ hz zx w hw safe)
    rw [hu,hu] at z
    exact z
  unfold H at h
  rw [Eadd,Emul] at h
  exact sub_le_iff_le_add'.mpr h

end Data
end Info
end Discard.Hit
