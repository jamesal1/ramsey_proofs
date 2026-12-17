module
public import CliqueRead

/- When all pins and all clique edges pass, tracking selects a single
payoff. Its parameter is the number of hits, with no independence
assumption on the tested relation. -/
@[expose] public noncomputable section
namespace Comparison.Relabel
open Support Marks Align Normalize Tests Flags Catalogue

variable {J : Type} {m : ℕ}

def lastPart (k : ℕ) : J ⊕ Fin m → J ⊕ Fin (m+k) :=
  Sum.map id (fun u => ⟨u.val+k,by omega⟩)

theorem track_point (i : Bool) (k : ℕ) (q : Rule J) (y : J)
    (f : ℕ → Test J m) (a : Rel (J ⊕ Fin (m+k))) (n : Fin k → ℕ)
    (hp : ∀ u, q (sub a (extend Sum.inl (.inr (front m u)))) = 1)
    (he : ∀ u v : Fin k, u < v →
      tone i a (.inr (front m u)) (.inr (front m v)) = 1)
    (hy : ∀ u, tone i a (.inl y) (.inr (front m u)) = (n u : ℝ))
    (hn : ∀ u, n u ≤ 1) :
    track i k q y f a = f (∑ u, n u) (sub a (lastPart k)) := by
  induction k generalizing J with
  | zero =>
    have eq : (lastPart 0 : J ⊕ Fin m → J ⊕ Fin m) = id := by
      funext t; cases t <;> rfl
    rw [track,eq,Finset.univ_eq_empty,Finset.sum_empty]
    rfl
  | succ k ih =>
    have h0 : q (sub (sub a bindPos) Sum.inl) = 1 := by
      have h : bindPos ∘ Sum.inl = extend (Sum.inl : J → J ⊕ Fin (m+k+1)) (.inr 0) := by
        funext x; cases x <;> rfl
      change q (sub a (bindPos ∘ Sum.inl)) = 1
      rw [h]; exact hp 0
    have hp' (u : Fin k) :
        next q i (sub (sub a bindPos) (extend Sum.inl (.inr (front m u)))) = 1 := by
      let g := extend (Sum.inl : Option J → Option J ⊕ Fin (m+k)) (.inr (front m u))
      have h : bindPos ∘ g ∘ Option.map some =
          extend (Sum.inl : J → J ⊕ Fin (m+k+1)) (.inr (front m u.succ)) := by
        funext x; cases x <;> rfl
      change q (sub a (bindPos ∘ g ∘ Option.map some)) * _ = 1
      rw [h,hp,one_mul]
      cases i <;> exact he 0 u.succ (Fin.succ_pos _)
    have step (g : ℕ → Test J m) :
        track i k (next q i) (some y) (fun t => rename some (g t)) (sub a bindPos) =
          g (∑ u : Fin k, n u.succ) (sub a (lastPart (k+1))) := by
      rw [ih _ _ _ _ (fun u => n u.succ) hp'
        (fun u v huv => by cases i <;> exact he u.succ v.succ (Fin.succ_lt_succ_iff.mpr huv))
        (fun u => by cases i <;> exact hy u.succ) (fun u => hn u.succ)]
      apply congrArg (g _)
      have e : bindPos ∘ lastPart k ∘ Sum.map some id =
          (lastPart (k+1) : J ⊕ Fin m → J ⊕ Fin (m+(k+1))) := by
        funext t
        cases t with
        | inl => rfl
        | inr u => rfl
      exact congrArg (sub a) e
    have t : tone i (sub (sub a bindPos) Sum.inl) (some y) none = (n 0 : ℝ) := by
      cases i <;> exact hy 0
    rw [track,summation,fresh,gate,h0,one_mul,plus,gate,gate,t,step (fun l => f (l+1)),step f,
      Fin.sum_univ_succ]
    have h := hn 0
    rcases (show n 0 = 0 ∨ n 0 = 1 by omega) with hu|hu <;> simp [hu,add_comm]

end Comparison.Relabel
