module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic
public import OAI.NumberTheory.RankCircuits.Rich.Tokens

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

set_option autoImplicit false

variable {I : Obj.{3}} {α : I → Type*}
  {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]

/-- A total transition admitting rich lifts gives a hypernatural trajectory
on rich families. -/
theorem Minted.path (m : Minted α) (init : ∀ i, α i) (l : Richly init)
    (r : ∀ i, ℕˢ → α i → α i → Prop)
    (step : ∀ (J : Obj.{3}) (u : J → I), IsInternal u →
      ∀ (n : J → ℕˢ), IsInternal n →
      ∀ (x : ∀ j, α (u j)), Richly x →
      ∃ y : ∀ j, α (u j), Richly y ∧ ∀ j, r (u j) (n j) (x j) (y j)) :
    ∃ z : ∀ i, ℕˢ → α i,
      Richly (fun q : I ×ᵢ fixed ℕ => z (ifst q) (isnd q)) ∧
      (∀ i, z i 0 = init i) ∧
      ∀ i n, r i n (z i n) (z i (n+1)) := by
  obtain ⟨a⟩ := m
  obtain ⟨_,⟨s,rfl⟩,rfl⟩ := a.lift (fun i => i) _ (by is_internal) l
  obtain ⟨y,g,h⟩ := step (I ×ᵢ fixed ℕ ×ᵢ a.T) ifst (by is_internal)
    (fun p => ifst (isnd p)) (by is_internal) _
    (a.rich ifst (fun p => isnd (isnd p)) (by is_internal) (by is_internal))
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := a.lift _ y (by is_internal) g
  have : ∃ f : I ×ᵢ fixed ℕ ⟶ᵢ a.T,
      (∀ i, f (ipair i 0) = s i) ∧
      ∀ i n, f (ipair i (n+1)) = t (ipair i (ipair n (f (ipair i n)))) := by
    standardize
    exact ⟨fun p => Nat.rec (s p.1) (fun n x => t (p.1,n,x)) p.2,fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨f,e,b⟩ := this
  refine ⟨fun i n => a.get i (f (ipair i n)),
    a.rich _ _ (by is_internal) (by is_internal), fun i => by simp only [e], ?_⟩
  intro i n
  simp only [b]
  have g (p : I ×ᵢ fixed ℕ ×ᵢ a.T) (i) (eq : ifst p = i) :
      r i (ifst (isnd p)) (a.get i (isnd (isnd p))) (a.get i (t p)) := by
    subst i; exact h p
  simpa using g (ipair i (ipair n (f (ipair i n)))) i (by simp)

end OAI.NumberTheory.RankCircuits.NSA
