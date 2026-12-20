module
public import OAI.NumberTheory.RankCircuits.NSA.Pouch

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

theorem boughs {X : Type} (ok done : X → Prop) (height : X → ℝ)
    (δ : ℝ) (r : ℕ) (packet : X → (Fin r → X) → Prop)
    (nonneg : ∀ x, ok x → 0 ≤ height x)
    (step : ∀ x, ok x → ¬done x →
      ∃ f, packet x f ∧ ∀ i, ok (f i) ∧ height (f i) ≤ height x - δ)
    (n : ℕ) (x : X) (hx : ok x) (hx' : height x < n * δ) :
    ∃ t : (Fin n → Fin (r+1)) → X, (∀ a, ok (t a)) ∧ (∃ a, t a = x) ∧
      ∀ a, ¬done (t a) → ∃ f, packet (t a) f ∧ ∀ i, ∃ b, t b = f i := by
  induction n generalizing x with
  | zero => exact False.elim ((nonneg x hx).not_gt (by simpa using hx'))
  | succ n ih =>
    by_cases h : done x
    · exact ⟨fun _ => x,fun _ => hx,⟨fun _ => 0,rfl⟩,fun _ hh => False.elim (hh h)⟩
    obtain ⟨f,hf,k⟩ := step x hx h
    choose t a b c using fun i => ih (f i) (k i).1
      ((k i).2.trans_lt (by push_cast at hx'; linarith))
    let T (p : Fin (n+1) → Fin (r+1)) : X :=
      Fin.cases x (fun i => t i (Fin.tail p)) (p 0)
    have extend (i : Fin r) y (h : ∃ b, t i b = y) : ∃ p, T p = y := by
      obtain ⟨z,rfl⟩ := h
      exact ⟨Fin.cons i.succ z, by simp [T]⟩
    refine ⟨T,fun p => ?_,⟨fun _ => 0,rfl⟩,fun p => ?_⟩
    · unfold T
      cases p 0 using Fin.cases
      · exact hx
      · exact a _ _
    · change ¬done (Fin.cases x _ (p 0)) →
        ∃ g, packet (Fin.cases x _ (p 0)) g ∧ ∀ i, ∃ b, T b = g i
      cases p 0 using Fin.cases with
      | zero => exact fun _ => ⟨f,hf,fun i => extend i _ (b i)⟩
      | succ i =>
        intro hp
        obtain ⟨g,hg,h⟩ := c i (Fin.tail p) hp
        exact ⟨g,hg,fun j => extend i _ (h j)⟩

end OAI.NumberTheory.RankCircuits.VF.Forge
