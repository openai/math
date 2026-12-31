module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MixerLamp

/-!
# Uniform tender and mixer budget
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology

variable {I : Type} {J : I → Type}

/-- Uniform upper bound in the limit, also used for empty or
occasionally empty term lists. -/
def Low (U : UFrame I) (x : ∀ i, J i → ℝ) (c : ℝ) :=
  ∀ d, c < d → ∀ᶠ i in U.f, ∀ j, x i j ≤ d

/-- Uniformly negligible (nonnegative scores). -/
abbrev Minute (U : UFrame I) (x : ∀ i, J i → ℝ) := Low U x 0

/-- Selector lemma prototype. -/
theorem Low.select {U : UFrame I} {X : I → Type} (sample : ∀ i, J i → X i)
    (probe : ∀ i, X i → ℝ) {c}
    (h : ∀ a : ∀ i, X i, (∀ᶠ i in U.f, ∃ j, sample i j = a i) →
      ∀ d, c < d → ∀ᶠ i in U.f, probe i (a i) ≤ d)
    (spare : ∀ i, Nonempty (X i)) :
    Low U (fun i j => probe i (sample i j)) c := by
  intro d hd
  by_contra e
  rw [← Ultrafilter.eventually_not] at e
  have f : ∀ᶠ i in U.f, ∃ x, (∃ j, sample i j = x) ∧ ¬ probe i x ≤ d :=
    e.mono fun i u => by
      obtain ⟨j,b⟩ := not_forall.mp u
      exact ⟨_,⟨j,rfl⟩,b⟩
  obtain ⟨a,w⟩ := U.eventually_exists.mp f
  obtain ⟨_,⟨_,n⟩,v⟩ := (w.and (h a (w.mono fun _ => And.left) d hd)).exists
  exact n v

variable (g : Fog I) (u : ∀ i, J i → ℝ)

/-- Budget for annual fusions within a film. -/
def Budget (F : ∀ i, Fuse (fun _ : J i => g.C i) (g.C i)) :=
  ∀ (X : ∀ i, J i → g.C i),
    Minute g.U (fun i j => (g.p i).ν (X i j) / u i j) →
    g.thin.null (fun i => (F i).obj (X i))

variable [∀ i, Fintype (J i)] (mass : I → ℝ)

/-- Weighed average law, with annual mass and arbitrary limited scores.
This is strictly more informative than a budget. -/
structure Balanced (F : ∀ i, Fuse (fun _ : J i => g.C i) (g.C i)) : Prop where
  loose : ∃ c, ∀ᶠ i in g.U.f, mass i ≤ c
  law : ∀ i, ∃ v : J i → ℝ, (∀ j, 0 ≤ v j) ∧ ∑ j, v j = mass i ∧
    ∀ X, (g.p i).ν ((F i).obj X) / g.u i =
      ∑ j, ((g.p i).ν (X j) / u i j) * v j

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
