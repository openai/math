module

public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces

/-!
# Tautness

Assembly spec on extension of cohomology classes to neighborhoods.
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Betti

variable {X : Type} [TopologicalSpace X] {s t : Set X}

@[simps!] def subIncl (h : s ⊆ t) : C(s, t) :=
  ⟨inclusion h, continuous_inclusion h⟩

lemma subVal_subIncl (h : s ⊆ t) : (subVal t).comp (subIncl h) = subVal s := rfl

class Tautness : Prop where
  extend {R X : Type} [Ring R] [TopologicalSpace X] {s : Set X}
    (reg : BettiRegular X) (reg' : BettiRegular s) {i : ℤ} (x : cohom R s i) :
    ∃ U : Set X, IsOpen U ∧ ∃ h : s ⊆ U, ∃ y, pullH R (subIncl h) i y = x
  lift {R X : Type} [Ring R] [TopologicalSpace X] {s : Set X}
    (reg : BettiRegular X) (reg' : BettiRegular s) {i : ℤ} (x : subH R s i) :
    ∃ U : Set X, IsOpen U ∧ ∃ h : s ⊆ U, ∃ y, subForget R h i y = x

end OAI.NumberTheory.Transcendence.Betti
