module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Balanced

/-!
# Compositional interface for mixed erasure

The MS often uses erasure on **several** partners at once. Here is
a small interface for combining edge selections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

variable {L ι κ Ω : Type*} [SemilatticeSup L] [OrderBot L] [Fintype ι]

/-- A Mixer gives an acceptance criterion for messages addressed
to a family of vertices. Each message has:
* a target vertex `i`
* a color set (`s : Set Ω`)
* a subobject
* a weight

Whenever a family of messages (one per vertex) is accepted, their
joint rank is given by an erasure formula.

Messages combine when their color sets are disjoint. For example,
edges from disjoint partners use disjoint colors. -/
structure Mixer (Ω : Type*) (r : L → ℝ) (m : ι → ℝ) (ε : ℝ) where
  accepts : ι → Set Ω → L → ℝ → Prop
  empty (i s) : accepts i s ⊥ 0
  mono {i s t x a} : s ⊆ t → accepts i s x a → accepts i t x a
  union {i s t x y a b} :
    Disjoint s t → accepts i s x a → accepts i t y b → accepts i (s ∪ t) (x ⊔ y) (a + b)
  estimate {X : ι → L} {w : ι → ℝ} :
    (∀ i, accepts i Set.univ (X i) (w i)) →
      |r (Finset.univ.sup X) - ∑ i, min (m i) (w i)| ≤ ε

variable {r : L → ℝ} {m : ι → ℝ} {ε : ℝ}

/-- A matrix is compatible with a mixer if any subfamily can be
the message to the target vertex, using the indicated colors. -/
def Mixer.Compatible (M : Mixer Ω r m ε) (s : Set Ω)
    (E : ι → κ → L) (w : ι → κ → ℝ) : Prop :=
  ∀ (i : ι) (J : Finset κ), M.accepts i s (J.sup (E i)) (∑ j ∈ J, w i j)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
