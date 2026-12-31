module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

/-!
# A neighborhood of a patch

A variation on `Covers`: the slots have prescribed shape and common
tags that are residual through a lower-bound depth, but we no longer
prescribe exact limit tags. Likewise clock colors may be perturbed.
Intended when the lower stencil must be uniform across station changes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {I : Type*} {y : ℕ → S.QuakeShape}

variable (L : Patch l)

/-- Slots, tags, width, clock assumptions. `d`: lower bound on tag depth
through which the limit agrees with residual `p`. `δ`: tolerance on limiting
clocks, also fraction of width allowed lost. -/
structure Around (d δ : ℝ) (r : Station I l y) (A : Badges) : Prop where
  slots : A.slots = L.slots
  shape : ∀ z ∈ L.slots, y z = L.q.shape
  pair : ∀ i, (r.v i).tag L.base = (r.v i).tag L.arm
  pair0 : r.v0.tag L.base = r.v0.tag L.arm
  shallow : ∀ i, (r.v0.tag L.base i).α - p.val ∈ Tags.integralDepth p _ d
  stock : ∃ core ⊆ A,
    (∀ b ∈ core, ∀ a ∈ core, ∀ i, r.micro i b = r.micro i a) ∧
    (∀ b ∈ core, dist (r.s0.color b.col) (L.color b.col) ≤ δ) ∧
    (∀ a ∈ L.face, (1-δ) * L.width a ≤
        ∑ b ∈ core, if b.col = a then (r.x b).width else 0)

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
