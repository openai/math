module

public import OAI.NumberTheory.Langlands.HilbRep.Representation
public import OAI.NumberTheory.Langlands.SmRep.Constructions

/-!
# Passing to smooth vectors (totally disconnected context)

Here smooth vectors are those fixed by a neighborhood of the identity.
Not to be confused with Lie-smooth vectors (`π.Smooth` in
`OAI.NumberTheory.Langlands.HilbRep.Vector`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type} [Group G] [TopologicalSpace G] (π : HilbRep G)

/-- Smooth vectors. -/
abbrev smSub : Submodule ℂ π := SmRep.smoothVectors π.rep

lemma mem_smSub {x : π} :
    x ∈ π.smSub ↔ ∀ᶠ g in 𝓝 1, π.ρ g x = x := Iff.rfl

variable [IsTopologicalGroup G]

/-- The smooth representation on the subspace of smooth vectors. -/
@[instance_reducible]
def sm : SmRep G := SmRep.smoothPart π.rep

/-- The inclusion of smooth vectors. -/
def smVal : π.sm →ₗ[ℂ] π := π.smSub.subtype

lemma smVal_ρ (g : G) (x : π.sm) : π.smVal (π.sm.ρ g x) = π.ρ g (π.smVal x) := rfl

lemma smVal_injective : Function.Injective π.smVal := Subtype.val_injective

end OAI.NumberTheory.Langlands.HilbRep
