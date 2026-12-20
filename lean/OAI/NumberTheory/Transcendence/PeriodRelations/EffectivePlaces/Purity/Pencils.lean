module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Cohomology

/-!
# Geometry of the pencil

Required variant of `Deep.Weil.PencilSpec`: retains compatibility
of union with product; even dimension even in characteristic two.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

/-- Geometry for Weil purity. -/
class Geometry : Prop where
  setup {k : Type} [Field k] [IsAlgClosed k]
    (X : SchFT k) [IsProjective X.π] [Smooth X.π]
    (d : ℕ) (hd : 3 ≤ d) (hev : Even d) (hdim : ∀ x : X.X, X.π.rdim x = d) :
    ∃ s : Setup X d,
      s.u₁ ≫ s.iU = prodMap s.iY (𝟙 X) ∧
      s.u₂ ≫ s.iU = prodMap s.iY (𝟙 X) ≫ reverse X _
