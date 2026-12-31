module

public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.GaloisMap

/-!
# Chosen localizations

For a place `v`, `v.loc` goes from `K` to `v.Comp`, including a chosen extension
to algebraic closures. Its `galMap` goes from the local absolute Galois group
to the global one.
-/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K : Type} [Field K] [NumberField K]

/-- A chosen extension of the embedding into the completion. -/
def Place.loc (v : Place K) : ClosureHom K v.Comp :=
  ClosureHom.of (algebraMap K v.Comp)

@[simp] theorem Place.loc_base (v : Place K) : v.loc.base = algebraMap K v.Comp := rfl

/-- A chosen extension of the embedding into the completion. -/
abbrev FinPlace.loc (v : FinPlace K) := v.toPlace.loc

/-- A chosen extension of the embedding into the completion. -/
abbrev _root_.OAI.NumberTheory.Langlands.NumberField.InfinitePlace.loc (v : InfinitePlace K) := v.toPlace.loc

end OAI.NumberTheory.Langlands
