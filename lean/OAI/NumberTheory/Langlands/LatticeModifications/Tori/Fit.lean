module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
public import OAI.NumberTheory.Langlands.MGL.AdelicBasic

/-!
# Fitting toric marks via an omitted place

An application of strong approximation for SLₙ.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

open scoped Pointwise
open _root_.NumberField

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

/-- Free on `S`, diagonal elsewhere. -/
def apartment (S : Set (Place F)) (h : MGL n (Adele F)) : Prop :=
  ∀ v ∉ S, MGL.eval v h ∈ MGL.diag.range

class Fit : Prop where
  dense {n : ℕ} {F : Type} [Field F] [NumberField F] (S : Set (Place F))
      (hS : S.Nonempty) :
    Dense (Set.range MGL.rat * {h : MGL n (Adele F) | apartment S h})

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
