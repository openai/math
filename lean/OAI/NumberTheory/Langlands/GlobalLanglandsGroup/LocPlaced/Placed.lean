module

public import OAI.NumberTheory.Langlands.Frob
public import OAI.NumberTheory.Langlands.Prime

/-! Local maps factor through actual stabilizers. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasLoc K] [Stabilizers K]

class LocPlaced : Prop where
  fin {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) (v : FinPlace F) :
      ∃ x : PlacePt K, x.place ι = v ∧ ∀ wu, locFin K ι v wu ∈ x.DF ι
  inf {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) (v : InfinitePlace F) :
      ∃ x : PlacePt K, x.place ι = v ∧ ∀ w, locInf K ι v w ∈ x.DF ι
  aFrob_mem {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) (v : FinPlace F) :
      aFrob K ι v ∈ frobs K ι v

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
