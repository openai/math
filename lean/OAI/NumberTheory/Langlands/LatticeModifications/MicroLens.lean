module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge

/-!
# Hardware microscopes

Each badge and zoom setting has a microscope. This allows slots and
lanes to carry mixed rates, yet physical registers indexed by
badge and zoom are unaffected by the actual zoom settings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

@[ext]
structure MicroLens where
  layer : Badge × ℕ → Micro
  zoom : Badge → ℕ

def MicroLens.micro (l : MicroLens) (b : Badge) : Micro :=
  l.layer (b, l.zoom b)

end OAI.NumberTheory.Langlands.LatticeModifications
