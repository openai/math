module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.InputDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketTate

/-!
# Concrete geometric inputs

Here "concrete" refers to using actual period rings, as implemented
in the p-adic layer. Still parameterized by the class of geometric
objects and the choice of Tate system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

open Groups Filter

structure RealGeo (geo : GeoPred) (t : Sys ⊥ Unit) : Prop
    extends Numerical geo t pPhi where
  tateSquare : B.TateSquare t
  deRham : AllSys geo (fun _ _ _ _ _ X => X.IsDeRham)
  crystalline : AllSys geo (fun _ _ _ _ _ X => ∀ᶠ p in cofinite, ∀ ι, X.Crystalline p ι)

/-- Assembly node. -/
def RealGeoTheorem : Prop :=
  ∀ geo t, RealGeo geo t → Geometry geo t pPhi

end OAI.NumberTheory.Transcendence.MumfordTate.G
