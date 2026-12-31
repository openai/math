module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Plant
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainWax

/-!
# Year offer at a plant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply Filter

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {W : WireSys B.N} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}

namespace Plant
variable [VelocityKit.{0}] (p : Plant o l W y)

def wax (a : ℝ) (w : Sigils) : Query (B.Cuts S W w) :=
  fun n k => Terrain.wax o p.t p.blot (some p.pose) a w n (p.turn.app k)

/-- Accuracy on horizontal wires (before visiting) at all finite precisions,
in the chosen regime. -/
def Bloom (a : ℝ) (U : UFrame I) (A : Badges) (z : I → Badge → ℕ) : Prop :=
  Query.Possible U.f (fun i => p.wax a (A.withZoom (z i)))

end Plant
end OAI.NumberTheory.Langlands.LatticeModifications.Calla
