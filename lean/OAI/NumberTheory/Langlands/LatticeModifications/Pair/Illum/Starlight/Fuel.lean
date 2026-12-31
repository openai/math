module
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Coinage
public import OAI.NumberTheory.Langlands.Stock.Tight.TightBind

/-! # Starlight for the horizontal rank setting -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


/-- Constant year in a tight stock. We only use yaw in the objective
aperture, not in horizontal movement between bare objectives. All slots of
a gallery share one fuel. -/
structure Starlight where
  K : Ac.{0}
  [tensorK : Tensor K]
  [linear : QLinear K]
  H : Ac.{0}
  [abel : Abel H]
  [tensor : Tensor H]
  [measured : Measured H]
  [meas : TensorMeasured H]
  T : Store.{0}
  W : Stock H T
  [sound : W.Sound]
  scale : W.F.Scales 1
  t : TFun K H
  tight : W.Tight t
  S : Script
  gear : S.Record → Graded t.Expansion Grade
  rolesSeed : Set ℕ
  rolesTest : Set ℕ
  regionSeed : T.Region
  regionTest : T.Region
  stampAux : ℚ → t.Expansion

namespace Starlight
attribute [instance] tensorK linear abel tensor measured meas sound

variable (f : Starlight)

abbrev B := f.tight.armor.B

@[instance_reducible]
def y : Year f.K f.S where
  bench := f.B
  gear := f.gear
  rolesSeed := f.rolesSeed
  rolesTest := f.rolesTest
  regionSeed := f.regionSeed
  regionTest := f.regionTest
  stampAux := f.stampAux
  lamp := f.tight.armor.lamp ()
  wires := f.t.expand

abbrev years (I : Type) : Years f.K (f.S.theme I) := fun _ => f.y
abbrev records (I : Type) := (f.S.theme I).Records

abbrev binding (I : Type) :
    Bench.Binding (fun _ : I => f.B) (fun _ => f.W) :=
  ⟨fun _ => f.tight.bind,fun _ => f.tight.fits⟩

abbrev setting {I} (U : UFrame I) := (f.binding I).setting U
end Starlight

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
