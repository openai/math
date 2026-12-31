module
public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirBase

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications
variable {I : Type}

/-- Center-brew of Cloud years. Station-independent. -/
structure River (I : Type) where
  A : I → Cloud
  [ql (i) : QLinear (A i).C]

namespace River
attribute [instance] ql
variable (R : River I) (U : UFrame I)
abbrev P (i) := (R.A i).center
abbrev bench (i) := (R.A i).bench
abbrev thread := Bench.thread U R.bench

instance (i) : QLinear (R.P i).C := R.ql i

variable [Wires.ExtensionKit.{0, 0}]

abbrev eye (w : Width) : Bench.Setting U R.bench where
  H i := ((R.A i).armor.socket w).H
  eye i := (R.A i).armor.eye w
  one := tendsto_const_nhds

end River
end OAI.NumberTheory.Langlands.Reservoir
