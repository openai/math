module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.FlagSeparation

/-!
Credentials before the acceleration hypothesis of pairing.

Use `Equipped` on the system side and `Entry` on the actor side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Arming

set_option autoImplicit false
open DG Emission Supply Exchange.Borealis Pair Pair.Illum
open scoped Ac

variable [Serre.Available.{0}] [Db.Law]
variable {N M : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  [Tensor M] [Abel M] [Measured M]

/-- Actor credentials: `N` neutral for directions, `M` horizontal.
`f` is for the system used as target of an acceleration.
Enter with `i.HC` to use calibration. -/
structure Entry (f : Starlight) (i : TFun N M) (j : TFun M f.H) : Prop where
  scaleN : i.Scales 1
  scale : j.Scales 1
  external : (i.seq j).External
  greeting : Greeting (f := f) (i.seq j)
  measured : TensorMeasured M
  measuredN : TensorMeasured N
  lengths : AllLengths M
  lengthsN : AllLengths N
  seed : ∃ _ : QLinear M, HasSeed M
  rationalN : QLinear N
  current : Current M
  batteries : BatteryRich M
  beacon : Beacon M

variable {I : Type}

/-- Price credentials on a system; all modes, all width predicates. -/
structure Equipped (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) : Prop where
  spool : Nonempty (Spool f U)
  exists_bare (e : Spool f U) (c) : Nonempty (Bare e F m c (fun _ => True))
  lively {e : Spool f U} {c wide} (x : Bare e F m c wide) : Lively x.focus
  complete {e : Spool f U} {c wide} (x : Bare e F m c wide) {z} :
    c = .full → z ∈ x.O.L.tube → (x.O.venue.P.price z).Complete

end OAI.NumberTheory.Langlands.LatticeModifications.Arming
