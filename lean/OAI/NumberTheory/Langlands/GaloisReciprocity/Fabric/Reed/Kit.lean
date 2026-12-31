module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FormComplete
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Win
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loss
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI

/-!
# Local API boundary

Packaging hypotheses for the assembly of surfaces. Here and downstream,
new instance providers for this packaging are scoped (`Workshop`).
The tool kit collects background arithmetic APIs; a loft collects our own
leakage results on a given atlas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base}

class Kit : Prop where
  tilt : Arith.HaveTiltTrick
  forms : BaseFormCompleteAPI
  active : ActiveAPI
  gamma : GammaAPI
  length : HaveDiagLength
  source : LevelSourceAPI
  raw : Seat.RawAPI
  charge : Arith.ChargeTensorAPI

namespace Workshop
attribute [scoped instance] Kit.tilt Kit.forms Kit.active Kit.gamma Kit.length Kit.source Kit.raw
  Kit.charge
attribute [scoped instance] Base.formComplete
end Workshop

open scoped Workshop

class House (T : Tower B) : Prop where
  valid : T.Valid
  countable : SecondCountableTopology T.K

namespace Workshop
attribute [scoped instance] House.valid House.countable
end Workshop

variable [B.Valid] {T : Tower B} {A : T.Atlas}

/-- A valid Reed has good active realization with good diagonal. -/
class Valid (r : Reed A) : Prop where
  realization : r.e.Valid
  diagonal : r.d.Good

namespace Workshop
attribute [scoped instance] Valid.realization Valid.diagonal

scoped instance fullModel (r : Reed A) [r.Valid] : r.M.R.Full :=
  inferInstanceAs r.e.R.Full

scoped instance ambientModel [Kit] (r : Reed A) [r.Valid] : r.M.R.Ambient :=
  inferInstanceAs r.e.R.Ambient

scoped instance formCompleteModel [Kit] (r : Reed A) [r.Valid] : r.M.R.FormComplete :=
  inferInstanceAs r.e.R.FormComplete
end Workshop

class Loft (A : T.Atlas) : Prop where
  valid : A.Valid
  unit : A.Unit
  drain : (drain A).NeBot
  dl (r : Reed A) [r.Valid] : r.DL
  stamped (r : Reed A) [r.Valid] [A.Valid] : r.Stamped
  fledged (r : Reed A) [r.Valid] [A.Valid] : r.Fledged
  leak (r s : Reed A) [r.Valid] [s.Valid] [A.Valid] : r.Leak s
  parity (r s : Reed A) [r.Valid] [s.Valid] : r.Parity s

namespace Workshop
attribute [scoped instance] Loft.valid Loft.unit Loft.drain Loft.dl Loft.stamped Loft.fledged
  Loft.leak Loft.parity
end Workshop

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
