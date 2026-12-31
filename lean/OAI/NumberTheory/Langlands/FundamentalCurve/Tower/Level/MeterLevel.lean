module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.MeterEngine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Boiler
public import OAI.NumberTheory.Langlands.ShadowLevel
public import OAI.NumberTheory.Langlands.LScalar

/-!
# Arithmetic engine and boiler for Level wires

The engine interprets *all* arrows in ambient arithmetic;
the boiler interprets *rational* arrows in horizontal arithmetic.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section

open ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)
variable [SecondCountableTopology T.K]

/-- The ambient engine. -/
def engine : L.wires.Engine B.R where
  gen := B.R.ng
  scalar := RingHom.id _
  form X := (B.R.ofNG X).form

/-- The horizontal boiler. -/
def boiler : L.wires.Boiler L.H where
  bundle := L.wire
  scalar := L.scalarHom
  take := L.downArrow

/-- Running laws. `form_tensor` is stricter than engine tensoriality. -/
class Running : Prop where
  engine_valid : L.engine.Valid
  form_tensor (X Y : B.R.NG) :
    (L.engine.form X).tensor (L.engine.form Y) = L.engine.form (X ⊗ₒ Y)
  boiler_valid : L.boiler.Valid
  boiler_tensorial : L.boiler.Tensorial
  liftArrow_pole {X Y : B.R.NG} (f : Mor (L.wire X).gen (L.wire Y).gen) :
    (B.R.ofNG X).form.pole (B.R.ofNG Y).form (B.R.ng.map (L.liftArrow f)) =
    (L.wire X).form.pole (L.wire Y).form f
  liftArrow_genericScalar (X : B.R.NG) (a : B.k) :
    L.liftArrow (L.H.genericScalar L.scalarHom a (L.wire X).gen) =
    B.R.scalarNG a X

export Running (engine_valid boiler_valid boiler_tensorial liftArrow_pole liftArrow_genericScalar)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
