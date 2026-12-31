module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tocsin.Alarm
public import OAI.NumberTheory.Langlands.TFun.Wire
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer.Podium
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Rote
import OAI.NumberTheory.Langlands.OpExternal
import OAI.NumberTheory.Langlands.OpWire
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Hear the alarm
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tocsin

open scoped Ac

open Law WireSys
variable [ModelAPI] [RankGenerationAPI]

set_option backward.isDefEq.respectTransparency.types false in
private theorem opposite {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    {T : WireSys N} (m : T.op.Model) (h : T.Audible) : m.wire.External := by
  have heard := h.reflect (m.retro.cut.inv m.retro.surjective)
  let : Abel N.op.op := inferInstanceAs (Abel N)
  exact TFun.External.of_retro
    (TFun.external_of_audible _ m.retro.dense heard)

open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable [PortCriterion] [RankQuotients.{0}] [ZoomKit]

theorem Alarm.fromPractice (W : Palace S) [W.Practiced] :
    Alarm W where
  external P := by
    let t := (W.venue P.p P.e).fullIssuer (W.brightAll P.p P.e).full
    have h : P.out.sys.Audible := t.audible (W.rote P.p P.e)
    exact opposite _ (h.reflect P.turn)

end OAI.NumberTheory.Langlands.LatticeModifications.Tocsin
