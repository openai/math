module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.IsobarProof
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Returns
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Wanted.Guarantee
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Launch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Separate
import OAI.ArithmeticGeometry.Langlands.Marker
import OAI.NumberTheory.Langlands.GaloisReciprocity.ArchProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.LinesProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.RadialTime
import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Connectors

/-!
Some steps on the spine.
Actually proven at arbitrary data with the indicated axioms (`Backbone`).
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands

variable [PeriodRings] [LocalWDData] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine] [Backbone]

attribute [local instance] packetRule

section -- (local instances)

attribute [local instance]
  inflateRule archAPI satakeAPI lines_of_picard timeAPI_of_picard

theorem preSpine_final : PreSpine := by
  exact {
    arch _ := inferInstance
    satake _ := inferInstance
    lines _ := inferInstance
    time _ := inferInstance
    adj _ := adjAPI _
    lift _ := liftRulesAPI
  }

end

attribute [local instance]
  tensorSS artGeo markerAPI artSep splitLoc

theorem returns_final [PreSpine] {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] :
    Returns T.K := by
  exact Descent.returns_of_inputs T.K

theorem baseSpine_final [ForwardSpine]
    (iso : ∀ {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], IsobarSatake)
    (want : ∀ {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], Wanted T.K) :
    BaseSpine := by
  exact {
    toForwardSpine := inferInstance
    weak T :=
      letI := iso T
      Descent.weak_of_wanted T.K (want T)
  }

theorem weakSpine_final [SplitSpine] : WeakSpine := by
  exact {
    toSplitSpine := inferInstance
    away _ := Selection.awayTrace
    backward _ := backward
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity
