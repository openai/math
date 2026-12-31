module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.ArithmeticGeometry.Langlands.PurityClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.FRep.Geom
import OAI.NumberTheory.Langlands.FRep.LocalFrob
import OAI.ArithmeticGeometry.Langlands.LocalFinal
import OAI.ArithmeticGeometry.Langlands.GlobalClosure
import OAI.NumberTheory.Langlands.GlobalReciprocityClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.FreshClosure
import OAI.NumberTheory.Langlands.GrunwaldClosure
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelsFinal

/-! Spine closure. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands

open scoped Period.Canonical LocalWD.Canonical

open scoped Geo.Canonical

attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.goodPrimeTheorem
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.labelledAPI
  FRep.indFrobAPI

theorem backbone : Backbone := by
  exact {
    localreciprocity := localReciprocity
    globalreciprocity := globalReciprocity
    geoapi := inferInstance
    weightconjugation := weightConjugation
    geoweightpurity := geoWeightPurity
    indgeomapi := FRep.indGeomAPI
    indfrobapi := FRep.indFrobAPI
    localwdtheory := inferInstance
    localavatar := localAvatar
    avatarapi := avatarAPI
    grunwaldapi := grunwaldAPI
    freshtheorem := freshTheorem
    pnt_frobeniusdensity := PNT.frobeniusDensity
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity
