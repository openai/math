module

public import OAI.ArithmeticGeometry.Langlands.AvatarAPI.GlobalAPI
public import OAI.ArithmeticGeometry.Langlands.LocalAvatar.LocalAPI
public import OAI.NumberTheory.Langlands.GlobalReciprocity
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FrobAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.GrunwaldAPI
public import OAI.NumberTheory.Langlands.FreshTheorem.Fresh
public import OAI.NumberTheory.Langlands.PNT.PNTDensity

/-!
The P8 assembly's secondary cut (across the raw arithmetic inputs).
Independent of motion/automorphic and its spines.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands

class Backbone [PeriodRings] [LocalWDData] : Prop where
  localreciprocity : LocalReciprocity
  globalreciprocity : GlobalReciprocity
  geoapi : GeoAPI
  weightconjugation : WeightConjugation
  geoweightpurity : GeoWeightPurity
  indgeomapi : IndGeomAPI
  indfrobapi : IndFrobAPI
  localwdtheory : LocalWDTheory
  localavatar : LocalAvatar
  avatarapi : AvatarAPI
  grunwaldapi : GrunwaldAPI
  freshtheorem : FreshTheorem
  pnt_frobeniusdensity : PNT.FrobeniusDensity

namespace Backbone

attribute [instance]
  localreciprocity
  globalreciprocity
  geoapi
  weightconjugation
  geoweightpurity
  indgeomapi
  indfrobapi
  localwdtheory
  localavatar
  avatarapi
  grunwaldapi
  freshtheorem
  pnt_frobeniusdensity

end Backbone

end OAI.NumberTheory.Langlands.GaloisReciprocity
