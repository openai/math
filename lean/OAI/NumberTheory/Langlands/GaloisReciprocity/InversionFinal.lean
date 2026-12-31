module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Early

import OAI.NumberTheory.Langlands.GaloisReciprocity.Inversion
import OAI.ArithmeticGeometry.Langlands.ZpMatRep.RedBoundsClosure
import OAI.NumberTheory.Langlands.PNT.ClosureSharpChebotarev
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bakery.BakeryFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Closure
import OAI.NumberTheory.Langlands.GaloisReciprocity.RibbonProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.GatewayFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.CanopyClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.HeightFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineMeridian
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.TableAPI.InverseClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.AirwavesService.AirwavesFinal

/-! Closure of Inversion. -/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands

open scoped Period.Canonical LocalWD.Canonical

theorem inverseSpine_final [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine] [Backbone] [BaseSpine] :
    InverseSpine := by
  have := haveLeaf
  have := Angular.gateway
  have := PNT.sharpChebotarev
  have := Table.TableAPI.proved
  have := Chamber.AirwavesService.proved
  have := ZpMatRep.redBounds
  have := Inverse.height
  exact inversion haveMeridian PNT.SharpChebotarev.law Angular.Ribbon.theorem_proved Tiles.heights Bakery.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity
