module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Steps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineEnd
import OAI.NumberTheory.Langlands.GaloisReciprocity.SplitFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.ArchFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.InversionFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.ForwardFinal

/-! Spine closure. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance]
  HaveTower.proved
  _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.spine
  Satake.classify
  backbone

theorem reciprocitySpine [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine] : ReciprocitySpine := by
  have := preSpine_final
  have := forwardSpine_final
  have := baseSpine_final (fun T => isobarSatake T) (fun T => wanted_final T)
  have := inverseSpine_final
  obtain ⟨_, face⟩ := splitSpine_final
  have := weakSpine_final
  have := archSpine_final face
  exact reciprocitySpine_final

end OAI.NumberTheory.Langlands.GaloisReciprocity
