module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.PeelAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.MarkerAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas.Translation
import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Geo
import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Realization.Gaussian
import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.PeelCollapse

/-! Closure for the P8 response rigidity inputs.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

attribute [local instance] theory peelGeo Canvas.translation

theorem peel : Peel := by
  exact peelOf

theorem markers : Markers := by
  constructor
  intro ι _ _ X _ p b M _ _ _ _ g A _ _ _ dim hc R
  exact ⟨R.Z, R.output_gaussian (R.shadow.resolved (tangentScene p) dim hc) dim⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
