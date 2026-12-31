module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Mixed
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Mixed.MixedProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.TransferProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Separate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Connectors
import OAI.ArithmeticGeometry.Langlands.Marker
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Steps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineEnd
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure

/-!
# Standalone descent implications, closure
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent

open ArithmeticGeometry.Langlands FundamentalCurve GlobalLanglandsGroup

open scoped Period.Canonical
open scoped LocalWD.Canonical

attribute [local instance]
  HaveTower.proved
  spine
  Satake.classify
  backbone
  tensorSS artGeo markerAPI

theorem reductions : ForwardReduction ∧ InverseReduction := by
  obtain ⟨B, _⟩ := HaveBase.valid
  obtain ⟨T, _⟩ := HaveTower.valid B
  have := preSpine_final
  have := isobarSatake T
  obtain ⟨E, _, _, hE, _⟩ := FreshTheorem.exists_fresh ∅ Set.finite_empty
  exact ⟨descent_of_inputs T.K, parity_of_inputs T.K hE⟩

theorem preservation : Mixed.Preservation := by
  obtain ⟨B, _⟩ := HaveBase.valid
  obtain ⟨T, _⟩ := HaveTower.valid B
  have := preSpine_final
  have := isobarSatake T
  intro p _ ι
  exact Mixed.preservation_of_inputs T.K (Fun.transferCoeff T.K) ι

end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent
