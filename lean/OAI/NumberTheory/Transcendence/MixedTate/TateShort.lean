module

public import OAI.NumberTheory.Transcendence.MixedTate.TateField
public import OAI.NumberTheory.Transcendence.MixedTate.MT.API
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Velocity
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-! Inclusion of mixed Tate period field in triangular geometric velocity family. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups MumfordTate RSys.Pred

def TateShort : Prop := FT ≤ tateShapedField HGeometric

theorem TateShort.assemblyStep (g : MTGeo) (f : MTFrames) : TateShort := by
  refine periodField_le_iff.mpr ?_
  intro n _ _ X hx
  obtain ⟨m,P,e⟩ := f hx
  exact e.generatedBy.matrixField_le.trans (matrixField_le_periodField
    ⟨g _ _ _ _ (tensorClosed_isMixedTate.iso hx e), P, rfl⟩)

end OAI.NumberTheory.Transcendence.MixedTate
