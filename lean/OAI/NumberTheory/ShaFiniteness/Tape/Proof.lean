module

public import OAI.NumberTheory.ShaFiniteness.Tape.Theory
import OAI.NumberTheory.ShaFiniteness.Tape.Chroma
import OAI.NumberTheory.ShaFiniteness.Tape.VerticalPatch
import OAI.NumberTheory.ShaFiniteness.Tape.NeutralProof
import OAI.NumberTheory.ShaFiniteness.Tape.HNProof

namespace OAI.NumberTheory.ShaFiniteness
open scoped Tape.Proof

public theorem tapeTheory : TapeTheory where
  exists_valid S := by
    obtain ⟨P,hP⟩ := S.exists_charts
    obtain ⟨t,rfl,hreg,hlow,hcolor⟩ := P.pad
    have h : t.HasCharts := ⟨hP⟩
    exact ⟨t,{
      toRegister := hreg
      toSaturation := inferInstance
      toGeneration := inferInstance
      toDigits := inferInstance
      toVertical := inferInstance
      toSolutions := inferInstance
      toProfiles := inferInstance
      toHN := inferInstance
      toColors := hcolor
    }⟩

end OAI.NumberTheory.ShaFiniteness
