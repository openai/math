module

public import OAI.NumberTheory.Langlands.Ram.ClearBreaks
import OAI.NumberTheory.Langlands.Ram.JumpBuild

/-!
# Clearing breaks
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology


theorem clearBreaks : ClearBreaks := by
  intro K _ _ _ r hr
  rcases hr.eq_or_lt with h|h
  · subst r
    exact ⟨K,inferInstance,inferInstance,inferInstance,.id K,continuous_id,0,by simp⟩
  obtain ⟨L,_,_,_,_,_,h⟩ := exists_clear_ended K r h
  exact ⟨L,_,_,_,algebraMap K L,(isometry_algebraMap K L).continuous,h⟩

end OAI.NumberTheory.Langlands.Ram
