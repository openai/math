module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weil
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
public import OAI.NumberTheory.Langlands.MotionWeil
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.MoveArch

import OAI.NumberTheory.Langlands.LocalWeil

/-! The Weil projection at the genuine stage. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [StabProjection K] [HasPicard K] [HasWeilMap K]
  [FullLocal K] [FullLocalBasic K] [GenuineWeil K]
  [FullLocalPicard K] [FullLocalMoveArch K]

theorem locWeil : LocWeil K := by
  obtain ⟨f,h⟩ := HasWeilMap.exists_map (K := K)
  intro F _ _ ι
  exact ⟨f.homF ι, h.homF_surjective ι,
    fun v ↦ ⟨_, h.genuineLocFin (Prolong.std K ι v)⟩,
    fun v ↦ ⟨_, h.locInf (Prolong.std K ι v)⟩⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
