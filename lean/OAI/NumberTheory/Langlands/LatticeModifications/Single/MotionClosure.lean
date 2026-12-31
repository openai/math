module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.PaletteMotionAPI.PaletteMotion
import OAI.NumberTheory.Langlands.LatticeModifications.Single.PaletteMotionProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.PanLaw.PanClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure

/-!
# Palette motion API
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open Filter Pair Pair.Illum

attribute [local instance] CoreLaw.proved PanLaw.proved
  ValueAPI.proved PlotAPI.proved

theorem paletteMotionAPI : PaletteMotionAPI := by
  exact palette_of

theorem motionAPI : MotionAPI := by
  have := Emission.bareDepotLaw
  exact motion_of

end OAI.NumberTheory.Langlands.LatticeModifications.Single
