module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Vesper
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Sail
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style.Level
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Tori.FitProof

/-!
# Twilight Geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

theorem vesper : Vesper := by
  refine ⟨fun h => h.shines, fun h c => h.sky c, fun h c => h.sailing c,
    fun s _ _ l m ban _ U => ?_⟩
  have := haveLocale
  have := Tori.fit
  exact s.shares l m m.geometry_OK ban U.f

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
