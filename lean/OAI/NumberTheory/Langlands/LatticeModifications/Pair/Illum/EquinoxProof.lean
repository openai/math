module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Equinox
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shallow

/-! # Equinox -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Objective.Scope
variable [Bare.Hand] [Forge.BurstLaw] [OpenWater] [KeystoneLaw] [Upper.Theorem]

theorem equinoxLaw : EquinoxLaw where
  sunlet age _ _ w := by
    obtain ⟨_,o⟩ := age.aboard.stock.has_opening
    exact Edict.hasSunlet o age.scenery.rolesTest w.supports w.nonneg 0
  peers age g := by
    intro a i j w
    obtain ⟨δ,h⟩ := g.swings age (i := widen a.top i) (j := widen a.top j)
      (w := i.w) rfl w.symm
    obtain ⟨t,e⟩ := g.swing h
    exact ⟨⟨δ,h,g.skates (easyPool age h),t,e⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
