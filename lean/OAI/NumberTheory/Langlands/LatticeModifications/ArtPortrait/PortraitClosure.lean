module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.MarginPlan
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Margin

import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Vista
import OAI.NumberTheory.Langlands.LatticeModifications.Amplify.Closure

import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Lamp
import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Dawn
import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Gallery
import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Spectrum
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.GD.PositiveClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.SignClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.DuneClosure

/-! Activation of the portrait dictionary. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open Wall
open scoped AG.Concrete Concrete

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S} {Y : Special O}

theorem portraits (v : Y.Valid) : Exhibit Y D := by
  have := AG.chowField R.k R.p
  exact mounted galleries v

theorem screen : ScreenAPI := by
  refine ⟨?_, spectrum⟩
  intro R S D O Y v high p
  have := AG.chowField R.k R.p
  exact flood galleries v high p (dawn Shape.arborLaw p)

-- Radius supplement.
theorem marquee (v : Y.Valid) : Marquee Y D := by
  have := AG.chowField R.k R.p
  exact vista descent Amplify.closure ⟨portraits v,galleries⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
