module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.NormalCrossings
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BoundaryLine
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.DeterminantLine
public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- Relative Kähler differentials. -/
def cotangent (f : X ⟶ S) : ModSh.{0, 0, 0} X.𝒪 :=
  (DiffSh.rel (LogSch.unitsMap f).log).omega

/-- Relative canonical bundle. Intended hypothesis: smooth of constant
relative dimension. (For example smooth over field with X integral.) -/
def canonical (f : X ⟶ S) : X.Line :=
  (cotangent f).detLine

/-- The line `K_X + D` for a reduced boundary. -/
def logCanonical (f : X ⟶ S) (D : Set X) : X.Line :=
  canonical f * boundaryLine D

/-- Relative logarithmic differentials for the Zariski divisorial log structure.
For use principally with simple normal crossings over a field. -/
def logCotangent (f : X ⟶ S) (D : Set X) : ModSh.{0, 0, 0} X.𝒪 :=
  (DiffSh.rel ((LogSch.divisorial X Dᶜ).toUnits f).log).omega

end OAI.NumberTheory.Vojta.Geometry
