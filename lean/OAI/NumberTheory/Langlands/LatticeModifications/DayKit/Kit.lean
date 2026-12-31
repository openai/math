module
public import OAI.NumberTheory.Langlands.LocalGeneric
public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.Wires.MatMap
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections

/-- A few ambient foundations, to save repetition in the final assemblies of Era laws.
Like `Day`, suggested use only in closure files. -/
class DayKit extends GenericKit.{0}, VelocityKit.{0}, Wires.ExtensionKit.{0,0},
    Serre.Available.{0}, Arith.HaveSun, HaveLocale
