module
public import OAI.NumberTheory.RankCircuits.Grid.Index
public import OAI.NumberTheory.RankCircuits.HPerm
public import OAI.NumberTheory.RankCircuits.ScaleSeq
public import OAI.NumberTheory.ShaFiniteness.Flags.Gate

/-!
# Meter lane

Interface to jointly realize a meter and operator action.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init
open OAI.NumberTheory.RankCircuits NSA ScaleSeq

/-- Index type to multiplex the meter. -/
structure Hall where
  I : Obj.{0}
  [idx : HIdx I]
  [ne : Nonempty I]
  bound : (hcard I : ℝˢ) ≤ Q 100000000
  move : fixed Gate ⟶ᵢ HPerm I
  move_one : move ★((1 : Gate)) = 1
  move_mul (g h : Gate) : move ★(g*h) = move ★(g) * move ★(h)

attribute [instance] Hall.idx Hall.ne

end OAI.NumberTheory.ShaFiniteness.Init
