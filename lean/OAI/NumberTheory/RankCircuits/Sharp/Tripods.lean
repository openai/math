module

public import OAI.NumberTheory.RankCircuits.Spectrum.Action

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum

/-- Axes for the gates. -/
abbrev Axis := Fin 7

/-- Ray data: line apartments for each ray pair and compatibility
between any choices on *distinct* axes. -/
structure Tripods (S : Scene) where
  ray : Axis → Fin 3 → S.Y
  line : ∀ (i : Axis) (r s : Fin 3), r ≠ s →
    ∃ a : S.Apt ℝ, a.y 1 = ray i r ∧ a.y (-1) = ray i s
  pair : ∀ (i j : Axis), i ≠ j → ∀ (r s r' s' : Fin 3), r ≠ s → r' ≠ s' →
    ∃ (G : Frame S) (x y : G.E), x ≠ 0 ∧ y ≠ 0 ∧
      G.apt.y x = ray i r ∧ G.apt.y (-x) = ray i s ∧
      G.apt.y y = ray j r' ∧ G.apt.y (-y) = ray j s'

end OAI.NumberTheory.RankCircuits.Sharp
