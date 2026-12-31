module

public import Mathlib.Data.Fintype.Prod

/-!
# Abstract label sets for Jordan two-scale incidence

P7 Jordan, FS:sec:entropy. This file contains label/bookkeeping types only.
The `Board` spells out requests for one scale: permitted high-low edges and
required orbit matches. The relation `Link` gives additional requests across
scales.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

/-- One scale at one stage. Every high side is critical unless `Late`. -/
structure Board where
  Low : Type
  High : Type
  Late : High → Prop
  /-- Vertex sets. -/
  L : Low → Type
  H : High → Type
  /-- Orbit sets (for each high side). -/
  O : High → Type
  [finiteL (l) : Finite (L l)]
  [finiteH (h) : Finite (H h)]
  [finiteO (h) : Finite (O h)]
  orb (h) : H h → O h
  /-- Required matches (critical↔critical and later↔later only). -/
  Match (h h') : (O h → O h') → Prop
  /-- Permitted edges between vertices. -/
  Edge (l h) : L l → H h → Prop

attribute [instance] Board.finiteL Board.finiteH Board.finiteO

abbrev Board.Edges (b : Board) (l : b.Low) (h : b.High) : Type :=
  {p : b.L l × b.H h // b.Edge l h p.1 p.2}

/-- Required matches across scales (labels map from large to small). -/
structure Link (s b : Board) where
  MatchLow (l l') : (b.L l → s.L l') → Prop
  MatchLate (h h') : (b.O h → s.O h') → Prop

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
