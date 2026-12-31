module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Space
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Tree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col
public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.AbelLength

/-! A grading seam. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED
open scoped Ac Space


set_option autoImplicit false
open Spindle

abbrev Lane (w : Tree) := w.pos × Fin 2

variable {I : Type} {C D : Ac.{0}} [Tensor C] [Abel C] [Tensor D] [Abel D]

/-- A pre/post grading instance. Pre letter objects `X i`.
Post letter object `z`. Label set `Λ`. Supplies links of pre→post
cuts, post cell projectors (images) and price predicates for leasing.
Repetition with arbitrary word and column shapes. -/
structure Exhibition (Λ : Type) (X : I → C) (z : D) where
  /-- Integral width matrix on each slot-word label. -/
  toll (w : Tree) (l : w.pos → Λ) : Matrix (Lane w) (Lane w) ℤ
  /-- Label piece in post word. -/
  cell (w : Tree) (l : w.pos → Λ) : Sb (w.eval z)
  /-- Passage from cuts pre to post. -/
  land (w : Tree) (c : Col) :
    ((i : I) → Sb (c.eval (w.eval (X i)))) → Sb (c.eval (w.eval z))
  /-- Pre price predicate (centered zero). -/
  free (w : Tree) (i : I) (c : Col) : Sb (c.eval (w.eval (X i))) → Prop
  /-- Post price predicate, parameterized by probe vector. -/
  bid (w : Tree) (c : Col) (p : Lane w → ℤ) : Sb (c.eval (w.eval z)) → Prop

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
