module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs

/-!
# Observation lamps

A lamp is a bench eye into a heart, equipped with a scalar (intended:
depth) and a factor to rescale length. The cost ν of an object is
length modulo the scalar, times this factor. So the eye itself may
have a very large window, with length of the unit tending to infinity
compared to ν(unit). Costs are generally only subadditive on short
exact sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

structure Lamp (B : Bench) where
  H : Heart
  eye : B.Eye H
  τ : AT (AF.id H.C) (AF.id H.C)
  factor : ℝ
  pos : 0 < factor

namespace Lamp

variable {B : Bench} (p : Lamp B)

abbrev C := p.H.C

abbrev eval := p.eye.eval

abbrev Cut (X : B.N) := Sb (p.eval X)

/-- Depth image. -/
def deep (X : p.C) : Sb X := (p.τ.app X).range

/-- Cost. -/
def ν (X : p.C) : ℝ := p.factor * len p.C (p.deep X).quot

/-- Short cost of a bench arrow: cost of its image on the quotients,
not generally the same as cost of image in the lamp. -/
def short {X Y : B.N} (f : B.Arr X Y) : ℝ :=
  p.factor * (len p.C).rk (p.eye.map f ≫ₐ (p.deep _).proj)

/-- Cost of the unit wire. -/
def unit : ℝ := p.ν (p.eval (tUnit B.N))

/-- Whisker a cut. Used with rich lamps on which the exact action is available.
Then computes that action. -/
def wr {X} (U : p.Cut X) (E : B.N) : p.Cut (X ⊗ₒ E) := by
  classical
  exact if h : ∃ f : B.Arr X X, (p.eye.map f).range = U then
    (p.eye.map (B.A.wr h.choose E)).range else ⊥

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
