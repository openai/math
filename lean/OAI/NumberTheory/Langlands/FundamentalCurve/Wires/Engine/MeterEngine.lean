module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scalar

/-!
# Meter engine

The basic compatibility needed to interpret wire scores in arithmetic.
No fullness, tensor coherence or control of more refined scores is required
for this interface.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open ArithmeticIntersections
open scoped Ac

variable {k : Type} [Field k] {G : Ground} {A : Arena G}

/-- Interpretation of wires in generic category of an arithmetic.
A form gives each wire a lattice. -/
structure Engine (W : Wires A k) (R : Arith) where
  gen : AF W.C R.G
  scalar : k →+* R.k
  form (X : W.C) : Arith.Form (gen X)

variable {W : Wires A k} {R : Arith}

/-- Basic compatibility: preserving rank and scalar action, reading height
of rational arrows as pole, lattices of degree zero. -/
structure Engine.Valid (e : W.Engine R) : Prop where
  rank {X Y : W.C} (f : Mor X Y) :
    R.rank (e.gen.map f).range.obj = W.score.rank f
  scalar (a X) :
    e.gen.map (W.scalar a X) =
      tScalar (R.ηT.mapUnit (R.kEnd (e.scalar a))) (e.gen X)
  pole {X Y : W.C} {f : Mor X Y} (h : W.score.rat f) :
    (e.form X).pole (e.form Y) (e.gen.map f) = ENNReal.ofReal (W.score.height f)
  deg (X) : (e.form X).deg = 0
