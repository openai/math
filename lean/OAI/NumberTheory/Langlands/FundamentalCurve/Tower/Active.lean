module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.ResolutionResolution
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

/-!
# Single-axis realization data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]

/-- A product realized in another arithmetic (raw data). -/
structure Realization (T : Tower B) (J : Type) [Finite J] where
  base : Base
  [nt : base.R.NeutralTensor]
  m : Map B.R base.R
  emb : (T.prod J).Emb (base.R.wireOver (B.R.nInclT.seq m.bundleT))

attribute [instance] Realization.nt

namespace Realization

variable (e : T.Realization J)

abbrev R := e.base.R

/-- Functor on wires. -/
abbrev F := B.R.nInclT.seq e.m.bundleT

/-- Arithmetic model associated to a realization. -/
@[instance_reducible] def model : (T.prod J).ArithModel where
  R := e.R
  F := e.F
  emb := e.emb

/-- From product predicates to generic cuts in the extension. -/
abbrev cut {X} (p : (T.prod J).pred X) : (e.F.bundle X).Cut :=
  e.model.cut p

/-- Vertical arithmetic, in case the realization has an active axis. -/
abbrev res (close : Bool) := e.model.res close

/-- Restrict to a collection of axes. -/
@[instance_reducible] def restrict {I : Type} [Finite I] (f : I ↪ J) :
    T.Realization I where
  base := e.base
  m := e.m
  emb := e.emb.comp (T.reindex f)

end Realization

/-- Data to realize a product with one prescribed axis active.
For the conditions see `Active.Valid`. -/
structure Active (T : Tower B) (y : J) extends T.Realization J

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
