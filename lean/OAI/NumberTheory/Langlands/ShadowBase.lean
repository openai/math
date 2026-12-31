module

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Padding
public import OAI.Topology.Langlands.SmallSpace

/-!
# Wire pool and cylinder ring at a base

This data is fixed through all levels of any associated tower.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Cardinal TopologicalSpace FundamentalCurve.Shadow

namespace ArithmeticIntersections.Arith

variable (R : Arith)

def rkNG {X Y : R.NG} (f : Mor X Y) : ℝ :=
  (len R.G).rk (R.ng.map f)

variable [R.NeutralTensor]

def scalarsN : R.k ≃+* Mor (tUnit R.N) (tUnit R.N) := by exact R.kEnd

def scalarsNG : R.k →+* Mor (tUnit R.NG) (tUnit R.NG) :=
  R.nWeakT.mapUnitHom.comp R.scalarsN.toRingHom

def scalarNG (a : R.k) (X : R.NG) : Mor X X :=
  tScalar (R.scalarsNG a) X

end ArithmeticIntersections.Arith

namespace Base

open Topology.Langlands

variable (B : Base)

/-- Ground field of integral scalars. -/
abbrev k := B.R.k

abbrev Live := {X : B.R.NG // 0 < B.R.rkNG (aid X)}

def capacity : Cardinal := Padding.cap B.Live B.R.NG #(B.R.C → ℝ)
def pool : Pool B.Live := Padding.pool B.Live B.R.NG #(B.R.C → ℝ)

theorem continuum_capacity : 2 ^ 𝔠 ≤ B.capacity := Padding.continuum_cap ..

theorem point_capacity : #(B.R.C → ℝ) ≤ B.capacity := Padding.extra_cap ..

theorem seq_capacity : B.capacity ^ ℵ₀ = B.capacity := Padding.seq_cap ..

def generalPalette {M} (m : M → Model B.k B.pool) (hm : #M ≤ B.capacity)
    (hw : ∀ i s, #((m i).onWord s) ≤ B.capacity) : Palette m :=
  Padding.palette m hm hw

variable [B.R.NeutralTensor]

def console : Console B.pool Subtype.val B.R.scalarNG :=
  Console.chosen ..

@[implicit_reducible] def model : Model B.k B.pool := B.console.model

theorem onWord_capacity (s) : #(B.model.onWord s) ≤ B.capacity :=
  Padding.onWord_cap B.console s

def smallPalette (M : Type) (hM : #M ≤ B.capacity) :
    Palette (fun _ : M => B.model) :=
  B.generalPalette _ hM (fun _ => B.onWord_capacity)

def palette (M : Type) [TopologicalSpace M] [T0Space M] [SecondCountableTopology M] :
    Palette (fun _ : M => B.model) :=
  B.smallPalette M ((small_space M).trans ((cantor _).le.trans B.continuum_capacity))

end Base

/-- Object of a word in the base pool. -/
abbrev FundamentalCurve.Shadow.Pool.Word.baseObj {B : Base} [B.R.NeutralTensor] (w : B.pool.Word) : B.R.NG :=
  w.ctx.eval Subtype.val

def Base.put (B : Base) [B.R.NeutralTensor] (w : B.pool.Word) :
    Mor w.baseObj w.baseObj → B.model.R :=
  B.console.put w

end OAI.NumberTheory.Langlands

