module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Shift.ShiftMore
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Beam
public import OAI.NumberTheory.Langlands.AF.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.MeterEngine
public import OAI.NumberTheory.Langlands.ScalarRing

/-!
# Reading a scope in an arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open ArithmeticIntersections Arith
open scoped Ac ENNReal

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {R : Arith}

structure Paint (S : Scope C) (R : Arith) where
  F : TFun C R.B
  emb : S.sys.Emb (R.wireOver F)

namespace Paint
variable (P : S.Paint R) {X X' Y Y' : C}

abbrev bundle := P.F.bundle

abbrev chip (p : S.Cut X) : (P.bundle X).Cut := P.emb p

abbrev scope : Scope C where
  D := R.G
  F := P.F.seq R.genT

abbrev shift : S.Shift P.scope := ⟨P.emb⟩

abbrev eval : TFun S.cat R.G := P.shift.eval

abbrev arr (f : S.A X Y) : Mor (P.bundle X).gen (P.bundle Y).gen :=
  P.eval.map f

theorem map (f : Mor X Y) :
    P.arr (S.i.map f) = (P.bundle X).map (P.bundle Y) (R.obj.map (P.F.map f)) :=
  P.shift.arr_map f

abbrev hue (p : S.Cut X) : EReal := (P.bundle X).d (P.chip p)

def cost (f : S.A X Y) : ℝ≥0∞ := (-P.hue (S.graph f)).toENNReal

abbrev Gray : Prop := ∀ X, (P.bundle X).deg = 0

abbrev Match (b : S.Beam) : Prop :=
  ∀ {X Y} (f : S.A X Y), b.cost f = P.cost f

abbrev form (X) : Form (P.eval (S.i X)) := (P.bundle X).form

theorem rank (f : S.A X Y) : R.rank (P.arr f).range.obj = S.rank f :=
  P.shift.rank f

variable {k : Type} [Field k] (k₀ : Scalars C k)

def field : k →+* R.k :=
  R.kEnd.symm.toRingHom.comp ((P.F.seq R.objT).mapUnitHom.comp k₀)

abbrev engine (b : S.Beam) : (b.W k₀).Engine R where
  gen := P.eval.toAF
  scalar := P.field k₀
  form := P.form

theorem scalar (a : k) (X : C) :
    P.arr (S.i.map (tScalar (k₀ a) X)) =
      tScalar (R.ηT.mapUnit (R.kEnd (P.field k₀ a))) (P.bundle X).gen := by
  have h : R.obj.map (P.F.map (tScalar (k₀ a) X)) =
      tScalar (R.kEnd (P.field k₀ a)) (P.bundle X).obj :=
    (P.F.seq R.objT).map_tScalar ..
  rw [P.map, h]
  unfold Bundle.map
  erw [R.ηT.map_tScalar]
  rw [tScalar_nat, IsoA.inv_hom_seq]

end Paint

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
