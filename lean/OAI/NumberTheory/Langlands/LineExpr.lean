module

public import OAI.NumberTheory.Langlands.ResolutionResolution
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.UnitForm

/-!
# Resolution adjoining a family of unit forms

In an arithmetic model M over a wire system, resolve while also
adjoining an arbitrary family of named line forms from M. This
is the algebraic version (no closure for the form metric).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac.{0}} {R : Arith} {ι : Type}

/-- Formal expressions for sums of twisted wires. -/
inductive ArithmeticIntersections.Arith.LineExpr (ι : Type) : C → Type where
  | wire (X : C) : LineExpr ι X
  | shift {X : C} (i : ι) (e : LineExpr ι X) : LineExpr ι X
  | bip {X Y : C} (e : LineExpr ι X) (e' : LineExpr ι Y) :
      LineExpr ι (Langlands.bip X Y)

namespace AF

variable (F : AF C R.B)

/-- Binary sum of forms on wires. -/
def bipForm {X Y : C} (L : Form (F.bundle X).gen) (M : Form (F.bundle Y).gen) :
    Form (F.bundle (Langlands.bip X Y)).gen :=
  (L.bip M).reframe ((F.seq R.gen).bipIso X Y).symm

end AF

/-- Interpretation as a form on the underlying wire. -/
def ArithmeticIntersections.Arith.LineExpr.eval (F : AF C R.B) (l : ι → R.UnitForm) :
    {X : C} → LineExpr ι X → Form (F.bundle X).gen
  | _, .wire X => (F.bundle X).form
  | _, .shift i e => l i +ᵥ e.eval F l
  | _, .bip e e' => F.bipForm (e.eval F l) (e'.eval F l)

structure AF.ExprGenerates (F : AF C R.B) (l : ι → R.UnitForm) : Prop where
  generic : (F.seq R.gen).SubquotDense
  forms {Y : R.G} (M : Form Y) :
    ∃ (X : C) (e : LineExpr ι X), (e.eval F l).Interval M

namespace WireSys.ArithModel

variable [Tensor C] {S : WireSys C}

/-- A resolution with named line forms indexed by `ι`. -/
structure LineResolution (M : S.ArithModel) (ι : Type) extends M.Resolution where
  line : ι → R.UnitForm

variable {M : S.ArithModel}

/-- The resolution realizes the line forms, and is generated with them. -/
structure LineResolution.LineValid (H : M.LineResolution ι) (l : ι → M.R.UnitForm) : Prop where
  full : H.Full
  generates : H.F.ExprGenerates H.line
  realize_cut {X : C} (p : S.pred X) : H.realize.cut (H.cut p) = M.cut p
  realize_line (i : ι) : H.realize.unitForm (H.line i) = l i
  cutExact : H.realize.CutExact

end WireSys.ArithModel

class ArithmeticIntersections.Arith.LineResolutionAPI : Prop where
  exists_valid {C : Ac.{0}} [Tensor C] {S : WireSys C}
      (M : S.ArithModel) {ι : Type} (l : ι → M.R.UnitForm) :
    ∃ H : M.LineResolution ι, H.LineValid l

end OAI.NumberTheory.Langlands
