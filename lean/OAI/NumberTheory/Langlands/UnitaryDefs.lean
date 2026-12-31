module

public import OAI.NumberTheory.Langlands.ParamBasic
public import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Unitary parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Unitarizability. -/
def Param.Unitary (P : Param G) : Prop := P.rep.UNITARY

namespace URep

variable (X : URep G)

/-- The parameter of a unitary representation. -/
def toParam : Param G := X.rep.toParam X.isContinuous_rep

@[simp] theorem char_toParam : X.toParam.char = X.char := X.char_rep

@[simp] theorem dim_toParam : X.toParam.dim = X.dim :=
  (FRep.dim_toParam _).trans X.dim_rep

namespace Class

variable (x : Class G)

/-- The parameter of a unitary representation class. -/
def toParam : Param G := x.urep.toParam

@[simp] theorem char_toParam : x.toParam.char = x.char := x.urep.char_toParam

@[simp] theorem dim_toParam : x.toParam.dim = x.dim := x.urep.dim_toParam

end Class

@[simp] theorem toParam_cl : X.cl.toParam = X.toParam :=
  Param.ext X.cl_iso.char

end URep

namespace UDual

variable (x : UDual G)

/-- The parameter of an irreducible unitary representation. -/
def toParam : Param G := x.val.toParam

@[simp] theorem char_toParam : x.toParam.char = x.char := x.val.char_toParam

@[simp] theorem dim_toParam : x.toParam.dim = x.dim := x.val.dim_toParam

end UDual
end OAI.NumberTheory.Langlands
