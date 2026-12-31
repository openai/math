module

public import OAI.NumberTheory.Langlands.Repeat
public import OAI.NumberTheory.Langlands.MatIso.ArrayMat

/-! Gate action on repeated rows. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Tensor C] [Rows C] [QLinear C]
  {I J : Type*} [Finite I] [Nonempty I] [Finite J] [Nonempty J]

def Row.gate (A : Row C) (g : MatIso I J) : (A.reps I).Iso (A.reps J) where
  toIsoA := (A.repsIso I).trans ((g.iso A.obj).trans (A.repsIso J).symm)
  same := .rfl

namespace LMS

variable {tight : Bool} (S : LMS C tight) {A : Row C}

def gate (g : MatIso I J) : S (A.reps I) → S (A.reps J) :=
  S.act (A.gate g)

/-- Displacement by a switch after tiling. -/
def switchMove (x : S (A.reps I)) : ℝ :=
  dist (S.tile I x) (S.gate (.ofEquiv (Equiv.prodComm I I)) (S.tile I x))

end LMS

end OAI.NumberTheory.Langlands
