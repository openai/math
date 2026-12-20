module

public import OAI.NumberTheory.ShaAV.Statement.H1
public import OAI.NumberTheory.ShaAV.Statement.Place


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SAV

/-- Choose an embedding of the algebraic closure of `K` into that of its completion. -/
def Place.lift {K : Type} [Field K] [NumberField K] (v : Place K)
    (k : Type) [Field k] [Algebra k K] : Lift k K v.Completion :=
  Lift.of (IsScalarTower.toAlgHom k K v.Completion)

namespace AbVar

variable {k : Type} [Field k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]

/-- Localization at all places of `K`. -/
def localization : A.H1 K →+ (∀ v : Place K, A.H1 v.Completion) :=
  AddMonoidHom.pi fun v => A.res (v.lift k)

def Sha : AddSubgroup (A.H1 K) :=
  (A.localization K).ker

end AbVar

def Theorem1_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (A : AbVar k), Finite (A.Sha k)

end SAV
