module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCohomSpec

/-!
# Jacobian on a complete intersection
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

def Eqns.jac {P : Format} {R : Type} [CommRing R] (f : Eqns P R)
    (x : f.scheme.X) : Matrix P.I P.J (f.scheme.X.Os x) :=
  .of fun i j => f.pol (pderiv j (f i)) x

class JacSpec : Prop where
  right_inv {P : Format} {R : Type} [CommRing R] {f : Eqns P R}
    (hf : f.Good) (x : f.scheme.X) :
    ∃ B : Matrix P.J P.I (f.scheme.X.Os x), f.jac x * B = 1

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
