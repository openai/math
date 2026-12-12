module

public import OAI.NumberTheory.Transcendence.Deep.Weil.Base
public import OAI.NumberTheory.Transcendence.Shared.SchemeFrobenius

/-!
# Special-fiber Frobenius via a form

Predicate used at the external boundary of the Weil argument.
It says a special endomorphism is Frobenius with respect to some
smooth projective model of the special fiber (typically over a finite
field). The model need not have good reduction itself as a scheme
over the field of definition (i.e. no descent of the lift is needed).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil

variable {S : Setting} {X : SchFT S.O}

/-- `f` lies over Frobenius (n-th iterate) of some smooth projective
model of the special fiber. -/
def FrobForm (f : special X ⟶ special X) (n : ℕ) : Prop :=
  ∃ (B : Scheme.{0}) (u : Sp S.k ⟶ B) (Y : SFT B)
    (_ : Smooth Y.π) (_ : IsProjective Y.π) (c : SFT.Cart u (special X) Y)
    (h : (S.p : Γ(Y.X, ⊤)) = 0),
    f.hom ≫ c.hom = c.hom ≫ Y.X.iterateFrobenius S.p h n

lemma FrobForm.of_primeField {f : special X ⟶ special X}
    {Y : SchFT (ZMod S.p)} [Smooth Y.π] [IsProjective Y.π]
    {u : Sp S.k ⟶ Sp (ZMod S.p)} {c : SFT.Cart u (special X) Y}
    (h : c.Comm c f Y.frob) :
    FrobForm f 1 :=
  ⟨_, u, Y, inferInstance, inferInstance, c,
   Y.natCast_zero S.p (CharP.cast_eq_zero _ _), h.eq⟩

end OAI.NumberTheory.Transcendence.Deep.Weil
