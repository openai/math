module

public import Mathlib.RingTheory.RingHom.Etale

/-!
# Étale chart with one parameter

*Arithmetic estimates* §10 (arithmetic specialization).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

/-- `Spec A` étale over an affine line. -/
structure Sheet (A : Type) [CommRing A] where
  R : Type
  [ring : CommRing R]
  ψ : Polynomial R →+* A
  et : ψ.Etale

attribute [instance] Sheet.ring

namespace Sheet

variable {A : Type} [CommRing A]

noncomputable def s (S : Sheet A) : A := S.ψ Polynomial.X

/-- Move by `z` in the affine coordinate on the base.
Allow the option `none`: coordinate turned off; stay still. -/
def Moves (S : Option (Sheet A)) {B : Type} [CommRing B] (x y : A →+* B) (z : B) : Prop :=
  match S with
  | none => y = x
  | some T =>
    (∀ c, y (T.ψ (Polynomial.C c)) = x (T.ψ (Polynomial.C c))) ∧ y T.s = x T.s + z

end Sheet

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
