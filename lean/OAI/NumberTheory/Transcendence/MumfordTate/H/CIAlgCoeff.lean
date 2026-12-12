module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgEqns
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic

/-!
# Topology on the equation space
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

variable (P : Format)

@[expose] def linearEquivPi (R : Type) [CommRing R] :
    Eqns P R ≃ₗ[R] (∀ i, MvPolynomial.homogeneousSubmodule P.J R (P.d i)) where
  toEquiv := equivPi P R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (R : Type) [CommRing R] : Module.Finite R (Eqns P R) := by
  have (i : P.I) := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg P.J R (P.d i))
  exact Module.Finite.equiv (linearEquivPi P R).symm

instance : NormedAddCommGroup (Eqns P ℂ) :=
  let b := (Module.finBasis ℂ (Eqns P ℂ)).equivFun
  .induced _ _ b b.injective

instance : NormedSpace ℂ (Eqns P ℂ) :=
  .induced _ _ _ (Module.finBasis ℂ (Eqns P ℂ)).equivFun

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns
