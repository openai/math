module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Scalar restriction

We use a type alias (`ResScalar`, variant of Mathlib's `RestrictScalars`
with simpler instances for `AddCommGroup`). This prevents diamonds in the
presence of a different action already defined on the underlying space.
When working with spaces having an existing compatible action, one may
instead transport back with the tautological equivalence.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Type alias for the `l`-module `V` equipped with scalar multiplication
by `k` via the algebra map. -/
def ResScalar (_k _l V : Type*) := V

namespace ResScalar

variable (k l V : Type*) [Field k] [Field l] [Algebra k l]
  [AddCommGroup V] [Module l V]

instance : AddCommGroup (ResScalar k l V) := inferInstanceAs (AddCommGroup V)
instance : Module k (ResScalar k l V) := Module.compHom V (algebraMap k l)

/-- Restore the action of `l` (not installed by default). -/
@[instance_reducible]
def moduleOrig : Module l (ResScalar k l V) := inferInstanceAs (Module l V)

attribute [local instance] moduleOrig in
instance : IsScalarTower k l (ResScalar k l V) where
  smul_assoc a b x := by
    change (a • b) • (x : V) = algebraMap k l a • b • (x : V)
    rw [Algebra.smul_def a, mul_smul]

instance [FiniteDimensional k l] [h : FiniteDimensional l V] :
    FiniteDimensional k (ResScalar k l V) := by
  let := moduleOrig k l V
  have : FiniteDimensional l (ResScalar k l V) := h
  exact Module.Finite.trans l _

/-- Tautological additive equivalence. -/
def addEquiv : ResScalar k l V ≃+ V := AddEquiv.refl V

theorem addEquiv_smul (a : k) (x : ResScalar k l V) :
    addEquiv k l V (a • x) = algebraMap k l a • addEquiv k l V x := rfl

/-- If `V` already has a compatible action, we may identify it
tautologically with the restricted module. -/
def equiv [Module k V] [IsScalarTower k l V] : ResScalar k l V ≃ₗ[k] V where
  __ := addEquiv k l V
  map_smul' a x := algebraMap_smul l a (addEquiv k l V x)

end ResScalar

namespace FRep

variable (k : Type) {l : Type} {G : Type*} [Field k] [Field l] [Algebra k l]
  [FiniteDimensional k l] [Group G] (X : FRep l G)

/-- Restriction along a finite scalar extension. -/
@[instance_reducible]
def restrictScalars : FRep k G where
  V := ResScalar k l X
  ρ := {
    toFun g := {
      toFun := X.ρ g
      map_add' := map_add (X.ρ g)
      map_smul' c := map_smul (X.ρ g) (algebraMap k l c)
    }
    map_one' := by
      ext x
      exact DFunLike.congr_fun (map_one X.ρ) x
    map_mul' g h := by
      ext x
      exact DFunLike.congr_fun (map_mul X.ρ g h) x
  }

end FRep
end OAI.NumberTheory.Langlands
