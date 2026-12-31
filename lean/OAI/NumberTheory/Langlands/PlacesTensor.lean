module

public import OAI.NumberTheory.Langlands.PlaceFamily
public import OAI.NumberTheory.Langlands.PlacesFiber
public import OAI.NumberTheory.Langlands.Place.Map

/-!
# Tensor decomposition (relative)

Use `open scoped OAI.NumberTheory.Langlands.Place.CompAlgebra`. More formulas by e.g.
`(v.placeFamily L).sum_finrank`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace OAI.NumberTheory.Langlands

open scoped Place.CompAlgebra

namespace Place.CompAlgebra

scoped instance {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : Place K) (w : Place L) [Fact (w.restrict (algebraMap K L) = v)] :
    FiniteDimensional v.Comp w.Comp :=
  LocalFld.finiteDimensional _ _

end Place.CompAlgebra

variable {K : Type} [Field K] [NumberField K]

private lemma aux (v : Place K) {L : Type} [Field L] [NumberField L] [Algebra K L]
    (u : Place L) (hu : ∀ x, u.abv (algebraMap K L x) = ‖algebraMap K v.Comp x‖) :
    u.restrict (algebraMap K L) = v :=
  Place.ext fun x => by rw [Place.abv_restrict, hu, v.norm_algebraMap]

namespace Place

variable (v : Place K) (L : Type) [Field L] [NumberField L] [Algebra K L]

lemma placeFamily : PlaceFamily K v.Comp (fun w : v.Above L => w.1) where
  inj := Subtype.val_injective
  mem_range {u} hu := ⟨⟨u, aux v u hu⟩, rfl⟩
  dense := v.denseRange

/-- Tensor decomposition. -/
abbrev tensorEquiv : v.Comp ⊗[K] L ≃ₐ[v.Comp] (Π w : v.Above L, w.1.Comp) :=
  (v.placeFamily L).tensorEquiv

lemma tensorEquiv_tmul (x : v.Comp) (y : L) :
    v.tensorEquiv L (x ⊗ₜ[K] y) = algebraMap v.Comp _ x * algebraMap L _ y :=
  (v.placeFamily L).tensorEquiv_tmul x y

end Place

namespace FinPlace

variable (v : FinPlace K) (L : Type) [Field L] [NumberField L] [Algebra K L]

lemma placeFamily : PlaceFamily K v.Comp (fun w : v.Above L => w.1.toPlace) where
  inj := fun _ _ h => Subtype.ext (Place.finite.inj h)
  mem_range {u} hu := by
    have h := aux v.toPlace u hu
    cases u with
    | finite u => exact ⟨⟨u, Place.finite.inj h⟩, rfl⟩
    | infinite _ => cases h
  dense := v.toPlace.denseRange

/-- Tensor decomposition. -/
abbrev tensorEquiv : v.Comp ⊗[K] L ≃ₐ[v.Comp] (Π w : v.Above L, w.1.Comp) :=
  (v.placeFamily L).tensorEquiv

lemma tensorEquiv_tmul (x : v.Comp) (y : L) :
    v.tensorEquiv L (x ⊗ₜ[K] y) = algebraMap v.Comp _ x * algebraMap L _ y :=
  (v.placeFamily L).tensorEquiv_tmul x y

end FinPlace

end OAI.NumberTheory.Langlands
