module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Bases
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Products of SampleSpaces

Finite products as affine models. Described directly by the
universal property: for any test algebra (a small commutative ring
with indicated scalars), projections identify points with the product.
So in particular this holds upon fixing an overfield of scalars,
e.g. the algebraic numbers (still just the points functor,
restricted to test algebras over that field).
We accompany the product by the product rules for complex points
and markings.

Reuses and adapts prior work as elsewhere. Cf. PeriodSystems.ProductBaseMaps,
IteratedPeriods and Iteration/Affine.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems

open PeriodBounds.MarkedSystems

def project {H J : Hall} (p : Hom H J) {T : Type} [CommRing T]
    (σ : H.E →+* T) (x : Sol σ H.A) :
    Sol (σ.comp (IntermediateField.inclusion p.le).toRingHom) J.A :=
  ⟨x.toRingHom.comp p.ψ, fun r => by
    rw [RingHom.comp_apply, p.comm, Sol.coe_toRingHom, x.commutes]
    rfl⟩

structure IsCamp {ι : Type} {J : ι → Hall} {H : Hall} (p : ∀ i, Course H (J i)) : Prop where
  field : H.E = ⨆ i, (J i).E
  universal {T : Type} [CommRing T] (σ : H.E →+* T) :
    Function.Bijective (fun x i => project (p i).toHom σ x)
  points : IsHomeomorph (fun x i => (p i).pt x)
  marks : IsHomeomorph (fun x i => (p i).here.lift x)

class Camps : Prop where
  product {ι : Type} [Finite ι] (J : ι → Hall) :
    ∃ H p, @IsCamp ι J H p

end OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems
