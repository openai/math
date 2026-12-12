module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Deep.Et.Along
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.LinearAlgebra.Trace

/-!
# Finite traces in families (spec)

Proposed input towards cor:H-CI, in terms of étale cohomology on cells.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.H
open Arith.Local

variable {K : IntermediateField ℚ ℂ} [NumberField K]

namespace CellGal

variable (C : Cell (SchFT K))

abbrev bar := C.bch (Sp.map (inclQbar K).toRingHom)

/-- Specialize `IsCart.act` to geometric fiber. -/
abbrev act (σ : GK K) : Cell.Along (bar C) (bar C) (Sp.map σ.val.toRingHom) :=
  (C.isCart_bc _).act _ (by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (apply_inclQbar K σ)))

/-- Pullback for Galois action. -/
def rho (ℓ : Nat.Primes) (m : ℤ) (σ : GK K) :
    Module.End ℚ_[ℓ] ((bar C).ET ℓ m) :=
  (act C σ).pullET ℓ m

end CellGal

/-- Given a smooth proper family over a smooth separated finite type base,
for almost all primes, for any embedding and fixed lift of geometric Frobenius,
the traces of that lift on the fibers at rational points take only finitely
many values.

We only plan to use this for rational points satisfying an unramifiedness
hypothesis; in particular one can ignore traces at primes of ramification
in the application to CI. -/
class FamilyTraces : Prop where
  finite {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : SchFT K) [Smooth S.π] (X : SFT S.X) [Smooth X.π] [IsProper X.π]
    (ℓ : Nat.Primes) (m : ℤ) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ (ι : qbar →+* Qpbar p) (σ : GK K),
      IsGeoFrobK K ι σ →
        ∃ T : Finset ℚ_[ℓ], ∀ s : Sp K ⟶ S.X, s ≫ S.π = 𝟙 _ →
          ∀ (Y : SchFT K) (_ : SFT.Cart s Y X),
            LinearMap.trace _ _ (CellGal.rho (Cell.single Y) ℓ m σ) ∈ T

end OAI.NumberTheory.Transcendence.MumfordTate.H
