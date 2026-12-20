module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cup
public import OAI.NumberTheory.Transcendence.Geo.Cx.Kunneth
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Mod-ℓ étale Künneth for smooth schemes, ABI

As for the proper-factor version: constant mod-ℓ coefficients with
ℓ invertible, algebraically closed ground field. Ordinary cohomology.
Here both factors are smooth SFT; neither need be proper.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IntegralCohomology

open AlgebraicGeometry CategoryTheory
open Function (Injective Surjective Bijective)

/-- Mod-ℓ étale Künneth for smooth SFT schemes. -/
class SchemeKU : Prop where
  kunneth {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Scheme.{0}} {p : Z ⟶ X} {q : Z ⟶ Y}
    {f : X ⟶ Sp k} {g : Y ⟶ Sp k}
    [IsSFT f] [IsSFT g] [Smooth f] [Smooth g]
    (sq : IsPullback p q f g)
    {ℓ : ℕ} [Fact ℓ.Prime] (good : (ℓ : k) ≠ 0) :
    ((Et.cupMul Z (ZMod ℓ)).pre (Et.pull (ZMod ℓ) p) (Et.pull (ZMod ℓ) q)).Kunneth
      (ZMod ℓ)

end OAI.NumberTheory.Transcendence.PeriodRelations.IntegralCohomology
