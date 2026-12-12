module

public import OAI.NumberTheory.Vojta.Geometry.Counting.Discriminant
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Counting conventions: supplementary certificate

`CountSpec` provides model existence, finite support and
the bounded comparison when changing choices. In the definition of
contact at places not above S, the valuative extension exists
uniquely and one tests if its closed point maps into the boundary
(`ReductionModel.extension`, `contact_iff` in `Counting.ContactIndicator`).

Here we include supplemental checks:

* the valuation ring used for this test is indeed the localization
  at w;
* the absolute norm equals the cardinality of its residue field;
* proper models exist even with the narrower convention of
  demanding flatness and integrality.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

structure CountCertificate : Prop where
  localization {F : Type} [Field F] [NumberField F] (w : FinPlace F) :
    ∃ _ : Algebra (𝓞 F) (w.valuation F).valuationSubring,
      IsScalarTower (𝓞 F) (w.valuation F).valuationSubring F ∧
      IsLocalization.AtPrime (w.valuation F).valuationSubring w.asIdeal
  residue {F : Type} [Field F] [NumberField F] (w : FinPlace F) :
    Finite (IsLocalRing.ResidueField (w.valuation F).valuationSubring) ∧
    w.asIdeal.absNorm = Nat.card (IsLocalRing.ResidueField (w.valuation F).valuationSubring)
  strict_model {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] (S : Finset (FinPlace K)) :
    ∃ M : ReductionModel π, M.S = S ∧ Flat M.model ∧ IsIntegral M.Y
  flat {K : Type} [Field K] [NumberField K] {X Y : Scheme.{0}}
      [Nonempty X] [IsIntegral Y] (π : X ⟶ Sp K) (p : Y ⟶ Sp (𝓞 K)) (j : X ⟶ Y)
      (pb : IsPullback j π p (Sp.map (algebraMap (𝓞 K) K))) :
    Flat p

end OAI.NumberTheory.Vojta.Geometry
