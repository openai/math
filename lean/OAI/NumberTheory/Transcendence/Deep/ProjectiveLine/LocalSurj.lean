module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Generator
public import OAI.NumberTheory.Transcendence.Deep.Et.Loc

/-!
# Local surjectivity for the line

The key lemma for smooth base change. Given a strict local scheme S,
and another, V, mapping to the projective line over S by a morphism x
like a strict localization, compatibly on strict centers; and a base
change by T over S:

then cohomology of T maps onto cohomology of the base change of V.

This is for constant mod-ℓ coefficients with primitive root.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveLine

namespace OAI.NumberTheory.Transcendence

class EtLineLocalSurj : Prop where
  surj {ℓ : ℕ} [Fact ℓ.Prime] {S V T W : Scheme.{0}} (z : KummerRoot.On ℓ S)
    {x : V ⟶ ProjectiveLine S} [StrictUniqueLift x]
    {i : Fin 2} (hx : Lands x i)
    {v : V} (hv : IsStrictCenter v) (hs : IsStrictCenter (π S (x v)))
    {g : T ⟶ S} [QuasiCompact g] [QuasiSeparated g]
    {y : W ⟶ ProjectiveLine T} {h : W ⟶ V}
    (sq : IsPullback y h (map g) x) (n : ℤ) :
    Function.Surjective ((Et.pull (ZMod ℓ) (y ≫ π T)).H n)

end OAI.NumberTheory.Transcendence
