module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Targeted forms of étale homotopy invariance and smooth base change

P1 foundations. `SmoothGeneric` expresses acyclicity of geometric nearby
cycles for smooth schemes over a valuation ring with algebraically closed
fraction field and constant finite cyclic coefficients of invertible order,
at the level of comparing cohomology of the scheme to that of its generic
fibre. It applies also to étale opens by smoothness of the composite.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

class EtHomotopy : Prop where
  qiso {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    (f : X ⟶ Sp K) {n : ℕ} (hn : (n : K) ≠ 0) :
    (Et.pull (ZMod n) (𝔸(Unit; X) ↘ X)).Qiso

class SmoothGeneric : Prop where
  qiso {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    {X Y : Scheme.{0}} {f : X ⟶ Sp R} [Smooth f] {g : Y ⟶ Sp K} {i : Y ⟶ X}
    (sq : IsPullback i g f (Sp.map (algebraMap R K)))
    {n : ℕ} (hn : IsUnit (n : R)) :
    (Et.pull (ZMod n) i).Qiso

end OAI.NumberTheory.Transcendence
