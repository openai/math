module

public import OAI.NumberTheory.Vojta.Geometry.Exceptional.LogGeneralType

/-!
# Properties of the geometric exceptional locus

`ExceptionalLocusTheorem` records the geometric results used in Theorems B and C.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

/-- Properties needed only for (X,D) of log general type. -/
structure ExceptionalProperties {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) (D : Set X) : Prop where
  closed : IsClosed (exceptional π D)
  ne_univ : exceptional π D ≠ Set.univ
  subset : D ⊆ exceptional π D
  /-- Compatibility with every field extension. -/
  baseChange {K : Type} [Field K] {Y : Scheme.{0}} {p : Y ⟶ Sp K} {q : Y ⟶ X}
      {i : Sp K ⟶ Sp k} (h : IsPullback q p π i) :
      q ⁻¹' exceptional π D = exceptional p (q ⁻¹' D)
  /-- In particular, over the algebraic closure the exceptional set is exactly
      the union defining the geometric exceptional locus in the paper. -/
  baseChange_algClosed {K : Type} [Field K] [IsAlgClosed K]
      {Y : Scheme.{0}} {p : Y ⟶ Sp K} {q : Y ⟶ X}
      {i : Sp K ⟶ Sp k} (h : IsPullback q p π i) :
      q ⁻¹' exceptional π D = badUnion p (q ⁻¹' D)
  eq_badUnion [IsAlgClosed k] : exceptional π D = badUnion π D
  /-- Version of the divisor bound of [L] for morphisms with SNC reduced inverse
      boundary and big pullback of an ample H, here expressed via sections
      instead of pseudoeffectivity. Applying over the algebraic closure
      gives a uniform positive lower bound for the thresholds in Theorem B. -/
  slope {H : X.Line} (h : H.IsAmple) :
    ∃ n : ℕ, 0 < n ∧
      ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [IsProjective (f ≫ π)]
        [GeometricallyIntegral (f ≫ π)] [Nontrivial Y],
        SNC (f ≫ π) (f ⁻¹' D) → Big (f.lineMap H) →
        f ⁻¹' exceptional π D ≠ Set.univ →
        QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / f.lineMap H)

/-- Properties for arbitrary pairs. -/
structure ExceptionalFacts {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) (D : Set X) : Prop where
  geom_iff : GeomLogGeneral π D ↔ LogGeneral π D
  /-- In particular log general type is independent of resolution. -/
  big_iff {V : Scheme.{0}} {f : V ⟶ X} (h : Resolves π D f) :
      Big (logCanonical (f ≫ π) (f ⁻¹' D)) ↔ GeomLogGeneral π D
  baseChange {K : Type} [Field K] {Y : Scheme.{0}} {p : Y ⟶ Sp K} {q : Y ⟶ X}
      {i : Sp K ⟶ Sp k} (h : IsPullback q p π i) :
      GeomLogGeneral p (q ⁻¹' D) ↔ GeomLogGeneral π D
  props : GeomLogGeneral π D → ExceptionalProperties π D

/-- Geometric theorem on log general type and the exceptional locus. -/
def ExceptionalLocusTheorem : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProjective π] [GeometricallyIntegral π]
    {D : Set X}, IsClosed D → D ≠ Set.univ → ExceptionalFacts π D

end OAI.NumberTheory.Vojta.Geometry
