module

public import OAI.NumberTheory.Vojta.Geometry.Height.ModelHeight
public import OAI.NumberTheory.Vojta.Geometry.Height.WeilHeight

/-! Spec for the model height formula. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

/-- Height specification: existence of the data and a Weil height
given by the exact formula for any such data, well-defined; equivalence
of the Weil predicate with differing from this by a bounded error. -/
structure CVSpec (π : X ⟶ Sp K) : Prop where
  model (L : X.Line) : Nonempty (LineModel π L)
  metric (L : X.Line) : Nonempty (HermitianMetric L)
  hasOrder_iff {L : X.Line} (m : LineModel π L) {F : Type} [Field F] [NumberField F]
    (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    m.HasOrder x w a n ↔ m.ord x w a = n
  finite {L : X.Line} (m : LineModel π L) {F : Type} [Field F] [NumberField F]
    (x : X.pt F) {a : F} (ha : a ≠ 0) : Function.HasFiniteSupport fun w => m.ord x w a
  exactHeight {L : X.Line} (m : LineModel π L) (h : HermitianMetric L) :
    ∃ f : X → ℝ, IsWeil L f ∧ ∀ {F : Type} [Field F] [NumberField F]
      (x : X.pt F) (a : F), a ≠ 0 → cvHeight m h x a = f x.support
  iff {L : X.Line} (m : LineModel π L) (h : HermitianMetric L) (f : X → ℝ) :
    IsWeil L f ↔ ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      |f x.support - cvHeight m h x 1| ≤ C

def CVHeights : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Sp K) [IsProper π], CVSpec π

end OAI.NumberTheory.Vojta.Geometry
