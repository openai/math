module

public import OAI.NumberTheory.Transcendence.Geo.Along.Naive
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs

/-!
# Families with good models, and reading their fibers

Our good-model convention uses *projective* SNC compactifications.

Uses and adapts this project throughout; in particular
the `Fiber.evalN` computation, the frame convention for periods,
OAI.NumberTheory.Transcendence.IteratedPeriods proto-spreads.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Groups

variable {A : Type} [CommRing A]

/-- Spread is compatible with an SNC model.

On a pair we will use this with an actual compactification arrow.
Use this more general condition for some lemmas on cells.
-/
def Compatible (X : Cell (SchFT A)) : Prop :=
  ∃ D : Cell (SNC A), Nonempty (D.map (SnPair.openF _) ≅ X)

/-- Allowable cohomological source in §8. -/
def Source (X : Cell (SchFT A)) : Prop :=
  (∃ Z : SNC A, X = .single Z.U) ∨
  (∃ (Z D : SNC A) (j : D ⟶ Z), IsClosedImmersion j.U.hom ∧
    j.U.hom.ker.IsCartier ∧ X = .pair j.U)

variable {X : Cell (SchFT A)} {n : Type} [Fintype n] {i : ℤ}

/-- Betti coordinates on the fiber in the indicated basis. -/
def betti {pt : (Sp A).pt ℂ} (b : Basis n ℚ (X.HB pt ℚ i)) :
    (n → ℂ) →ₗ[ℂ] X.HB pt ℂ i :=
  Fintype.linearCombination ℂ (fun j => X.castB pt i ℚ ℂ (b j))

variable [DecidableEq n]

/-- The fiber MHS on Betti coordinates. -/
def FitsMHS (pt : (Sp A).pt ℂ) (b : Basis n ℚ (X.HB pt ℚ i)) (M : MHS n) : Prop :=
  ∀ {k : Type} [Field k] (s : k →+* ℂ) {t : A →+* k} {Y : Cell (SchFT k)}
    (f : Cell.Along Y X (Sp.map t)) (h : (Sp.map t).pt (Sp.pt s) = pt),
    f.IsCart →
      (∀ w, M.W w = (Y.W s ℂ i w).comap ((f.pullB ℂ i h).comp (betti b))) ∧
      (∀ p, M.F p = (Y.F s i p).comap ((f.pullB ℂ i h).comp (betti b)))

/-- Period matrix computes comparison on the fiber in these coordinates. -/
def FitsPeriod (pt : (Sp A).pt ℂ) (b : Basis n ℚ (X.HB pt ℚ i))
    (d : n → X.HN i) (P : GL n ℂ) : Prop :=
  ∀ {k : Type} [Field k] (s : k →+* ℂ) {t : A →+* k} {Y : Cell (SchFT k)}
    (f : Cell.Along Y X (Sp.map t)) (h : (Sp.map t).pt (Sp.pt s) = pt),
    f.IsCart →
      ∀ j, f.pullB ℂ i h (betti b (P.val.col j)) =
        Y.period s i (Y.fromN i (f.pullN i (d j)))

lemma Compatible.single (Z : SNC A) : Compatible (.single Z.U) :=
  ⟨.single Z, ⟨Cell.mapSingleIso (SnPair.openF _) Z⟩⟩

lemma Compatible.pair {Z D : SNC A} (j : D ⟶ Z) : Compatible (.pair j.U) :=
  ⟨.pair j, ⟨Cell.mapPairIso (SnPair.openF _) j⟩⟩

lemma Source.compatible (h : Source X) : Compatible X := by
  obtain ⟨Z, rfl⟩ | ⟨Z,D,j,-,-,rfl⟩ := h
  · exact .single Z
  · exact .pair j

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
