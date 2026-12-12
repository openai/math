module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Arc
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Hodge filtration and flat connection in de Rham coordinates

Calibration of `Panel.dFlag` and `Panel.matrix`, for sound systems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix FormalFlags

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

namespace Panel

/-- Properties of dFlag as an algebraic flag. -/
structure Gleam (X : Panel p H n) : Prop where
  projector {R : Type} [CommRing R] (x : H.A →+* R) {i f} :
    X.Projector i f → X.dFlag x i = (f.map x).mulVecLin.range
  good {R : Type} [CommRing R] (x : H.A →+* R) :
    (X.dFlag x).Good
  rank {k : Type} [Field k] (x : H.A →+* k) (s : H.Mark) (i : ℤ) :
    Module.finrank k (X.dFlag x i) = Module.finrank ℂ ((X.fiber s).F i)
  eval (s : H.Mark) : (X.dFlag (H.eval s)).map (X.P s).val = (X.fiber s).F
  pull {J : Hall} (f : Pass J H) {R : Type} [CommRing R] (x : J.A →+* R) :
    (X.pull f).dFlag x = X.dFlag (x.comp f.ψ)

/-- Algebraic flatness and Griffiths in matrix form. -/
structure Lit (X : Panel p H n) : Prop where
  flat {R : Type} [CommRing R] [Algebra ℚ R]
      (x : H.A →+* R) (d e : Derivation ℚ R R) :
    X.matrix x ⁅d, e⁆ =
      (X.matrix x e).map d - (X.matrix x d).map e +
        X.matrix x d * X.matrix x e - X.matrix x e * X.matrix x d
  griff {R : Type} [CommRing R] [Algebra ℚ R]
      (x : H.A →+* R) (d : Derivation ℚ R R) (i : ℤ) :
    ∀ v ∈ X.dFlag x i, d ∘ v + X.matrix x d *ᵥ v ∈ X.dFlag x (i - 1)

end Panel

class AlgebraicFlagLaws : Prop where
  gleam {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Panel p H n} : X.Sound → X.Gleam

class FilteredConnections : Prop where
  lit {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Panel p H n} : X.Sound → X.Lit

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
