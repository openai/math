module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.KummerCocycle
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Diagonal
public import Mathlib.Basic.Complex.Basic

/-!
# Inputs for computing étale cohomology of the projective line

Interface for the construction of a hyperplane class satisfying simple
functorial, support, and nonvanishing properties. This is the key input
to computing the entire cohomology of the line.

Intermediate interface for constructing the class by a Kummer symbol,
requiring nonvanishing over ℂ alone.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveLine

namespace OAI.NumberTheory.Transcendence

/-- Projective line hyperplane class. -/
structure EtLineGenerator (n : ℕ) where
  c {S : Scheme.{0}} (z : KummerRoot.On n S) :
    Et.cohom (ZMod n) (ProjectiveLine S) 2
  natural {S T : Scheme.{0}} (z : KummerRoot.On n S) (f : T ⟶ S) :
    (Et.pull _ (map f)).H 2 (c z) = c (z.pull f)
  lands {S X : Scheme.{0}} (z : KummerRoot.On n S) {x : X ⟶ ProjectiveLine S}
    {i : Fin 2} (h : Lands x i) : (Et.pull _ x).H 2 (c z) = 0
  apart {S X : Scheme.{0}} (z : KummerRoot.On n S) {x y : X ⟶ ProjectiveLine S}
    (h : Apart x y) :
    (Et.pull _ x).H 2 (c z) + (Et.pull _ y).H 2 (c z) = 0
  ne {K : Type} [Field K] [IsAlgClosed K] (z : KummerRoot.On n (Sp K)) :
    c z ≠ 0

class EtHasLineGenerator : Prop where
  nonempty (n : ℕ) (h : 1 < n) : Nonempty (EtLineGenerator n)

/-- A Kummer symbol on units; the nonvanishing condition is over ℂ,
saying the symbol of the coordinate is nonzero even modulo classes
pulled back from the two charts. -/
structure EtLineSymbol (n : ℕ) where
  κ {X : Scheme.{0}} (z : KummerRoot.On n X) (t : Γ(X, ⊤)ˣ) :
    Et.cohom (ZMod n) X 1
  natural {X Y : Scheme.{0}} (z : KummerRoot.On n X)
    (t : Γ(X, ⊤)ˣ) (f : Y ⟶ X) :
    (Et.pull _ f).H 1 (κ z t) = κ (z.pull f) (f.unitMap t)
  mul {X : Scheme.{0}} (z : KummerRoot.On n X)
    (t u : Γ(X, ⊤)ˣ) : κ z (t * u) = κ z t + κ z u
  ne_complex (z : KummerRoot n ℂ) (a b) :
    (Et.pull (ZMod n) (cover (Sp ℂ)).left).H 1 a -
      (Et.pull (ZMod n) (cover (Sp ℂ)).right).H 1 b ≠
    κ (z.sp.pull ((cover (Sp ℂ)).W.ι ≫ π _)) (overlap (Sp ℂ))

class EtHasLineSymbol : Prop where
  nonempty (n : ℕ) (h : 1 < n) : Nonempty (EtLineSymbol n)

end OAI.NumberTheory.Transcendence
