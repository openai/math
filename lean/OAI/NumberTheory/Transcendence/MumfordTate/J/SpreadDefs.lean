module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Local
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Smooth.Basic

/-! # Integral models: definitions

For matrix groups and covers in the adelic image theorem (paper 1, §J).
`Model.Spread` asks (after inverting primes up to b):

* The equations, with matrix and inverse-matrix coordinates, define
  the schematic closure: same ideal as all integral relations on
  complex points, extended (that ideal defines the schematic closure over
  the integers for the group over the rationals).
* Smooth and geometric fibers connected, expressed on the coordinate algebra.
* Group law, expressed on points over commutative rings.

For the covering morphism (coordinate projection) also finite étale.

This way when we say e.g. `G(ℤp)`, it's unambiguous which model
is being used and which primes are outside our computed bad set.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups MvPolynomial

variable {n : Type}

/-- After inverting primes ≤ b. -/
def Inverted (b : ℕ) (R : Type) [CommRing R] : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ b → IsUnit (a : R)

namespace Model

variable (G : Model n) (R : Type) [CommRing R]

def ideal : Ideal (MvPolynomial (Bool × n × n) R) :=
  Ideal.span (map (Int.castRingHom R) '' {p | p ∈ G.eqns})

abbrev Coord := MvPolynomial (Bool × n × n) R ⧸ G.ideal R

def coord (i : Bool × n × n) : G.Coord R :=
  Ideal.Quotient.mk _ (X i)

variable [DecidableEq n] [Fintype n]

structure Spread (b : ℕ) : Prop where
  equations {R : Type} [CommRing R] (hR : Inverted b R) :
    G.ideal R = (GLRelations ℤ (G.pts ℂ)).map (map (Int.castRingHom R))
  smooth {R : Type} [CommRing R] (hR : Inverted b R) :
    Algebra.Smooth R (G.Coord R)
  connected_generic : ConnectedSpace (PrimeSpectrum (G.Coord qbar))
  connected_special (p : Nat.Primes) (hp : b < p.val) :
    ConnectedSpace (PrimeSpectrum (G.Coord (kbar p)))
  group {R : Type} [CommRing R] (hR : Inverted b R) : G.IsGroup R

end Model

namespace Cover

variable {G : Model n} (c : Cover G)

def locIdx : Bool × n × n → Bool × Fin c.m × Fin c.m :=
  fun i => (i.1, c.loc i.2.1, c.loc i.2.2)

variable [DecidableEq n] [Fintype n]

structure Spread (b : ℕ) : Prop where
  downstairs : G.Spread b
  upstairs : c.H.Spread b
  hom {R : Type} [CommRing R] (hR : Inverted b R) : c.IsHom R
  finite_etale {R : Type} [CommRing R] (hR : Inverted b R) :
    ∃ φ : G.Coord R →ₐ[R] c.H.Coord R,
      (∀ i, φ (G.coord R i) = c.H.coord R (c.locIdx i)) ∧
      φ.toRingHom.Finite ∧ φ.toRingHom.Etale

end Cover
end OAI.NumberTheory.Transcendence.MumfordTate.J
