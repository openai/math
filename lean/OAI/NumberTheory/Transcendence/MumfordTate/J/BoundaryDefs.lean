module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs
public import OAI.NumberTheory.Transcendence.Eff.RealDefs

/-!
# Boundary map for a central cover

* `ModGood`: Properties of our models over ℚₚ, ℤₚ, and mod p.
* `boundary`: A concrete way to refer to boundary classes, using the
  actual cocycles in the class (no choice of representative).
* `BoundaryToolkit`: Assembly node including effective bound past which
  `ModGood` holds.

We use generic- and special-fiber points, not scheme-theoretic
smoothness, etc. We need that reduction identifies kernels and
fibers on integral points. Then the boundary computed directly on
characteristic-zero fiber points agrees with computing it on
special fiber points (identifying the kernels by reduction).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Effective Arith.Local Matrix

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n}

namespace Cover

variable (c : Cover G) (p : Nat.Primes)

/-- Base change information in characteristic zero. -/
structure GenericGood : Prop where
  good : c.Good
  isogeny (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    c.Isogeny K
  bijOn_Z {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K) :
    Set.BijOn (GeneralLinearGroup.map ι) (c.Z qbar) (c.Z K)

/-- Good reduction properties needed for our arguments on points. -/
structure ModGood : Prop extends c.GenericGood where
  iso : c.Isogeny (kbar p)
  card : (c.Z (kbar p)).ncard < p.val
  integral ⦃y⦄ : y ∈ c.H.pts (Qpbar p) → IsInt (c.q y) → IsInt y
  reduce_Z : Set.BijOn (reduceGL p) (c.Z (Qpbar p)) (c.Z (kbar p))

def fiber {R : Type} [CommRing R] (x : GL n R) : Set (GL (Fin c.m) R) :=
  {y | y ∈ c.H.pts R ∧ c.q y = x}

/-- The local boundary class of an integral point, presented as its set
of cocycle representatives. The intended convention is
`∂x = [g ↦ y⁻¹ g(y)]` where y lifts x. -/
def boundary (x : GL n ℤ_[p]) : Set (GQp p → GL (Fin c.m) (Qpbar p)) :=
  (fun y (g : GQp p) => y⁻¹ * GeneralLinearGroup.map g.toRingHom y) ''
    c.fiber (GeneralLinearGroup.map (Zp_Qpbar p) x)

/-- The corresponding construction after reduction, with inflation,
for comparison. -/
def residualBoundary (x : GL n ℤ_[p]) : Set (GQp p → GL (Fin c.m) (kbar p)) :=
  (fun y (g : GQp p) => y⁻¹ * GeneralLinearGroup.map (MulSemiringAction.toRingHom _ _ g) y) ''
    c.fiber (red p x)

end Cover

/-- Assembly node. -/
class BoundaryToolkit : Prop where
  generic {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G} :
    c.Good → c.GenericGood
  list_Z : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (G : Model n) (c : Cover G) (_ : c.Good),
      FIND l : List (GL (Fin c.m) qbar), ∀ z, z ∈ l ↔ z ∈ c.Z qbar)
  spread : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (G : Model n) (c : Cover G) (_ : c.Good),
      FIND b : ℕ, ∀ p : Nat.Primes, b < p.val → c.ModGood p)

end OAI.NumberTheory.Transcendence.MumfordTate.J
