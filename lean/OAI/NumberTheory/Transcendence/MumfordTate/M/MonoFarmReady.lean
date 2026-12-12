module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineTarget
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Pre
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-!
# Farm-level premeasurement interface

A strengthening of the premeasurement theorem used for G, supporting
also the pure clause of measurement.
-/

@[expose] public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Cell Betti

local notation "s" => algebraMap ℚ ℂ

/-- Premeasurement for the farm. In addition, the shadow is itself a
subquotient of cohomology with a particular degree and twist. -/
def Farm.Measured (F : Farm) : Prop :=
  ∀ [StiffGeometry] (p : Nat.Primes)
    {n : Type} [DecidableEq n] [Fintype n] (b : (single F.A).BBasis s F.d n),
    ∃ S : Setup, S.Full p ∧
      (((single F.A).gsys s F.d b).tateTwist (GSys.tate s) F.r).Subquotient S.univ ∧
      ∃ (A : SchFT ℚ) (m : ℕ) (u : (single A).BBasis s F.d (Fin m)),
        Smooth A.π ∧ IsQuasiProjective A.π ∧
        S.univ.Subquotient (((single A).gsys s F.d u).tateTwist (GSys.tate s) F.r)

/-- Supports both parities. -/
def FarmMeasurement : Prop := ∀ F : Farm, F.Vanish → F.Measured

end OAI.NumberTheory.Transcendence.MumfordTate.M
