module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineTarget
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-! # Weight-sharp top affine reduction for smooth quasi-projective input

Refinement of TopAffine controlling dimension/twist (and giving a simple
explicit bound), for a single cohomology object. Here "weight" refers to
the formal lower endpoint given by dimension and twist; we do not need
weights for the proof. Used for pure measurement.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell Groups MumfordTate.M

local notation "s" => algebraMap ℚ ℂ
local notation "τ" => GSys.tate s

/-- Top affine reduction with explicit threshold and dimension. -/
def Sharp : Prop :=
  ∀ (X : SchFT ℚ) [Smooth X.π] [IsQuasiProjective X.π]
    (i : ℤ) {n : Type} [DecidableEq n] [Fintype n] (b : (single X).BBasis s i n)
    (a : ℤ), 0 ≤ i → i + 10 ≤ a →
    ∃ (F : Farm) (m : ℕ) (b' : (single F.A).BBasis s F.d (Fin m)),
      (F.d : ℤ) = 2 + 2*a - i ∧
      F.Vanish ∧
      (((single X).gsys s i b).tateTwist τ a).Subquotient
        (((single F.A).gsys s F.d b').tateTwist τ F.r)

end OAI.NumberTheory.Transcendence.TopAffine
