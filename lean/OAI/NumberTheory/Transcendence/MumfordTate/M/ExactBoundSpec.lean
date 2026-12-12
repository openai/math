module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSystemSpec

/-! # Explicit threshold variant for measurement targets -/

@[expose] public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open Deep Groups Cell

local notation "s" => algebraMap ℚ ℂ

variable (pp : PP)
variable {n : Type} [DecidableEq n] [Fintype n]

def SourcePiece (sp : Bool) (N : ℤ) (Y : Sys ⊥ n) : Prop :=
  ∃ (A : SchFT ℚ) (i t : ℤ) (r : (single A).Frames s i n),
    0 ≤ i ∧ i + 21 ≤ N + t ∧
    Smooth A.π ∧ (if sp then IsProjective A.π else IsAffine A.X) ∧
    Y = (r.sys pp ⊥).tateTwist tateSys t

/-- Subquotient of a finite sum of twists of smooth affine
(or, when `sp`, smooth projective) cohomology, with explicit
bound on the degrees relative to the twists. When `sp`, also a direct summand. -/
def Bound (sp : Bool) (X : Sys ⊥ n) (N : ℤ) : Prop :=
  ∃ (l : FI) (m : l → FI) (Y : ∀ i, Sys ⊥ (m i)),
    (∀ i, SourcePiece pp sp N (Y i)) ∧
      (if sp then ∃ q j, SplitMaps (RSys.iSum Y) X q j else X.Subquotient (RSys.iSum Y))

structure BoundedResult : Prop where
  mixed_bound {n : Type} [DecidableEq n] [Fintype n] (X : Sys ⊥ n) :
    GeometricAt pp ⊥ X → ∃ N, Bound pp false X N
  pure_bound {n : Type} [DecidableEq n] [Fintype n] (X : Sys ⊥ n) :
    PurePart pp X → ∃ N, Bound pp true X N
  mixed_goal {n : Type} [DecidableEq n] [Fintype n] (X : Sys ⊥ n) {N a : ℤ} :
    Bound pp false X N → N ≤ a → MixedGoal pp (X.tateTwist tateSys a)
  pure_goal {n : Type} [DecidableEq n] [Fintype n] (X : Sys ⊥ n) {N a : ℤ} :
    Bound pp true X N → N ≤ a → PureGoal pp (X.tateTwist tateSys a)

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
