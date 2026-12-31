module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakPayload

/-!
# The affine chart of the peak fibre
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG AG.Space Shape

variable {R : Roster} {S : Shape R}

namespace Fan

variable {A B : R.Alg} (f : Fan S)

/-- Vector with coordinates `u=1` and rung coefficients `z`. -/
def pad (z : S.Rung → A) : S.LandVec A :=
  landVec 1 (fun j i => z (toRung ⟨j.1, j.2, i⟩))

lemma regular_pad (z : S.Rung → A) : (pad z).Regular f.w :=
  WP.Vec.regular_of_u (isUnit_one (M := A))

set_option backward.isDefEq.respectTransparency.types false in
lemma pad_map (φ : A ⟶ B) (z : S.Rung → A) :
    (pad z).map φ rfl = pad (φ ∘ z) := by
  apply land_ext
  · simp [pad]
  · intro j i
    refine (landCoord_map _ _ _ _).trans ?_
    simp [pad]

/-- Affine chart. -/
def field : R.unitFlat S.Rung ⟶ f.wp where
  app z := (pad z.2).pt (f.regular_pad _)
  naturality φ z := by
    erw [WP.Vec.map_pt φ rfl]
    congr 1
    exact (pad_map ..).symm

/-- Perfected affine chart. -/
def meadow : R.meadow S.Rung ⟶ f.land :=
  R.meadowPerf _ ≫ f.field.perfection R.p

lemma meadow_γ : f.meadow ≫ f.γ = R.meadowFlat _ ≫ f.field := by
  exact congrArg (R.meadowPerf S.Rung ≫ ·) (f.field.perfection_proj _)


lemma represents_meadow (z : R.meadow S.Rung A) :
    f.Represents
      (landVec 1 (fun j i => core.proj _ _ (z (toRung ⟨j.1, j.2, i⟩))))
      (f.meadow.app z) := by
  refine ⟨f.regular_pad (fun k => core.proj _ _ (z k)), ?_⟩
  change f.field.app ((), fun k => core.proj _ _ (z k)) = (f.meadow ≫ f.γ).app z
  rw [meadow_γ]
  exact congrArg f.field.app (R.meadowFlat_app S.Rung z).symm

end Fan

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

class Shape.PeakGeoAPI (S : Shape R) : Prop where
  openImm (f : Fan S) : OpenImm f.meadow
  range (f : Fan S) : Set.range (ptMap f.meadow) = f.boundary.nonvanishing
  orientation (f : Fan S) :
    f.payload.op.thenAs (flatOp f.meadow) (Subsingleton.elim ..) =
      R.meadowOp S.Rung

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
