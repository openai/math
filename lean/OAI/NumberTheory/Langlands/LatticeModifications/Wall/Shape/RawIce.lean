module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Costume
public import OAI.NumberTheory.Langlands.AG.Gr.Approximate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CastleLinear
import OAI.NumberTheory.Langlands.AG.GD.ApproxTransport

/-!
# Smooth approximability for the raw positive jet action.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

namespace Shape

variable {R : Roster} (S : Shape R) [CourtyardAPI R.k]

lemma castle_actor {l : ℕ} [NeZero l] : Gr.Actor (S.castle l) := by
  obtain ⟨h,g,j⟩ := S.castle_geometry l
  exact ⟨h,S.castle_isAffine _,g,⟨_,j⟩,S.castle_linear _⟩

lemma approximable [Gr.StageAPI R.k] {l : ℕ} [NeZero l] :
    GD.Approximable R.p (S.gd l) := by
  apply GD.Approximable.of_iso (S.costumeMap l)
  obtain ⟨h,g,j⟩ := S.table_geometry l
  exact (Gr.StageAPI.stage_of_affine (S.dance l) h g ⟨_,j⟩ (S.table_isAffine _)).approx R.p S.castle_actor

lemma atlas_smooth (l : ℕ) : ∃ d, SmoothModel R.p (S.atlas l) d := by
  obtain ⟨h,g,j⟩ := S.table_geometry l
  have := S.atlas_pqp l
  exact ⟨_, inferInstance, _, h, g, j, inv (S.script l), PerfectEquiv.of_isIso _ _⟩

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
