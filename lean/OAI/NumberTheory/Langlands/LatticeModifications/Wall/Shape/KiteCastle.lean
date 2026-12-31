module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Costume
public import OAI.NumberTheory.Langlands.AG.Gr.Approximate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CastleLinear

/-! # Ordinary actors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

namespace Shape

variable {R : Roster} [CourtyardAPI R.k]
variable (S : Shape R)

lemma kite_actor {l : ℕ} (hl : 0 < l) : Gr.Actor (S.castle l) := by
  obtain ⟨qp, sm, d⟩ := S.castle_geometry l
  have : NeZero l := ⟨hl.ne'⟩
  exact ⟨qp, S.castle_affine l, sm, ⟨_, d⟩, S.castle_linear l⟩

lemma kite_stage [Gr.StageAPI R.k] (l : ℕ) : (S.dance l).Stage :=
  let h := S.table_geometry l
  Gr.StageAPI.stage_of_affine _ h.1 h.2.1 ⟨_, h.2.2⟩ (S.table_affine _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
