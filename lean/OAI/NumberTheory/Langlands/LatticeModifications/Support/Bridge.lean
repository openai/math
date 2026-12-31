module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Transit
public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Build.Mirror
public import OAI.NumberTheory.Langlands.AG.Higher.FacetsChart

/-!
# Equivariant support engine
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

theorem bridge (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    [ChartedAPI k] [AmpleAPI] [EmbeddingAPI]
    [BM (Space k)] [ChowModelAPI k] [PlotAPI k] [Shapes k]
    (F : Fuel k) : Power p F.book := by
  have : Helper p k := Build.helpers p
  have : Fog k := Build.fog p
  have : QP (pt k) := Shapes.point
  have whole (ι : Type) [Finite ι] : Whole (AffSpace (pt k) ι) (Nat.card ι) := by
    have : QP (plane k ι) := Shapes.plane_qp _
    have : QP (AffSpace (pt k) ι) := Shapes.affine_qp _ _
    have := Fog.qp (plane k ι)
    have := Fog.qp (AffSpace (pt k) ι)
    exact (plane_body k ι).iso (plane.aff ..)
  have : Box k :=
    ⟨Shapes.affine_qp _, fun ι _ => (whole ι).irr, fun ι _ => (whole ι).eq⟩
  have : Sight k := by
    constructor
    intro X _ s c i
    obtain ⟨Y, y, j, a, _, d, e, b, f⟩ := window p c i
    have : QP (axis k) := Shapes.axis_qp
    exact ⟨Y, y, j, a, d, e, b, axis k, Fog.qp _, (axis_body k).irr, (axis_body k).eq.le, f⟩
  intro G A X _ _
  exact power p F

end OAI.NumberTheory.Langlands.LatticeModifications.Support
