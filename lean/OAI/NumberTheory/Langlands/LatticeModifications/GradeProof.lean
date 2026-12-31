module

public import OAI.NumberTheory.Langlands.LatticeModifications.PushPD
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedGrade
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerProper
public import OAI.NumberTheory.Langlands.AG.Negative
import OAI.NumberTheory.Langlands.AG.Rep

/-! # Marker grade bound -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
    (n : ℕ) (E : Type)
    [ChowBM k] [Biv (Space k)] [CycleAPI k] [ChowModelAPI k] [ChowPointAPI k]
    [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]
    [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E] [MarkerOrientationLaws p k n E]
    [MarkProper p k n E] [MarkerProper p k n E] [MarkerAPI p k n E]

theorem markGrade : MarkGrade p k n E where
  vanish := by
    rintro σ w a i x hx (h|h)
    · have hz := hx.eval (pt_duality k).degree
      rw [zero_sub, grade_eq_bot (fun y => (h.trans_le (iDim_nonneg y)).ne'), Submodule.mem_bot] at hz
      apply (pt_duality k).ext
      rw [hz]
      exact (map_zero (Op.onClass ..)).symm
    · have r := MarkRange.start_iff.mpr (le_refl (MarkRange.start w a : ℕ∞))
      have hh := bounded.pd_gradedIso (p := p) (k := k) (σ := σ) r
      apply hh.bijective.injective
      rw [map_zero]
      exact Op.neg_finite p (MarkerAPI.piece_branch r).finiteMap
        (MarkerProper.project r bounded.ι_mapsBounded bounded.proper).rep
        ((hh.degree ..).mpr hx) (by omega)

end OAI.NumberTheory.Langlands.LatticeModifications
