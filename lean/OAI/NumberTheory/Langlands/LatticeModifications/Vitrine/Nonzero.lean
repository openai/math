module

public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowDegree
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
import OAI.NumberTheory.Langlands.AG.Integrate
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-!
# Hyperplane class nonvanishing on a perfected projective space
-/

open CategoryTheory

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k] [CycleAPI k]
  [ChowModelAPI k] [ProjChowAPI k]

/-- The hyperplane operator on perfected projective space is nonzero
in positive dimension. -/
lemma nonzero (ι : Type) [Finite ι] [Nontrivial ι] :
    c1 ((ProjSpace.O1 (pt k) ι).pull (perfection.proj p _)) ≠ 0 := by
  let L := ProjSpace.O1 (pt k) ι
  have proj := ProjChowAPI.projLaw (QC.free_hasRank (pt k) ι)
  change Op.ProjLaw _ (c1 L) _ at proj
  have := proj.proper.rep.source
  have := ChowModelAPI.zariski (ProjSpace (pt k) ι)
  have e := ChowModelAPI.proj_equiv p (ProjSpace (pt k) ι)
  intro h
  rw [c1_pull] at h
  change A.pull _ (c1 L) = 0 at h
  have vanish : c1 L = 0 := by
    simpa only [h, mul_one, map_zero, e.integral_one] using
      (e.op.integral_pull_mul e.proper (c1 L) 1).symm
  have hr : 1 < Nat.card ι := Finite.one_lt_card
  have pair := (proj.basis (.id_horiz _)).pair
    (i := Nat.card ι - 2) (j := 1) (by omega) (ptClass k)
  rw [ite_eq_left (by omega)] at pair
  apply ptClass_ne_zero (k := k)
  simpa [Op.projPut, vanish] using pair.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
