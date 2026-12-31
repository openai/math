module

public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.AffSpace.AffineTotal
public import OAI.NumberTheory.Langlands.AG.ChowLocalization
public import OAI.NumberTheory.Langlands.AG.ChowDegree
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.AG.Cyclic
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! Inputs to AngleLaw from Chow APIs. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable (G : Ground) [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]

namespace Ground

omit [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] in
lemma meadowFlat_perfect (ι : Type) : PerfectEquiv G.p (G.meadowFlat ι) :=
  (PerfectEquiv.of_isIso _ (G.meadowPerf ι)).comp (PerfectEquiv.proj _ _)

theorem basis [FlatBasic G.k] [TotalChowAPI G.k]
    [AffineHomotopyAPI G.k] [ChowModelAPI G.k] : G.Basis where
  ordinary ι _ := by
    rw [← Nat.card_eq_fintype_card]
    exact AffSpace.bsmooth _ ι
  ordinary_space ι _ := by
    let X := pt G.k
    let g := inv (AffSpace.fromTotal X ι)
    have hg : (flatOp g).Homotopy 0 := by
      rw [flatOp_iso]
      exact BEquiv.homotopy_iso g
    have he := QC.free_hasRank X ι
    have := (total_homotopy he).thenAs hg (show _ = toPt _ from Subsingleton.elim ..)
    rw [flatOp_thenAs he.bsmooth.flat (BSmooth.iso g).flat, Nat.card_eq_fintype_card,
      add_zero] at this
    exact this
  core_equiv ι _ := by
    have := (G.meadow_affine ι).scheme
    have : IsScheme (G.unitFlat ι) := (affSpacePt_isAffine ι).scheme
    exact (G.meadowFlat_perfect ι).bequiv
  core_space ι _ := by
    have := (G.meadow_affine ι).scheme
    have : IsScheme (G.unitFlat ι) := (affSpacePt_isAffine ι).scheme
    exact (G.meadowFlat_perfect ι).homotopy

end Ground

theorem openSurjAPI (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [FlatCyclesAPI k] [Good (pt k)] : OpenSurjAPI k where
  point x := ⟨_,(ptDeg_spec x).symm⟩
  res hf := by
    have := hf.mono
    exact flat_surjective hf.bsmooth.flat

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
