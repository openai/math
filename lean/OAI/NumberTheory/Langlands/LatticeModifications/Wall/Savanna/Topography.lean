module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna.JoltProof
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.AffSpace.AffineTotal
public import OAI.NumberTheory.Langlands.TeichHomotopy
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen

/-! Homotopy on meadows and the digit space (over general ground fields). -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna
open AG Space _root_.CategoryTheory

variable (G : Savanna)
  [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  [AffineHomotopyAPI G.k] [ChowModelAPI G.k]

lemma contract (ι : Type) [Fintype ι] : BHomotopy (G.meadow ι).toPt := by
  have := (G.meadow_affine ι).scheme
  have : IsScheme (G.unitFlat ι) := (affSpacePt_isAffine ι).scheme
  have h := (PerfectEquiv.of_isIso _ (G.meadowPerf ι)).comp (PerfectEquiv.proj _ _)
  exact h.homotopy.bhomotopy.comp ((BEquiv.homotopy_iso (inv (AffSpace.fromTotal (pt G.k)
    ι))).bhomotopy.comp (total_homotopy (QC.free_hasRank (pt G.k) ι)).bhomotopy)

variable [FlatAPI G.k] [OpenSurjAPI G.k] (n : ℕ) (E : Type) [Finite E]

lemma teich_homotopy (l : ℕ) : BHomotopy (teich G.p G.k n E l).toPt := by
  let ι := Teich.Index n E l
  let := Fintype.ofFinite E
  let u : teich G.p G.k n E l ⟶ G.meadow ι :=
    Hom.perfection _ (Teich.openSub ..).ι ≫ inv (G.meadowPerf _)
  have h : OpenImm u :=
    ((Teich.openImm ..).perfection _).comp (OpenImm.of_isIso _)
  exact (G.contract ι).open_section h (i := teich.origin ..)
    (Subsingleton.elim ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna
