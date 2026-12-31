module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.Finite

/-! Perfect-QP. -/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground

open AG Space

lemma unitFlat_qp [AmpleAPI] (G : Ground) (ι : Type) [Finite ι] :
    QP (G.unitFlat ι) := by
  refine QuasiProjMap.qp ⟨?_,?_⟩
  · let sq := AffSpace.isPullback (ptIso G.k).hom ι
    apply FiniteType.base _ sq
    let A := baseAlg G.k
    rw [← IsIso.inv_hom_id_assoc (AffSpace.ofSpec A ι) (AffSpace.π ..),
      AffSpace.ofSpec_π]
    apply (FiniteType.of_isIso _).comp
    rw [finiteType_spec]
    change (algebraMap A (MvPolynomial ι A)).FiniteType
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  · exact ⟨_, ((affSpacePt_isAffine _).affine .pt _).quasiAffine.relAmple ⟨_,QC.unit_isLine _⟩⟩

theorem meadowQP [AmpleAPI] (G : Ground) : MeadowQP G where
  pqp ι _ := ((G.unitFlat_qp ι).perfection G.p).of_iso (asIso (G.meadowPerf ι))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
