module
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Truss
public import OAI.NumberTheory.Langlands.UFrame.RankedFlat
import all OAI.NumberTheory.Langlands.TrussProducer

/-! # A splitting truss that re-flattens to identity -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum


open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable [Serre.Available.{0}] {I : Type} {J : I → Type}
  (U : UFrame I) (V : ∀ i, UFrame (J i)) (H : Sigma J → Heart)

lemma split_truss : ∃ q : Heart.Truss U V (U.bind V) H (fun i j => ⟨i,j⟩),
    Nonempty (AI (.id _) (q.E.seq (U.rankedFlat V (fun i j => (H ⟨i,j⟩).C)))) := by
  refine ⟨Heart.truss H (.id (U.bind V)), ?_⟩
  have e := ((UFrame.Reindex.id (U.bind V)).splitGlue (fun p => (H p).C)).symm
  rw [UFrame.Reindex.ranked_id] at e
  exact ⟨e⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
