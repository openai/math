module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerProper
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.AG.Excision
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-! Representability of the portal. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)} {X : Space k}
  [ChowBM k] [Biv (Space k)] [MarkProper p k n E]

lemma markerProper [MarkerAPI p k n E] [Orientation k] [BranchExcisionAPI k]
    [ProperCancel (Space k)] :
    MarkerProper p k n E where
  project {_ _ _ t l _ _} r h hx := by
    let s := pb_map t l _ (bounded.lift_ι h)
    rw [← map_project _ _ _ (bounded.lift_ι h)]
    exact ((bounded.proper_in hx).base s.flip).comp (MarkerAPI.piece_branch r).bproper

variable [MarkerProper p k n E] [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  {a t l : ℕ} {f : X ⟶ marked p k σ w}

lemma portal_rep (r : MarkRange w a t l) (hf : marked.MapsBounded f a) :
    BRep (portal t l f) := by
  apply BRep.base _ (pb_map_portal _ _ _ (bounded.lift_ι hf))
  apply (bounded.proper.rep.base (prod.isPullback ..)).of_comp
  rw [portal_snd]
  exact (MarkerProper.project r bounded.ι_mapsBounded bounded.proper).rep.comp
    (returnLeg.strong_orient ..).rep

end OAI.NumberTheory.Langlands.LatticeModifications

