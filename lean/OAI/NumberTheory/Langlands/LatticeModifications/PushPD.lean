module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong
import OAI.NumberTheory.Langlands.AG.Op.PoincareSweep

/-! # Marked return transform -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : E ≃ E}
  {w : List (Step n E)} {a t l : ℕ}
  {X Y : Space k} {f : X ⟶ marked p k σ w} {g : Y ⟶ marked p k σ w}
  [ChowBM k] [Biv (Space k)]
  [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]

variable (t l) in
abbrev bounded.pd :
    Op (bounded p k σ w a).toPt →ₗ[ℚ] Op (uBranch.pieceProject p k σ w a t l) :=
  uBranch.pd t l (ι ..)

variable [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E]
    [MarkerOrientationLaws p k n E]

namespace uBranch

lemma pd_gradedIso (r : MarkRange w a t l) (hf : marked.MapsBounded f a)
    (hx : BRep X.toPt) :
    Op.GradedIso (pd t l f) (wordDim w) := by
  have h := Op.gradedIso_poincare (returnLeg.strong_orient w l (latSpace.F p k n 1 σ) (𝟙 _))
    (MarkerOrientationLaws.calibrated r hf) hx
  convert h using 1
  · rfl
  · abel

lemma pd_post (r : MarkRange w a t l)
    (hg : marked.MapsBounded g a) (hy : BRep Y.toPt)
    {u : X ⟶ Y} (hu : BProper u) (e : u ≫ g = f) (x : Op X.toPt) :
    pd t l g (x.post u rfl) = (pd t l f x).post (map t l u e) (map_project ..) := by
  have hf : marked.MapsBounded f a := by subst f; exact hg.comp _
  exact Op.poincare_post (returnLeg.strong_orient ..) (MarkerOrientationLaws.calibrated r hg)
    hy (MarkerOrientationLaws.calibrated r hf) hu (map_project ..)
    (pb_map_portal ..) (MarkerOrientationLaws.base r hg ..) x

end uBranch

lemma bounded.pd_gradedIso [MarkProper p k n E] (r : MarkRange w a t l) :
    Op.GradedIso (bounded.pd (p := p) (k := k) (σ := σ) (w := w) (a := a) t l) (wordDim w) :=
  uBranch.pd_gradedIso r ι_mapsBounded proper.rep

end OAI.NumberTheory.Langlands.LatticeModifications

