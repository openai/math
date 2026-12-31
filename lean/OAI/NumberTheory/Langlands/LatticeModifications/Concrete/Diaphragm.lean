module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Mixed
public import OAI.NumberTheory.Langlands.AG.Wrap
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
import OAI.NumberTheory.Langlands.AG.RefocusProof
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision

/-!
# Side conditions in envelope focus and calibration
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Langlands

open Set _root_.CategoryTheory Langlands.AG Space

open palette
open scoped Langlands.AG.Concrete

/-- Applying the focus recipe (`thenAs` and `post` here):
checking domain hypotheses of bivariant rules. -/
theorem diaphragm (K : Wall.Ground) {X Z : Space K.k} {f : Z ⟶ X} (w : Wrap f) :
    BProper f ∧ BProper (pb.snd f (proj f Unit)) ∧
    OpenImm (pickGraph w.comm) ∧ BFlat (pickGraph w.comm) 0 ∧
    IsClosed (cap f Unit) ∧ BProper (locus.incl (cap f Unit)) ∧
    BProper w.mark ∧ BProper w.embark := by
  have := chowField K.k K.p
  have c := w.carries
  have h : BProper f := w.classifier.branch.bproper
  have g := openImm_pickGraph w.comm w.classifier.diagonal
  exact ⟨h,h.base (pb.isPullback ..),g,g.bsmooth.flat,c.closed,
    locus.proper c.closed,c.proper,c.bequiv.proper⟩

open Wall Lightbox

theorem diaphragm_host {R : Roster} {S : Shape R} {i : R.I}
    (L : SlotLevel (S.profile i).word) (D : View R.p R.k R.n R.E)
    (t : D.S ⟶ latSpace R.p R.k R.n R.E) :
    PerfectLocal R.p (host L t) := by
  have := D.qp
  have := (tidy S).perfect
  exact (pb.isPullback (far L) t).perfectLocal (p := R.p)

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
