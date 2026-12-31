module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Smaller
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LightboxClosure
import OAI.NumberTheory.Langlands.NegativeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.FilmProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.PanProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Underprint
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimStrong
import OAI.NumberTheory.Langlands.AG.Concrete.TempleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OvenClosure
import OAI.NumberTheory.Langlands.AG.Concrete.StageClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureGeometry
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ThinsClosure
import OAI.NumberTheory.Langlands.AG.Concrete.CalibrationClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanoramaClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.GoodBoundsClosure

/-!
# Smaller-support dictionary (closure)
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall Lightbox
open scoped AG.Concrete

attribute [local instance]
  chartedAPI wrapAPI landAPI scanAPI Net.stackClosure

variable {R : Roster} [Subsingleton R.I] {S : Shape R} {i : R.I}

theorem lightbox_smaller (L : SlotLevel (S.profile i).word) : Smaller L := by
  have := chowField R.k R.p
  have := AG.Concrete.ratBound R.p R.k
  have := (tidy S).zar
  obtain ⟨g,pk⟩ := (lightbox R).1
  obtain ⟨s,t⟩ := (lightbox R).2.1 S i L
  exact ⟨fun h => ⟨h.bproper, h.base (pb.isPullback ..).flip⟩,
    fun h => negative L _ h pk s t.branch, masked L t, pan L s⟩

theorem lightbox_underprint (i : R.I) {a l : ℕ}
    (b : S.Bright l) (y : Years S a l) : Underprint i y := by
  have := chowField R.k R.p
  obtain ⟨s,t⟩ := (lightbox R).2.1 S i (y.2.1.height i)
  exact underprint i b y s t ((lightbox R).2.2 S i a _ _)

theorem lightbox_reframes (L : SlotLevel (S.profile i).word)
    {T : Space R.k} {f : T ⟶ Packet S i L.a} (h : BProper f) :
    Reframes L f := by
  have := chowField R.k R.p
  exact reframes L f S.auxStrong
    ((lightbox_smaller L).proper h).proper.rep ((lightbox R).2.1 S i L).1

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
