module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Relay
public import OAI.NumberTheory.Langlands.AG.Refocus
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Mixed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LegendClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.PackProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.ExposureProof
import OAI.NumberTheory.Langlands.MixedProof
import OAI.NumberTheory.Langlands.AG.RefocusProof
import OAI.NumberTheory.Langlands.RelayProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.PlaqueProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanoramaClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ProjB.CellTotal
import OAI.NumberTheory.Langlands.AG.Concrete.GoodBoundsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Print

/-!
# Full input dictionary (closure)
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall Lightbox
open scoped AG.Concrete

/-- Coefficient coverage, calibration and actual recovery. -/
theorem lightbox (R : Roster) [Subsingleton R.I] :
    (∃ _ : Good (pt R.k), Packs R) ∧
    (∀ (S : Shape R) (i : R.I) (L : SlotLevel (S.profile i).word), Speaks L ∧ Shows L) ∧
    (∀ (S : Shape R) (i : R.I) (a : ℕ) (q : Eon) (h : q.Valid S a), Charged h i) := by
  have := chowField R.k R.p
  have := wrapAPI R.k
  have pk := pack R
  refine ⟨⟨inferInstance, pk⟩, ?_, ?_⟩
  · intro S i L
    have := (tidy S).zar
    exact ⟨speaks pk L, shows L⟩
  · intro S i a q h
    have := (tidy S).zar
    exact charged h i (shows _)

/-- Reading on approximations. -/
theorem lightbox_mixed {R : Roster} [Subsingleton R.I]
    {S : Shape R} {i : R.I} (L : SlotLevel (S.profile i).word) : Mixed L := by
  have := chowField R.k R.p
  have := ProjB.cellAPI
  have := AG.Concrete.ratBound R.p R.k
  obtain ⟨s,t⟩ := (lightbox R).2.1 S i L
  exact mixed L s t.branch

/-- Global reading of the selected sheet. -/
theorem lightbox_refocus (R : Roster) : Refocus R.k := by
  have := chowField R.k R.p
  have := wrapAPI R.k
  exact refocus

/-- Full marked transports in auxiliary coordinates. -/
theorem lightbox_relays {R : Roster} (S : Shape R) : Relays S := by
  have := chowField R.k R.p
  exact relays (TrimOrientLaws.aux S) (hpZero (R := R)) (fun u v => PairProper.proper ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
