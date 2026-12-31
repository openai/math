module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Parcel
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CenterClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PairInvariantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.EyeGeometry
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.FrillClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.MassAPI.MassClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Buyer

/-!
# Reading actual markers
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall AG Space
open scoped LatticeModifications.Concrete AG.Concrete

variable {R : Roster}

attribute [local instance]
  J.allValid Rialto.CourtAPI.proved Rialto.MassAPI.proved

theorem glossary {S : Shape R} (c : S.Center) :
    ∃ ma : MarkActionLaws R.p R.k R.n R.E, ∃ mp : MarkProper R.p R.k R.n R.E,
      letI := ma
      letI := mp
      c.Glossary ∧ c.Delivery := by
  obtain ⟨d⟩ := Shape.Center.RadiumAPI.nonempty c 0
  have flag : BProper c.carpet.toPt := (c.a.velvet_panorama _).bproper
  have quill (z : c.Quill) := (c.trim z).panorama.bproper
  have g : c.Glossary := {
    reader := d.reader
    silk := Mosaic.MossVelvetLaw.silk _
    writer := fun spec silk => spec.writer silk
    plain := c.unmarked
    stem := by
      intro a t l r ζ
      exact ⟨MarkerAPI.piece_branch r,
        (MarkerProper.project r (bounded.ι_mapsBounded ..) (MarkProper.proper ..)).rep,
        (c.a.closed_select r ζ).branch, (c.a.open_select r ζ).bsmooth.flat,
        (AffineEtaleAPI.bsmooth (c.a.finite_look r ζ).affine (c.a.etale_look r ζ)).flat⟩
    postmarks := inferInstance
    flag := flag
    quill := quill
    chern := inferInstance
    flat := inferInstance }
  have ambient : BProper c.loft.toPt := (c.profile.cast_panorama c.a _).bproper
  have proper : BProper c.spool := BProper.of_comp ambient flag.rep
  refine ⟨_,_,g,g.delivery ⟨flag,ambient,quill,proper,?_⟩⟩
  intro e
  simp only [Shape.Center.printRun, Shape.Center.panels, ← c.idx_apply, Equiv.symm_apply_apply]
  exact c.profile.cast_post c.a R.k e

theorem parcel {S : Shape R} [MarkActionLaws R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]
    (c : S.Center) : c.Parcel := by
  obtain ⟨_,_,_,d⟩ := glossary c
  exact d.parcel (c.a.velvet_panorama _).bsmooth.flat (fun z => (c.trim z).panorama.bsmooth.flat)

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
