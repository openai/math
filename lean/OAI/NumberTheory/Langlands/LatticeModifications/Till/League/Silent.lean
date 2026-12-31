module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.LeagueWard
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.TraceAdds
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.WardShift
import OAI.NumberTheory.Langlands.BookUtil

/-! All vertical directions are silent on Ward. -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Till.League

open Collapse DG Lab

variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type} {U : UFrame I}
    {T : I → Till d} {dim : ℕ} (v : League U T dim) [BookLaw] [Price.InitialAPI]

include v

private lemma adds : Mark.Adds (arrow U T) := by
  have b := v.crew.stock.inPrint
  refine Mark.Trace.adds ?_ b.valid v.lift (v.valid.mono fun _ q => q.law.add)
  let := b.valid.pre_stable
  exact ⟨this,(hall U T).bup.q.exact,fun x j => b.valid.verdier.isZero_iff.mpr (b.thin x j)⟩

lemma silent (f : Mark.Free (merger U T) (arrow U T d.desk.top)) (e) :
    f.wing.P.Silent (d.desk.v e) :=
  fun X => v.adds.diff_zero (d.desk.dom_top e) X.property v.crew.stock.inPrint.bench
    (v.moves (v.lift e))

end OAI.NumberTheory.Langlands.LatticeModifications.Till.League
