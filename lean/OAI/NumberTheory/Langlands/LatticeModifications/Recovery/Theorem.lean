module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Law
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Collect
public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Climb
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Till.League.Silent
import OAI.NumberTheory.Langlands.LatticeModifications.Costs.Vertical

/-! Revival law proof -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery

open _root_.CategoryTheory DG Lab _root_.Filter Wall

private def hush {ι : Type} [Finite ι] {L : Lab ι} {C : TriCat}
    (P : L.Chart C) : Submodule ℂ (ι → ℂ) where
  carrier := {v | P.Quiet v}
  zero_mem' := P.quiet_zero
  add_mem' := Chart.Quiet.add
  smul_mem' r _ h := Chart.Quiet.smul h r


variable [BookLaw] [Price.InitialAPI]

lemma Bundle.Intact.nest {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} {b : Bundle U Q}
    {f : (A.sec m).C ⟶ b.mixFlat.C} {d}
    (h : b.Intact f d) : ∃ p, b.Nest p := by
  have v := h.league
  have free := v.free (v.lift _) (h.flush.mono fun _ a => a.scalar)
  have t := v.crew.stock.inPrint
  refine Bundle.nest_of_quiet h.healthy free t.bench ?_ (fun _ hz =>
    free.complete hz (t.complete hz))
  intro _ vert
  exact Q.costs.depth_span (hush free.wing.P) (v.silent free) vert

theorem revivalLaw [SealLaw] : RevivalLaw := by
  constructor
  intro σ _ I R S Q A m U b f d h
  obtain ⟨_,n⟩ := h.toIntact.nest
  exact n.revive h

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery
