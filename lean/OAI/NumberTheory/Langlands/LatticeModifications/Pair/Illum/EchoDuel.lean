module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Echo
public import OAI.NumberTheory.Langlands.Occam
import OAI.NumberTheory.Langlands.Stock.Step.TightStep
import OAI.NumberTheory.Langlands.Stock.Step.StepInert

/-!
# Step duel and latch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


variable [Serre.Available.{0}]

lemma echoLatch (e : Echo U f.W) (hi : f.W.Inert) : Latch e.d :=
  (e.step.inert (fun _ => hi)).latch

lemma echoDuel (e : Echo U f.W) : Duel (stepBank U (fun _ => f.H)) e.A := by
  have := e.lengths
  refine (stepBank.padded ..).duel ?_ e.scales.exact e.scales.faithful_one
  have t : e.stock.Tight (TFun.id _) := by
    apply e.step.tight (fun _ => f.t) (fun _ => f.tight)
    intro y r h
    let p := U.ranked (fun _ => f.H)
    have ok : p.ok (fun i => f.t (y i)) :=
      ⟨r,.of_forall fun i =>
        ((f.scale.len_eq _).symm.trans ((f.W.len_eq _).trans (h i))).le⟩
    exact ⟨p.obj _ ok, rfl⟩
  exact t.releases e.scales

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
