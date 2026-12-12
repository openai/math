module

public import OAI.NumberTheory.Transcendence.Groups.Root.Defs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate

/-!
# Generation hypothesis for the lattice constructions

Applies uniformly to every mixed Hodge structure and systems in
the framework of paper 1.
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups

variable {n : Type} [DecidableEq n] [Fintype n]

lemma MHS.generates (M : MHS n) : Root.Generates M.mt M.mu where
  cochar := ⟨M.regular_mu, map_mul _, fun t => M.action_mem_mt (t,1)⟩
  eq := by
    have h : M.SplittingFacts :=
      ⟨M.action_spec,M.iSup_piece,M.conjSub_piece_le⟩
    exact h.mt_eq.symm

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {X : RSys K I n} {h : HT → I}

lemma RSys.IsMHS.generates (hX : X.IsMHS h) :
    Root.Generates (X.mt h) (fun t => X.T (h (t,1))) := by
  obtain ⟨M,hm⟩ := hX
  simpa only [hm.mt_eq, hm.act, ← MHS.mu_apply] using M.generates

end OAI.NumberTheory.Transcendence.Groups
