module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.Determinant
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Assembly: use Deligne splitting for generation by the Hodge cocharacter
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups

lemma MHS.splittingFacts {n : Type} [DecidableEq n] [Fintype n] (M : MHS n) :
    M.SplittingFacts :=
  ⟨M.action_spec, M.iSup_piece, M.conjSub_piece_le⟩

theorem assemblyStepRatGenMHS : RatGenMHS where
  eq M := M.splittingFacts.mt_eq

theorem assemblyStepRegularMu : RegularMu where
  regular := MHS.regular_mu

theorem assemblyStepHodgeSumMHS : HodgeSumMHS where
  exhausts hx := hx.exhausts
  defined hx := hx.defined_FdR

end OAI.NumberTheory.Transcendence.Groups
