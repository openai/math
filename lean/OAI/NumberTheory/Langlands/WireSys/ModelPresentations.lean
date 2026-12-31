module

public import OAI.NumberTheory.Langlands.WireSys.Model.Intervals
public import OAI.NumberTheory.Langlands.WireSys.Sample
import OAI.NumberTheory.Langlands.WireSys.PullAttained
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.AttainedTest

/-!
# Model presentations and completeness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {C : Ac.{u}} [Tensor C]

/-- Translation between attainment and the model (all intervals)
version. -/
structure Presentations (T : WireSys C) : Prop where
  model {S : WireSys C} (e : S.Emb T) : Nonempty S.Model
  completeness {S : WireSys C} (e : S.Emb T) (M : S.Model) :
    S.Attained ↔ (ofCategory M.cat).Sequential
  lift {S : WireSys C} (e : S.Emb T) (M : S.Model) (N : T.Model) :
    ∃ s : WireSquare M.wire N.wire, s.cut.comp M.cut = N.cut.comp e
  closure {S : WireSys C} (e : S.Emb T) (M : S.Model) (N : T.Model)
    (s : WireSquare M.wire N.wire) (sq : s.cut.comp M.cut = N.cut.comp e)
    {X} (p : T.pred X) :
    e.range.attain.mem p ↔ M.IntervalApprox N s p

theorem presentations [HasWireRealizations.{u}] [HasWireExtensions.{u}]
    (T : WireSys C) [T.Independent] (h : UniversalTransverse T.mass) : T.Presentations where
  model e := by
    have := e.independent
    infer_instance
  completeness e M := by
    rw [← attained_iff_sequential]
    refine ⟨fun _ => M.intervals_attained (by rwa [funext e.mass_eq]), fun _ => ?_⟩
    have : M.wire.wireSys.Attained :=
      inferInstanceAs (((ofCategory M.cat).pull M.wire).Attained)
    apply M.cut.attained
    rw [M.cut.surjective_iff.mp M.surjective]
    exact Sub.attainClosed_top
  lift e M N := M.liftModel N e
  closure e M N _ sq := M.mem_attain_iff_interval (by rwa [funext e.mass_eq]) N e sq

end OAI.NumberTheory.Langlands.WireSys
