module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.TransferBridge
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Warm
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.HeatStepProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Binder.BinderUnit
import OAI.ArithmeticGeometry.Langlands.CutRepClosure

/-!
# The transfer bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

universe u

theorem transferBridge : TransferBridge.{u} := by
  have := cutRepAPI
  have := Loom.stepAPI_of
  intro r X b Key R K g p hs hj hg st furnace hp
  let F : b.Fleet := ⟨X, Key, R, K, hs, hj⟩
  change g.Star F.R F.K at st
  refine ⟨st.steady hg p.h, fun m => st.herm hg p hp m ?_, st.finish hg p hp⟩
  intro D hD
  obtain ⟨i, hi⟩ := (Jump.mag_top.eventually
    ((furnace _).right D hD _ (hp.streak.focus b.W₁))).exists
  refine ⟨i, ?_, hi _, fun x => ?_, fun x => ?_⟩
  · intro x
    exact (furnace _).left _ _ D hD _ _ _ (hp.streak.emission _ x)
  · exact Binder.matSoft _ (hp.streak.emission _ x).soft
  · exact Binder.matSoft _ (hp.streak.broad _ x)

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
