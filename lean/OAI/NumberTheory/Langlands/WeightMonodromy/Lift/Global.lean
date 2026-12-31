module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.FrameSource
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.GlobalLift.GlobalAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Local
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.MatrixCanLift.Uniform
import OAI.NumberTheory.Langlands.RatLocalization
import OAI.NumberTheory.Langlands.FRep.ResBasic

/-!
# Global interpolation

Derive the global interface from local input packages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands

open FF

variable [Theory] [WittData] [Theta] [TLaws] [Divisors] [ScalarTheory] [PeriodRings]

theorem globalLift_of_frames (src : FrameSource)
    (input : ∀ p [Fact p.Prime], LocalInput p) : GlobalLift := by
  constructor
  intro p _ ι _ _ M hg he
  obtain ⟨i, hi⟩ := FRep.exists_rat_localization p
  obtain ⟨hd, ht⟩ := hi M.barRep
  let R : ZpMatRep p (Gp p) ι := M.comp i.galMap.toMonoidHom
  have frame : ∃ w > 0, Nonempty (Frame R.qp w) := by
    refine src R (hg.isContinuous.galRes i) (hd hg) (fun τ j hj => ?_)
    exact he _ j ((ht τ) ▸ hj)
  obtain ⟨w, hw, ⟨b⟩⟩ := frame
  let := input p
  obtain ⟨c, hc, h⟩ := via_frame R b hw.ne'
  change MatrixCanLift (fun g : inertia p => M (i.galMap g)) w c at h
  exact ⟨w, hw, c, hc, fun _ => h.uniform (Subsingleton.elim _ _)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
