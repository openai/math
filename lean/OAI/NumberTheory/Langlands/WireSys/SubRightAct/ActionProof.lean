module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActionDiagonal
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActionStep
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate

/-!
# Height representation API via two-pencil test
-/

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith ED TimeGroup

public theorem apiHeight [Division] [Division.Laws] [PencilExtension.{0}]
    [Mix.KernelAPI] [Mix.ExactKernelAPI]
    [Resolutions] [BasedLifts] [BasedUniqueAPI] [BasedTestAPI] :
    _root_.OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI := by
  apply toAPI
  intro R _ s c G _ _ D h
  have := h.coherent
  have v := D.sub.horiz_valid c h.form
  have a := h.scales.translate v
  refine ⟨h, v, a.lifts, a.affine, a.rank, h.diagonal ?_⟩
  intro z
  exact
    { src := D.sub.scalar_valid h.scalar c
      tgt := D.sub.scalar_valid h.scalar c
      preserves := (D.translate c z).target_preserves (fun _ => (D.translate c z).mapUnit_base _)
      rank := fun X => a.rank z ((D.sub.horiz c).R.gen X)
      degree := fun X => by
        simpa only [zero_mul, add_zero] using! a.affine z ((D.sub.horiz c).R.obj X)
      pos := scale_pos z }

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
