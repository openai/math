module
public import OAI.Yamabe.Manifolds.SmoothGroupHom.CoveringHom
public import OAI.Yamabe.Monopole.SpinGauge

namespace OAI

public section
namespace Yamabe.Monopole

namespace Spin4

theorem rot_isCover : rot.IsCover :=
  ⟨surjective_rot, pick, sa_pick, eventually_pick_rot, .of_forall rot_pick⟩

end Spin4

theorem SpinGaugeGroup.proj_isCover : SpinGaugeGroup.proj.IsCover :=
  .of_smoothCover SpinGaugeGroup.proj_smoothCover

end Yamabe.Monopole

end

end OAI
