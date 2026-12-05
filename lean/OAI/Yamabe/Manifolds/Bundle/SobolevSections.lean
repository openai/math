module
public import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding

namespace OAI

public noncomputable section
namespace Yamabe.Manifolds.Bundle
open Yamabe.Sobolev

sobDomain X

variable [CompactSpace X] {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : VectorBundle X E} {W : VectorBundle X F}

abbrev sobolevSumEquiv (hV : V.Regular ⊤) (hW : W.Regular ⊤) (m : ℕ) [HighOrder m] :
    (V.SobolevSections m × W.SobolevSections m) ≃L[ℝ] (V.sum W).SobolevSections m :=
  sobolevSumEquivOf (fun _ => sob_sum_iff hV hW)

theorem sobolevSumEquiv_apply (hV : V.Regular ⊤) (hW : W.Regular ⊤) (m : ℕ) [HighOrder m]
    (u : V.SobolevSections m × W.SobolevSections m) (x : X) :
    sobolevSumEquiv hV hW m u x = (u.1 x, u.2 x) := rfl

end Yamabe.Manifolds.Bundle

end

end OAI
