module
public import OAI.Yamabe.Manifolds.Alternating.Forms

namespace OAI

public section
noncomputable section
namespace Yamabe.Surgery

open Manifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def productArea (a : Alternating E ℝ 2) (b : Alternating F ℝ 2) : Alternating (E × F) ℝ 2 :=
  a.pull (ContinuousLinearMap.fst ℝ E F) + b.pull (ContinuousLinearMap.snd ℝ E F)

@[expose] def areaVolume (a : Alternating E ℝ 2) : Alternating E ℝ 4 :=
  (1/2 : ℝ) • a.scalarWedge a

theorem productArea_apply (a : Alternating E ℝ 2) (b : Alternating F ℝ 2) (v : Fin 2 → E × F) :
    productArea a b v = a (fun i => (v i).1) + b (fun i => (v i).2) := rfl

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem productArea_pull (a : Alternating E ℝ 2) (b : Alternating F ℝ 2)
    (L : G →L[ℝ] E) (M : H →L[ℝ] F) :
    (productArea a b).pull (L.prodMap M) = productArea (a.pull L) (b.pull M) := by
  ext; rfl

theorem productArea_pull_prod (a : Alternating E ℝ 2) (b : Alternating F ℝ 2)
    (L : G →L[ℝ] E) (M : G →L[ℝ] F) :
    (productArea a b).pull (L.prod M) = a.pull L + b.pull M := by
  ext; rfl

theorem productArea_pull_swap (a : Alternating E ℝ 2) (b : Alternating F ℝ 2) :
    (productArea a b).pull (ContinuousLinearEquiv.prodComm ℝ F E).toContinuousLinearMap =
      productArea b a := by
  ext v
  exact add_comm (a (fun i => (v i).2)) (b (fun i => (v i).1))

end Yamabe.Surgery

end

end

end OAI
