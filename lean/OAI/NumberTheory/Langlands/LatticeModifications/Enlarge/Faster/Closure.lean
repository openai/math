module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Faster.API
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Calibration.FlashAPI.FlashClosure
import OAI.NumberTheory.Langlands.Calibration.LocalClosure
import OAI.NumberTheory.Langlands.Price.DeformationClosure

/-! # Closure: faster system credentials -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Faster
open DG

public theorem provision {A M N : Ac.{0}}
    [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [Tensor M] [Abel M] [Measured M]
    [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    {S : Store} {W : Stock A S} [Db.Law]
    {i : TFun N M} {d : TFun M A}
    (h : Eligible W i d) (scale : W.F.Scales 1) (surj : W.F.EssSurj) :
    Service W i d := by
  have := Price.deformation_closed
  have := Calibration.FlashAPI.proved h.joint
  have := Calibration.local_closed h.joint
  intro ι U J j L m r z s k P
  exact interim h scale surj P

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Faster
