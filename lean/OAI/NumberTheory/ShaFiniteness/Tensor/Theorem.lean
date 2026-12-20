module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface
import OAI.NumberTheory.ShaFiniteness.Tensor.Select
import OAI.NumberTheory.ShaFiniteness.Tensor.Homogenize

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

instance tensorization : Tensorization where
  tensorize space := (Tensor.select space).tensorize

end OAI.NumberTheory.ShaFiniteness
