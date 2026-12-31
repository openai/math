module

public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.LieTheory.Langlands.Lie
public import OAI.NumberTheory.Langlands.ParabolicTop

import OAI.NumberTheory.Langlands.LieInstance

/-! # Matrix Lie instances for subgroups of GL -/

public section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

attribute [local instance] isClosed_parabolic isClosed_lower isClosed_unipotent
  isClosed_lowerUnipotent

instance : IsMatrixLie (s.parabolic K) := by infer_instance
instance : IsMatrixLie (s.lower K) := by infer_instance
instance : IsMatrixLie (s.unipotent K) := by infer_instance
instance : IsMatrixLie (s.lowerUnipotent K) := by infer_instance

end Blocks

namespace MGL

attribute [local instance] isClosed_maxK isClosed_mirab

instance : IsMatrixLie (maxK n K) := by infer_instance
instance : IsMatrixLie (mirab n K) := by infer_instance

end MGL

end OAI.NumberTheory.Langlands
