module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.KernelDiff
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.KernelDiffProof
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.ContactSumClosure

/-!
# Closure for KernelDiffAPI
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

theorem KernelDiffAPI.proved : KernelDiffAPI := by
  have := PNT.pDiffLaws
  have := localContactSum
  exact kernelDiffAPI

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
