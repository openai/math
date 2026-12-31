module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread

/-! # Thread isomorphisms -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {I : Type}

def Bench.Thread.iso {U : UFrame I} {B : I → Bench}
    (x y : Bench.thread U B) (e : ∀ i, IsoA (x.1 i) (y.1 i)) :
    IsoA x y where
  hom := U.spoolMor _ _ _ (fun i => (e i).hom)
  inv := U.spoolMor _ _ _ (fun i => (e i).inv)
  hom_inv := U.spool_ext _ fun i => (e i).hom_inv
  inv_hom := U.spool_ext _ fun i => (e i).inv_hom

end OAI.NumberTheory.Langlands.LatticeModifications
