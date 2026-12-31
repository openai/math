module

public import OAI.NumberTheory.Langlands.LatticeModifications.RibZip
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

/-! # Ribs and tapes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

namespace Rib

variable {p q r : Batch M.N}

theorem band_refl : (refl p).band = Tape.id M p := by
  funext i
  exact PktPerm.hom_refl ..

theorem band_symm (d : Rib p q) : d.symm.band = d.rewind := by
  funext i
  exact PktPerm.hom_symm _ _ (d.val i)

theorem band_trans (d : Rib p q) (e : Rib q r) :
    (d.trans e).band = d.band.seq e.band := by
  funext i
  exact PktPerm.hom_trans _ _ (d.val i) (e.val i)

theorem band_wl (d : Rib p q) (r) : (d.wl r).band = d.band.wl r := by
  funext i
  exact PktPerm.hom_wl _ _ (d.val i) _

theorem band_wr (d : Rib p q) (r) : (d.wr r).band = d.band.wr r := by
  funext i
  exact PktPerm.hom_wr _ _ (d.val i) _

end Rib

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
