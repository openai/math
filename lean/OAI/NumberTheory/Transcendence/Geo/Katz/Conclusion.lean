module

public import OAI.NumberTheory.Transcendence.Geo.Katz.GAGA
import OAI.NumberTheory.Transcendence.Geo.Log.Admissible

/-!
# Disk theorem: concluding assembly
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

lemma Katz.Disk.compliant (D : Disk) : D.Compliant := by
  constructor
  · intro j
    have := D.total_sft j
    have := D.h j
    have := QuasiCompact.compactSpace_of_compactSpace (D.π j)
    exact (D.adm j).bounded
  · intro j i
    have := D.total_sft j
    have := D.h j
    have := LocallyOfFiniteType.isLocallyNoetherian (D.π j)
    exact (D.adm j).piece_fp i

theorem LogFam.DiskTheorem.assemblyStep [Betti.AnRegular] [QC.GAGA] :
    LogFam.DiskTheorem :=
  Katz.Disk.theorem_of_compliant Katz.Disk.compliant

end OAI.NumberTheory.Transcendence
