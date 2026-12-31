module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Panel
public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.Amp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift

/-!
# Raw thermal panel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith EN

variable {R : Arith} [R.Coherent] [HaveSys] {N : Sky finiteKit R} (G : GLift N)
variable {S : OpenSubgroup (AbsGal ℚ)}
  {ι : Type} [Fintype ι] {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

/-- Thermal panel of marker tests on the generic lift. Use positive temperature.
(Theater process uses a dual; that's a separate operation.) -/
def raw (mark : S → Marker ι L) (B M : ℕ) : Panel R S where
  E := (G.row 1 (Lab.ofFinite (Fin M → ι → Word L B))).bdl
  raw g := (G.flag 1 (((mark g).tag B).amp N.gen M 1)).toScore

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
