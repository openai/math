module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Page
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.ChartBuild
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Bind
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Parasol
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ordinary
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CrystallineClosure

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

/-- Such charts always exist. -/
lemma SetFlat.exists (S : Shape R) : Nonempty (SetFlat S) := by
  open scoped LatticeModifications.Concrete in
    exact stock (S.atlas_affine _)

/-- The Scan definition agrees with assigning finitely many sections
on the chart with the overlap condition: restriction is injective
and its image is precisely those assignments. -/
lemma SetFlat.book (b : SetFlat S) (D : Setting R) (h : r.Valid) : b.Book D r := by
  have := h.chart.fpqcSheaf
  have a := spots_affine (S.atlas_affine r.level)
  exact b.bind (spots_of_diag a h.rainDiag) a

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
