module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Credit

/-!
# Activation of the complementary cheapness law
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG Lab Wall XP AG AG.Space _root_.Filter

theorem thriftLaw : ThriftLaw := by
  constructor
  intro R S σ _ A d m c U reg u deg tr ar dv hom
  let y := (orthant σ).unit
  have hy : ∀ i, 0 < y i := (orthant σ).unit_pos
  have ny : y ≠ 0 := fun h => (hy (dv.nonempty.some)).ne (congrFun h _).symm
  obtain ⟨b,pos,backs,bounds⟩ := (dv.small m.aperture u hy).exists
  exact ⟨_,b,fun n g priced valid star =>
    (tr n).cheap_of_star g valid.active (fun _ => ar.width g.X) priced valid.eligible.sound valid.sum star hom (fun i => (hy i).le) ny pos backs bounds⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
