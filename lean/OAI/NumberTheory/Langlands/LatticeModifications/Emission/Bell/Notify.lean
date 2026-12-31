module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fringe
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AlbumLoan
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Checkout
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBase

/-!
# Widening evidence from album and bell
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open PIT _root_.CategoryTheory _root_.Filter Supply Lab

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {c : Seal.Mode}
variable [DayLaw] [SealLaw] [BookLaw] [AlbumLaw]

theorem Bell.tells (d : Bell K c) : Tells K c where
  incl g a b :=
    checkIncl (a.admission c) (b.admission c)
      (g.sale a.src b.src c).includes (g.sale a.tgt b.tgt c).includes
  emit g a b :=
    d.checkEmit a b (g.sale a.src b.src c).includes (g.sale a.tgt b.tgt c).includes
      (.of_forall fun _ => .refl _) (.of_forall fun _ => .refl _)
  scan {I S U x L W H Z π p s F G m} g a b := by
    let j := (g.sale a.full b.full c).includes
    apply Wardrobe.check_across (Wardrobe.same x) c a b (.id _) j
    · exact ⟨eqToIso ((x.stage U).cast_eq c j)⟩
    filter_upwards [a.rows,b.rows] with i r s
    let k := (g.sale r s c).includes
    exact ⟨k,⟨eqToIso (((x.pull (π.piece i)).stage (Z i)).cast_eq c k)⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
