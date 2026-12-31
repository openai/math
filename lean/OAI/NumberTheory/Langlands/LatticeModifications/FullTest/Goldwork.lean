module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Gild
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Guys

/-!
# Annual diagonal vacuum connecting varying-width packets to annual-equal-width packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest


open PIT Supply Emission _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

variable (P : Bonus.Port K T)
variable (π : (I → Tokens) → Prop)

/-- Same nominal width, packet arrow inverted in the tester, acting on all live seeds by
diagonal mint arrows (also isomorphisms on the nose in the reading). -/
def Beaten (a b : (stock P π).Packet) :=
  a.val.tag.width = b.val.tag.width ∧
  ∃ f : a ⟶ b, IsIso ((stock P π).test.gen.map f) ∧
    ∃ g, (stock P π).book.Go false a.val b.val g ∧
      f = (stock P π).book.arrow a b g ∧ Foil P.U g ∧
      ∀ i, (roll P π).live i a →
        let t := (P.bill.context (P.key i)).sheet
        Foil P.U (g.wl t.box) ∧
        (roll P π).map i f = P.bill.reader.map _ _ (g.wl t.box) ∧
        IsIso ((roll P π).map i f)

class GoldworkLaw : Prop where
  bridge {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) {π}
    (a : (stock P π).Arsenal s) (x : (stock P π).Packet) :
    ∃ y : Joint P π, ∃ z, Beaten P π x z ∧ Beaten P π y.right z

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
