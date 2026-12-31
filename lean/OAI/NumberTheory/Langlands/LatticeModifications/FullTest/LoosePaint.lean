module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Inclusion
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Gild
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestPaint

/-!
# The wider tester on the same seeds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Emission _root_.CategoryTheory DG

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T)

section
variable (π : (I → Tokens) → Prop)

def rollL : Roll P.seed (stock P π).PacketL P.heart.C where
  live i p := P.bill.edict.head.Live (P.bill.plate (P.key i) p.val).tag ∧
    YearNN P.U (P.bill.plate (P.key i) p.val).box
  obj i p := P.bill.reader.obj (P.bill.plate (P.key i) p.val)
  map i {_ _} f := P.bill.reader.map _ _
    (((stock P π).bookL.rep f).wl (P.bill.context (P.key i)).sheet.box)
  stroke {i j} e p := P.bill.reader.map _ _
    (P.bill.stampMX (i := P.key i) (j := P.key j) e.shoot.mx p.val)

abbrev studioL : Studio P.F := ⟨(stock P π).testL, P.heart, P.seed, rollL P π⟩

def BeatenL (a b : (stock P π).PacketL) :=
  a.val.tag.width = b.val.tag.width ∧
  ∃ f : a ⟶ b, IsIso ((stock P π).testL.gen.map f) ∧
    ∃ g, (stock P π).bookL.Go false a.val b.val g ∧
      f = (stock P π).bookL.arrow a b g ∧ Foil P.U g ∧
      ∀ i, (rollL P π).live i a →
        let t := (P.bill.context (P.key i)).sheet
        Foil P.U (g.wl t.box) ∧
        (rollL P π).map i f = P.bill.reader.map _ _ (g.wl t.box) ∧
        IsIso ((rollL P π).map i f)

end

structure PairL (s : ℕ → ℕ) (π : (I → Tokens) → Prop) : Prop where
  valid : (studioL P π).Valid P.F.cone (P.F.light s)
  validSmall : (small P).Valid P.F.cone (P.F.light s)
  shared : ∃ (l : Axis P (small P) s) (r : Axis P (studioL P π) s),
    (small P).High l ∧ (studioL P π).High r ∧
    Nonempty (((small P).film l).Match ((studioL P π).film r)) ∧
    Nonempty (((studioL P π).film r).Match ((small P).film l))
  glint (i x) (h : (rollL P π).live i x) :
    GlintL (stock P π).s (P.bill.context (P.key i)).stamp.mark
      (P.bill.plate (P.key i) x.val)
  fit (i x) (h : (rollL P π).live i x) :
    (P.U.ranked _).ok (P.v.obj (P.bill.plate (P.key i) x.val).box)
  restrict : (rollL P π).via (stock P π).inclusion.f = roll P π
  comparison :
    let S := stock P π
    ∃ F : Enh S.test.T S.testL.T,
      F.h.IsEquivalence ∧
      F.comp S.test.q = S.testL.q.comp (cpx.map S.inclusion.f).enh
  pad (x : (stock P π).PacketL) :
    ∃ y, BeatenL P π x (Stock.wider y)

class PaintLawL : Prop where
  armed {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) {π}
    (a : (stock P π).Arsenal s) :
    PairL P s π

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
