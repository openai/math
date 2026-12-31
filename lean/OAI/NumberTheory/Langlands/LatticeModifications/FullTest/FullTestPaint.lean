module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Arsenal
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan

/-!
# The full tester and bonus Roll
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T)

def free (_ : I → Tokens) : Prop := True

section
variable (π : (I → Tokens) → Prop)

abbrev stock : Stock P.M := ⟨P.bill.edict.toWharf, P.v, π⟩

def roll : Roll P.seed (stock P π).Packet P.heart.C where
  live i p := P.bill.edict.head.Live (P.bill.plate (P.key i) p.val).tag
  obj i p := P.bill.reader.obj (P.bill.plate (P.key i) p.val)
  map i {_ _} f := P.bill.reader.map _ _
    (((stock P π).book.rep f).wl (P.bill.context (P.key i)).sheet.box)
  stroke {i j} e p := P.bill.reader.map _ _
    (P.bill.stampMX (i := P.key i) (j := P.key j) e.shoot.mx p.val)

abbrev studio : Studio P.F := ⟨(stock P π).test, P.heart, P.seed, roll P π⟩
end
abbrev small : Studio P.F := ⟨P.bill.test, P.heart, P.seed, P.roll⟩

abbrev Axis (R : Studio P.F) (s : ℕ → ℕ) :=
  R.test.Pencil (P.F.degrees s) (P.F.window P.F)

structure Pair (s : ℕ → ℕ) (π : (I → Tokens) → Prop) : Prop where
  valid : (studio P π).Valid P.F.cone (P.F.light s)
  validSmall : (small P).Valid P.F.cone (P.F.light s)
  shared : ∃ (l : Axis P (small P) s) (r : Axis P (studio P π) s),
    (small P).High l ∧ (studio P π).High r ∧
    Nonempty (((small P).film l).Match ((studio P π).film r)) ∧
    Nonempty (((studio P π).film r).Match ((small P).film l))

class PaintLaw : Prop where
  freeArsenal {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) :
    (stock P free).Arsenal s
  armed {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) {π}
    (a : (stock P π).Arsenal s) :
    Pair P s π

theorem PaintLaw.pair [PaintLaw] {p s d} (h : P.x.Age P.U p s d P.F P.m) :
    Pair P s free :=
  PaintLaw.armed P h (PaintLaw.freeArsenal P h)

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
