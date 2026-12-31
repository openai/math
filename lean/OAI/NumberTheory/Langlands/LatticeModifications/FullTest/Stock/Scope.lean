module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Arsenal
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Read
public import OAI.CategoryTheory.Langlands.CatRat

/-!
# Readings on marked contexts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT _root_.CategoryTheory DG

variable {I : Type} {M : Machine I} (S : Stock M)
variable [Serre.Available.{0}]

/-- Reader uses genuine bounded-length inputs on glinting sheets. -/
def Bright : Prop :=
  ∀ {m p}, Glint S.s m p → (S.U.ranked _).ok (S.v.obj p.box)

/-- Left context reader formulas. -/
abbrev image (u : Sheet M.N Idle) (p : S.Packet) :=
  S.reader.obj (u * p.val)

abbrev arrow (u : Sheet M.N Idle) {p q : S.Packet} (f : p ⟶ q) :
    S.image u p ⟶ S.image u q :=
  S.reader.map _ _ ((S.book.rep f).wl u.box)

structure Proper (u : Sheet M.N Idle) (D : S.Packet → Prop) : Prop where
  arrow {p q : S.Packet} (a : D p) (b : D q) {f : MX M p.val.box q.val.box}
      (h : S.book.Go false p.val q.val f) :
    S.arrow u (S.book.arrow p q f) = S.reader.map _ _ (f.wl u.box)
  id (p : S.Packet) (a : D p) :
    S.arrow u (𝟙 p) = 𝟙 _
  add {p q : S.Packet} (a : D p) (b : D q) (f g : p ⟶ q) :
    S.arrow u (f + g) = S.arrow u f + S.arrow u g
  comp {p q r : S.Packet} (a : D p) (b : D q) (c : D r) (f : p ⟶ q) (g : q ⟶ r) :
    S.arrow u (f ≫ g) = S.arrow u f ≫ S.arrow u g

variable {S} in
@[implicit_reducible]
def Proper.reading {u D} (h : S.Proper u D) : S.test.Reading S.reader.heart.C where
  dom := D
  eval := {
    obj p := S.image u p.val
    map f := S.arrow u f
    map_id p := h.id p.val p.ok
    map_comp {p q r} := h.comp p.ok q.ok r.ok }
  add := ⟨fun {p q} f g => h.add p.ok q.ok f g⟩

def spot (x : Context M Idle) (p : S.Packet) : Prop :=
  S.Shown x p.val

/-- Especially tester-side contexts with all inventory allowed. -/
structure Cheap (x : Context M Idle) : Prop extends x.OK S.s where
  preOK : S.OK x.pre
  stampUses : S.Used x.stamp.text
  policy : S.policy x.stamp.text

def Reads (X : S.test.Tw.Obj) (x : Context M Idle) :=
  ∀ h : S.Proper x.sheet (S.spot x), ¬ h.reading.Bad X

/-- After some reserve, cheap homogeneous contexts covering X find X acyclic. -/
def Floats (X : S.test.Tw.Obj) :=
  ∃ A, S.Used A ∧ ∀ x : Context M Idle, S.Cheap x → x.Use S.s A → S.Reads X x

structure Scans : Prop where
  bright : S.Bright
  page (x : Context M Idle) (h : x.OK S.s) : S.Proper x.sheet (S.spot x)
  primitive {m u D} (dom : ∀ p : S.Packet, D p → Glint S.s m (u * p.val))
    {v} (mass : HasMass S.s m u.box v) :
    ∃ h : S.Proper u D, h.reading.Basic

structure Detects : Prop extends S.Scans where
  resolution (X : S.test.Tw.Obj) (h : S.test.null X) :
    ∃ A, S.Used A ∧ S.policy A ∧ ∀ x : Context M Idle,
      x.OK S.s → x.Use S.s A → S.Reads X x
  floats (X : S.test.Tw.Obj) : S.Floats X ↔ S.test.null X

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
