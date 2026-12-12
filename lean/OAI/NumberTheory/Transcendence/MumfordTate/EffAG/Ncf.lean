module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Diagram
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Gm
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Line
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkBeacon

/-!
# Data for a measuring line

Use `C : NcfLine J ι R`, `[NcfFrame C]`, `ncfData C`. Frames are provided
on all the spaces in play (`C.total.obj j` for the total spaces).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence

variable {J ι : Type} [SmallCategory J] [Fintype ι]
variable {R A : Type} [CommRing R] [CommRing A]

namespace MumfordTate.M

/-- Base curve of a measuring line. -/
@[implicit_reducible]
def LineGeometry.curve (L : LineGeometry R) : SchFT R :=
  ⟨L.S, L.s⟩

def LineGeometry.chartHom (L : LineGeometry R) (c : MeasuringChart L.s L.D) : A1 R ⟶ L.curve :=
  ⟨c.inc, c.over⟩

namespace NcfLine

variable (C : NcfLine J ι R)

/-- Total spaces, as schemes over the base ring. -/
@[implicit_reducible]
def total : J ⥤ SchFT R where
  obj j := (C.F.obj j).post C.s
  map f := SFT.Hom.post (C.F.map f) C.s
  map_id j := by rw [C.F.map_id]; rfl
  map_comp f g := by rw [C.F.map_comp]; rfl

def toCurve (j : J) : C.total.obj j ⟶ C.curve :=
  ⟨(C.F.obj j).π, rfl⟩

end NcfLine

end MumfordTate.M

namespace Effective
open MumfordTate.M

/-- Frames of the base and total spaces. -/
class NcfFrame (C : NcfLine J ι R) where
  [curve : AGFrame C.curve]
  [total : ∀ j, AGFrame (C.total.obj j)]

attribute [implicit_reducible, instance] NcfFrame.curve NcfFrame.total

/-- Displayed measuring line. -/
structure DNcfLine (J ι : Type) [SmallCategory J] [Fintype ι] (R : Type) [CommRing R] where
  obj : NcfLine J ι R
  [frame : NcfFrame obj]

attribute [instance] DNcfLine.frame

instance : Coe (DNcfLine J ι R) (NcfLine J ι R) := ⟨DNcfLine.obj⟩

section
variable [ERep R]

/-- Data of one of the charts. -/
instance (L : LineGeometry R) [AGFrame L.curve] : ERep (MeasuringChart L.s L.D) :=
  ⟨fun c => getE c.d ∧ₑ getE (L.chartHom c)⟩

/-- Data of the measuring line base. -/
def lineGeometryData (L : LineGeometry R) [AGFrame L.curve] : ETask :=
  schemeData L.curve ∧ₑ
  idealData L.curve L.D ∧ₑ
  getE L.aff ∧ₑ getE L.inv

variable [ERep J] [∀ i j : J, ERep (i ⟶ j)] [ERep ι]

def ncfData (C : NcfLine J ι R) [NcfFrame C] : ETask :=
  lineGeometryData C.toLineGeometry ∧ₑ
  diagramData C.total ∧ₑ
  getE C.toCurve ∧ₑ
  getE C.m ∧ₑ
  INPUT j i, idealData (C.total.obj j) (C.V j i)

instance : ERep (DNcfLine J ι R) := ⟨fun C => ncfData C.obj⟩

end

namespace AGFrame

/-- Restrict a scheme over B to a point of B. -/
@[implicit_reducible] def restrict {X B : SchFT R} [AGFrame X] (f : X ⟶ B)
    (u : Sp A ⟶ B.X) {Y : SchFT A} (g : Y.X ⟶ X.X)
    (h : IsPullback g Y.π f.hom u) :
    AGFrame Y where
  arity := arity X
  names _ _ _ a y := names a (g.pt y)
  unique := by
    intro _ _ _ a y z he hy hz
    have hp : g.pt y = g.pt z := by
      refine AGFrame.unique ?_ hy hz
      rw [← f.over, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp,
        ← Category.assoc, h.w, Category.assoc]
      simp only [Scheme.pt.pt_comp, he]
    exact Scheme.pt.ext (h.hom_ext (congrArg Scheme.pt.hom hp) (congrArg Scheme.pt.hom he))
  exists_name _ _ _ y := AGFrame.exists_name (g.pt y)
  definable _ _ _ y := by
    simp only [Scheme.pt.pt_map]
    exact AGFrame.definable _

end AGFrame

section
variable (C : NcfLine J ι R) [NcfFrame C] (u : Sp A ⟶ C.S) (j : J)

instance frameNcfBaseChange : AGFrame ((C.F.obj j).baseChange u) :=
  AGFrame.restrict (C.toCurve j) u _ ((C.F.obj j).cart u).pb

instance : AGFrame ((SFT.baseChangeFunctor u).obj (C.F.obj j)) :=
  frameNcfBaseChange C u j

open AGFrame

lemma names_ncfBaseChange {B : Type} [CommRing B] [IsLocalRing B]
    (a) (x : ((C.F.obj j).baseChange u).X.pt B) :
    names a x ↔ names (X := C.total.obj j) a (((C.F.obj j).cart u).hom.pt x) :=
  Iff.rfl

end

end Effective

variable {α : Type} {r : ℕ}

namespace MumfordTate.M.Beacon

/-- Complement of a marking face. -/
def openFace {F : Cube α ⥤ SchFT R[X]} (b : Beacon F r) (i : Fin (r+2)) :
    (F.obj Cube.empty).X.Opens :=
  ⟨(b.face i)ᶜ, (b.closed i).isOpen_compl⟩

end MumfordTate.M.Beacon

namespace Effective
open MumfordTate.M

instance (F : Cube α ⥤ SchFT R[X]) [AGFrame (F.obj Cube.empty)] [ERep R] :
    ERep (Beacon F r) := .via Beacon.openFace

end Effective
end OAI.NumberTheory.Transcendence
