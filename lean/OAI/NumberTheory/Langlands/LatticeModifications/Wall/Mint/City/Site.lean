module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Pixel

/-! # Notation and moves between cells -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  (C : City S σ T)

abbrev Site := C.battalion.I

abbrev Road (i j : C.Site) := C.battalion.Move i j

variable {C}

namespace Site

variable (i : C.Site)

abbrev age : A := i.1

abbrev Q := C.battalion.q i
abbrev X := T.obj i.age
abbrev w : Window i.X i.Q := C.win i.2

abbrev view := i.w.view

/-- Node restricted to a given pixel -/
abbrev spot (z : i.Q.Pixel) := i.view.restrict z.inc

abbrev near (z : i.Q.Pixel) : (i.spot z).Map i.view := i.view.fromRestrict _
abbrev far (z : i.Q.Pixel) := (i.near z).trans i.w.gaze

lemma healthy [C.Flourishes] : i.Q.Healthy := C.battalion.healthy _

end Site

namespace Road

variable [C.Flourishes] {i j : C.Site} (f : C.Road i j)

include f in
lemma le : i.age ≤ j.age := Move.le f

def step : j.X.Map i.X := T.step f.le

lemma along : i.w.Along j.w f.step f.ref := Move.along f

end Road

variable [C.Flourishes] (i : C.Site)
open Filter


lemma Site.advance (a : A) : ∃ j : C.Site, Nonempty (C.Road i j) ∧ a ≤ j.age :=
  let ⟨b,h,j,f⟩ := Flourishes.advance i.2 a
  ⟨⟨b,j⟩,f,h⟩

include i in
lemma Site.directed : IsDirectedOrder A :=
  ⟨fun a b =>
    let ⟨j,_,h⟩ := i.advance a
    let ⟨_,⟨f⟩,g⟩ := j.advance b
    ⟨_,h.trans f.le,g⟩⟩

lemma Site.high {p : A → Prop} (h : ∀ᶠ a in atTop, p a) :
    ∃ j : C.Site, Nonempty (C.Road i j) ∧ p j.age := by
  let := i.directed
  have : Nonempty A := ⟨i.age⟩
  obtain ⟨a,h⟩ := eventually_atTop.mp h
  obtain ⟨j,f,g⟩ := i.advance a
  exact ⟨j,f,h _ g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
