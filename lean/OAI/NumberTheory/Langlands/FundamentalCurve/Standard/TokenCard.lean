module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Band
public import OAI.NumberTheory.Langlands.FundamentalCurve.Lyric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Overlay.Leveling
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FlowLabel

/-!
# A diagram label for the standard span
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shape Sites CategoryTheory

/-- Central time flow in the span. -/
def Shape.flow : Pseudo.Flow Timed Time where
  time i := times.loop i.obj
  central _ _ := Groups.Arr.ext rfl (mul_comm (G := Time) _ _)

namespace Canvas
variable {k : Type} [Field k] (C : Canvas k)

abbrev bands : Record.System.Groups (fun i : Timed => C.Band i.obj) where
  send f := C.send f.base.ok
  id _ := C.send_id _
  comp {i _ _} f g x := by
    obtain ⟨_,rfl⟩ := C.onto i.obj x
    simp

/-- Cocycles for the span band. `L.label` is a label of the entire span
(including coherence for the time lift); see also `L.stable`. -/
abbrev Card := C.span.Lyric C.bands

variable {C}

theorem Card.forward (L : C.Card) {i j : Timed} (f : i ⟶ j) :
    L.label.forward f = C.send f.base.ok := rfl

theorem Card.stable (L : C.Card) : L.label.Stable Shape.flow :=
  fun _ _ => C.send_id _

/-- On bare nodes the labelling agrees with the canonical discrete tagging. -/
structure Card.Tags (L : C.Card) : Prop where
  trans {i : Timed} (h : ok i.obj .left) {X Y : (C.span.obj i).Test} (u : X ⟶ Y) (x) :
    (L.label.T i).trans u x = (C.pi i.obj (toK C.K i.obj ((C.deck i).deck.tag u)))⁻¹
  gauge {i j : Timed} (h : ok j.obj .left) (f : i ⟶ j) (X x) :
    (L.label.gauge f).val X x = 1

namespace Phases

variable (a : C.Phases)

/-- The phase cocycle descends. -/
def card : C.Card where
  val u := a.chords.total (Record.transport ..) (Overlay.send C.deck u)
  id X x := by erw [Overlay.send_id]; exact (a.chords.lyric _).id _ _
  comp {X Y Z} u v x := by
    erw [Overlay.send_comp]
    refine ((a.chords.lyric _).comp _ _ _).trans (congrArg (_ * ·) ?_)
    erw [locMap_map (Overlay.unroll C.deck)]
    rfl

theorem trans_formula {i : Timed} {X Y : (C.span.obj i).Test} (u : X ⟶ Y) (x) :
    (a.card.label.T i).trans u x =
      a.chords.total (Record.transport ..) ((C.deck i).send u) x := by
  erw [← Overlay.send_incl C.deck]
  rfl

theorem trans_incl (i : Timed) {X Y : (C.sheet.obj ⟨i⟩).Test} (u : X ⟶ Y) (x) :
    (a.card.label.T i).trans ((C.deck i).deck.incl.map u) x =
      (a.chords.chord ⟨i⟩).law.trans u x := by
  rw [trans_formula, Overlay.DeckAt.incl]
  exact Pseudo.Label.lab_incl (a.chords.label _) u x

theorem at_tag {i j} (h : ok j .left) (f : C.Arrow i j) (p y) :
    a.chords.val f p y = C.pi j (toK C.K j f.tag) := by
  cases i <;> cases j <;>
    first | exact False.elim h | exact False.elim f.base.base.ok | rfl

theorem upstairs_plain {X Y : C.sheet.total.Test} (h : ok Y.data.idx.obj.obj .left)
    (u : X ⟶ Y) (x) :
    a.chords.total (Record.transport ..) u x =
      (C.pi Y.data.idx.obj.obj (toK C.K Y.data.idx.obj.obj (u.idx.tag)))⁻¹ := by
  refine a.chords.total_const (X := X) (Y := Y) _ u x ?_ _ (a.at_tag h u.idx)
  intro p y
  refine (a.at_tag h (𝟙 _) p y).trans ?_
  change C.pi Y.data.idx.obj.obj ((toK C.K Y.data.idx.obj.obj) 1) = _
  rw [map_one,map_one]

theorem trans_plain {i : Timed} (h : ok i.obj .left)
    {X Y : (C.span.obj i).Test} (u : X ⟶ Y) (x) :
    (a.card.label.T i).trans u x =
      (C.pi i.obj (toK C.K i.obj ((C.deck i).deck.tag u)))⁻¹ := by
  rw [trans_formula]
  refine (a.upstairs_plain h ((C.deck i).send u) x).trans ?_
  rw [← (C.deck i).tagged u]
  rfl

theorem trans_right {S : Cof} {X Y : (C.sheet.obj (index _ (.right S))).Test}
    (u : X ⟶ Y) (x) :
    (a.card.label.T ⟨.right S⟩).trans u x =
      (a.chords.chord (index _ (.right S))).law.trans u x :=
  a.trans_incl _ u x

theorem gauge_plain {i j : Timed} (h : ok j.obj .left) (f : i ⟶ j) (X x) :
    (a.card.label.gauge f).val X x = 1 := by
  have e := a.card.label_lab (C.span.shift f X) x
  rw [Pseudo.Label.lab_shift] at e
  rw [← inv_eq_one, e]
  change a.chords.total (Record.transport ..) (Overlay.send C.deck (C.span.shift f X)) x = _
  erw [Overlay.send_shift]
  refine (a.upstairs_plain h (Overlay.shift C.deck f X) x).trans ?_
  change (C.pi j.obj (toK C.K j.obj 1))⁻¹ = _
  rw [map_one,map_one,inv_one]

theorem tags : a.card.Tags := ⟨a.trans_plain, a.gauge_plain⟩

end Phases
end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
