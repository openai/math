module

public import OAI.NumberTheory.Langlands.SlotsStage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient

/-!
# Lifted slots on a horizontal stage

Paper 2, fc:ht:bundle.

On stage `S`, slot system `S.slots l` of an ambient labeled tape.
This is a lift of the ambient slot system `l.slots` for profiles whose
kernels descend at broad widths (`SlotScope`). Realization arrows
`realizeSlot`; evaluations `eval`. Correctness `S.HasSlots l`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S : HStage R W)

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G)

/-- Evaluation kernels at broad widths lie on the stage. -/
def SlotScope (f : Profile G) : Prop :=
  ∀ w, l.SlotOK w f → f.mass < w →
    ∀ h : W.OK (t.T w), S.HasCut (X := h.inN) (l.kernel w f)

/-- Validity domain for slots. -/
structure SlotOK (w : ℝ) (f : Profile G) : Prop extends l.SlotOK w f where
  scope : S.SlotScope l f

/-- Data presenting a lift (ignore `raw.OK`, `raw.mult`, `raw.uses`). -/
structure SlotData where
  raw : Slots S.H G
  eval (w : ℝ) (f) (h : W.OK (t.T w)) : Mor (S.F.bundle h.inN).obj (raw.slot w f).obj
  compare (w : ℝ) (f) : Mor (S.realize.c (raw.slot w f).obj) (l.slots.slot w f).obj

/-- Correctness relative to ambient slots. Apply when `r.OK` agrees with
`SlotOK`, `r.mult` and `r.uses` with those of the tape. -/
structure SlotValid (r : Slots S.H G)
    (ev : ∀ w f (h : W.OK (t.T w)), Mor (S.F.bundle h.inN).obj (r.slot w f).obj)
    (cmp : ∀ w f, Mor (S.realize.c (r.slot w f).obj) (l.slots.slot w f).obj) :
    Prop extends r.Valid where
  compare_iso {w f} : r.OK w f → (cmp w f).IsIso
  compare_eval {w f} (h) : r.OK w f → 0 ≤ w →
    S.realize.c.map (ev w f h) ≫ₐ cmp w f = (S.realize.ciso h.inN).hom ≫ₐ l.eval w f
  compare_res {w a b} : r.GOK w a b →
    S.realize.c.map (r.res w b a) ≫ₐ cmp w a = cmp w b ≫ₐ l.slots.res w b a
  compare_rad {p u w f} : p ∈ t.uses → r.OK u f → u ≤ w →
    S.realize.c.map (r.rad p u w f) ≫ₐ cmp w f = cmp u f ≫ₐ l.slots.rad p u w f

variable {S l} in
@[instance_reducible] def SlotData.slots (D : S.SlotData l) : Slots S.H G :=
  { D.raw with mult := t.mult, uses := t.uses, OK := S.SlotOK l }

variable {S l} in
def SlotData.Valid (D : S.SlotData l) : Prop := S.SlotValid l D.slots D.eval D.compare

/-- Existence of the lift. -/
def HasSlots : Prop := ∃ D : S.SlotData l, D.Valid

/-- The canonical data. -/
@[no_expose] def slotData : S.SlotData l :=
  open Classical in if h : S.HasSlots l then h.choose else
    ⟨⟨fun _ _ => False, 0, ∅, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0⟩,
      fun _ _ _ => 0, fun _ _ => 0⟩

/-- The slot system on the stage. -/
@[instance_reducible] def slots : Slots S.H G := (S.slotData l).slots

@[simp] theorem slots_uses : (S.slots l).uses = t.uses := rfl
@[simp] theorem slots_mult : (S.slots l).mult = t.mult := rfl
theorem slots_OK : (S.slots l).OK = S.SlotOK l := rfl

/-- Evaluation from the tape, nonnegative width. -/
def eval (w : ℝ) (f) (h : W.OK (t.T w)) :
    Mor (S.F.bundle h.inN).obj ((S.slots l).slot w f).obj :=
  (S.slotData l).eval w f h

/-- Comparison to ambient slots. -/
def realizeSlot (w : ℝ) (f) :
    Mor (S.realize.c ((S.slots l).slot w f).obj) (l.slots.slot w f).obj :=
  (S.slotData l).compare w f

variable {S l} in
theorem HasSlots.valid (h : S.HasSlots l) :
    S.SlotValid l (S.slots l) (S.eval l) (S.realizeSlot l) := by
  change (S.slotData l).Valid
  rw [slotData, dite_eq_left h]
  exact h.choose_spec

/-- Comparison to ambient grades. -/
def realizeGrade (w : ℝ) (a b) :
    Mor (S.realize.c ((S.slots l).grade w a b).obj) (l.slots.grade w a b).obj :=
  l.slots.induce w a b (S.realize.c.map ((S.slots l).inc w a b) ≫ₐ S.realizeSlot l w b)

theorem slotOK_ambient {w f} (h : (S.slots l).OK w f) : l.SlotOK w f :=
  (h : S.SlotOK l w f).toSlotOK

theorem gok_ambient {w a b} (h : (S.slots l).GOK w a b) : l.slots.GOK w a b :=
  ⟨slotOK_ambient S l h.left, slotOK_ambient S l h.right, h.le⟩

/-- All relevant profiles in scope. -/
def AllSlots : Prop := ∀ f, S.SlotScope l f

variable {S l}

theorem AllSlots.ok (h : S.AllSlots l) {w f} (hf : l.SlotOK w f) : (S.slots l).OK w f := ⟨hf,h f⟩

theorem AllSlots.gok (h : S.AllSlots l) {w a b} (hg : l.slots.GOK w a b) :
    (S.slots l).GOK w a b :=
  ⟨h.ok hg.left, h.ok hg.right, hg.le⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
