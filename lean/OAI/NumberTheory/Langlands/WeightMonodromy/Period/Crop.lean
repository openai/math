module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.PostClock
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas.Sides
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat.Pane
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Plain
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PlainOps

/-!
# Crop patterns

We trim the destination many times in the calibration argument, keeping
certain row bands and certain other row bands only at suffix. A crop names
such a pattern. At each stage it gives a plain idempotent, commuting with
one-side panes of either kind. The horizontal incarnations are stagewise
evaluations of a stamp matrix common to all stages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open OpMat PageMatrix

namespace Run

structure Crop (r : Run) where
  full : Bool → Finset (Fin r.C.d)
  thin : Bool → Finset (Fin r.C.d)
  disjoint (b) : Disjoint (full b) (thin b)

variable (r : Run)

/-- Whole rows only. -/
def rowsCrop (s : Bool → Finset (Fin r.C.d)) : r.Crop :=
  ⟨s, fun _ => ∅, by simp⟩

/-- Rows on just one side. -/
def bankCrop (b : Bool) (s : Finset (Fin r.C.d)) : r.Crop :=
  r.rowsCrop (fun b' => if b' = b then s else ∅)

/-- Both sides' coinvariants. -/
def coCrop : r.Crop :=
  r.rowsCrop (fun b => (r.P.sheet b).co)

/-- Same plus first side monodromy rows (suffix). -/
def initialCrop : r.Crop :=
  ⟨fun b => (r.P.sheet b).co, fun b => if b then ∅ else r.P.first.coᶜ, by
    intro b
    cases b
    · exact disjoint_compl_right
    · simp⟩

/-- First side coinvariants (suffix). -/
def finalCrop : r.Crop :=
  ⟨fun _ => ∅, fun b => if b then ∅ else r.P.first.co, by simp⟩

variable {r}

/-- Crop projector as a stamp matrix, on first stamps. -/
def Crop.stamps (c : r.Crop) (M : ℕ → Type) :
    Matrix r.C.Out r.C.Out (r.Stamp M false false) :=
  Matrix.diagonal fun i =>
    (if i.2.2 ∈ c.full i.1 then 1 else 0) +
    (if i.2.2 ∈ c.thin i.1 then r.kit.high false r.b else 0)

end Run

namespace Postal

variable {r : Run} {M : ℕ → Type} {R : Type} [Ring R]
  (p : Postal r.kit M R) (c : r.Crop)

/-- Short suffix notation. -/
abbrev fringe : R := p.hi false r.b

theorem fringe_idem : IsIdempotentElem p.fringe := p.hi_idem ..

def panel (b : Bool) : Matrix r.C.Ax r.C.Ax R :=
  pane (c.full b) 1 + pane (c.thin b) p.fringe

theorem panel_idem (b) : IsIdempotentElem (p.panel c b) :=
  (pane_disjoint (c.disjoint b) .one p.fringe_idem).add

def crop : Matrix r.C.Out r.C.Out R := r.C.sides (p.panel c)

theorem crop_idem : IsIdempotentElem (p.crop c) :=
  r.C.sides_idem _ (p.panel_idem c)

theorem crop_plain : Plain p.proj (p.crop c) :=
  .sides _ fun _ => (Plain.pane _ (map_one _)).add (.pane _ (p.proj_hi ..))

theorem crop_stamps : (c.stamps M).map p.ev = p.crop c := by
  ext ⟨b,i⟩ ⟨b',j⟩
  simp [Run.Crop.stamps, Matrix.diagonal_apply, apply_ite p.ev, p.ev_one, fringe, hi,
    crop, Canvas.sides_apply, panel, pane_apply, ite_and, ite_add_ite]

theorem crop_mul {A : Type*} (x : Matrix r.C.Out A R) (b) :
    prj (R := R) (r.C.out b) * (p.crop c * x) =
      p.panel c b * (prj (R := R) (r.C.out b) * x) :=
  r.C.sides_mul_apply ..

theorem crop_commute (b) (s) {u : R} (h : Commute u p.fringe) :
    Commute (box (r.C.out b) (pane s u)) (p.crop c) :=
  r.C.box_commute _ ((pane_commute _ _ (Commute.one_right _)).add_right
    (pane_commute _ _ h))

theorem spare_crop_commute :
    Commute (box (r.C.out true) 1) (p.crop c) :=
  r.C.box_commute _ (Commute.one_left _)

theorem panel_rows (s) (b) : p.panel (r.rowsCrop s) b = pane (s b) 1 := by
  simp [Run.rowsCrop, panel, pane_empty]

theorem panel_co (b) : p.panel r.coCrop b = pane (r.P.sheet b).co 1 :=
  p.panel_rows ..

theorem panel_initial (b) :
    p.panel r.initialCrop b =
      pane (r.P.sheet b).co 1 + (if b then 0 else pane r.P.first.coᶜ p.fringe) := by
  cases b
  · rfl
  · simp [panel, Run.initialCrop, pane_empty]

theorem crop_co_initial :
    p.crop r.coCrop * p.crop r.initialCrop = p.crop r.coCrop := by
  unfold crop
  rw [← map_mul]
  congr 1
  funext b
  rw [Pi.mul_apply, panel_co, panel_initial, Matrix.mul_add, (pane_idem _ .one).eq]
  cases b
  · exact add_eq_left.mpr (pane_disjoint disjoint_compl_right .one p.fringe_idem).mul
  · simp

private theorem crop_solo (b : Bool) (x : Matrix r.C.Ax r.C.Ax R)
    (h : p.panel c b = x) (h' : p.panel c (!b) = 0) :
    p.crop c = box (r.C.out b) x := by
  apply r.C.out_lr b
  · rw [crop, Canvas.prj_sides, h, prj_box]
  · have ha := r.C.apart_out (b := !b) (c := b) (by cases b <;> decide)
    rw [crop, Canvas.prj_sides, h', Matrix.zero_mul, ha.prj_box]

theorem crop_bank (b) (s) :
    p.crop (r.bankCrop b s) = box (r.C.out b) (pane s 1) := by
  apply p.crop_solo
  · simp [Run.bankCrop, panel_rows]
  · cases b <;> simp [Run.bankCrop, panel_rows, pane_empty]

theorem crop_final :
    p.crop r.finalCrop = box (r.C.out false) (pane r.P.first.co p.fringe) := by
  apply p.crop_solo <;> simp [Run.finalCrop, panel, pane_empty]

/-- Prize block from the middle-stage mask extraction. -/
def prize : Matrix r.C.Out r.C.Out R :=
  box (r.C.out false) (pane r.P.first.coᶜ p.fringe)

theorem prize_plain : Plain p.proj p.prize :=
  (Plain.pane _ (p.proj_hi ..)).box _

theorem prize_idem : IsIdempotentElem p.prize :=
  (pane_idem _ p.fringe_idem).map _

theorem prize_crop_commute : Commute p.prize (p.crop c) :=
  p.crop_commute _ _ _ (.refl _)

end Postal

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
