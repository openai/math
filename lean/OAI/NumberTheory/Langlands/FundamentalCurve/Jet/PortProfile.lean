module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Port
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Profiles at a port

Tape packets interpolate up to mass equal to width; slot packets up to their own box.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
/-- Regular profile with affine tape height at broad widths. In a phase system this
is equivalent to regularity. Allows usage on inverse limits too. -/
structure Firm (l : t.Label G) (f : Profile G) : Prop where
  regular : l.Regular f
  affine {w w'} : f.mass < w → f.mass < w' →
    ((t.T w).d (l.kernel w f)).toReal - ((t.T w').d (l.kernel w' f)).toReal =
      t.mult * f.moment * (w' - w)


namespace Port

variable (p : Port L) (l : t.Label G)

/-- Packet denominator in the port. -/
def F (w : ℝ) (f : Profile G) : (p.S t w).Cut :=
  match p with
  | .tape => l.kernel w f
  | .slot B => l.slotK B w f

/-- Packet denominator in a product, coefficient first. -/
abbrev D (w : ℝ) (f : Profile G) (C : R.Bundle) : (C.tensor (p.S t w)).Cut :=
  (tLeft C.gen).sub (p.F l w f)

/-- Eligible profiles. These bounds are essential for unqualified restriction and
grading. In particular, a slot permits **all widths**. -/
def Fits (w : ℝ) (f : Profile G) : Prop :=
  match p with
  | .tape => f.mass ≤ w
  | .slot B => f ≤ B.profile

/-- Fits with room to spare on tape, fits on slot. -/
def Broad (w : ℝ) (f : Profile G) : Prop :=
  match p with
  | .tape => f.mass < w
  | .slot B => f ≤ B.profile

/-- Positive-width allowance, firmness, and lower semicontinuous representative.
Used for integral statements; e.g., on a whole slot (all real widths). -/
structure Thick (w : ℝ) (f : Profile G) : Prop extends Firm l f where
  broad : p.Broad w f
  lsc : ∃ g : Profile G, dist f g = 0 ∧ LowerSemicontinuous g.toFun

variable {p l} {w w' : ℝ} {f g : Profile G}

@[simp] theorem fits_tape : (tape (L := L)).Fits w f ↔ f.mass ≤ w := .rfl
@[simp] theorem fits_slot {B : Box L} : (slot B).Fits w f ↔ f ≤ B.profile := .rfl
@[simp] theorem broad_tape : (tape (L := L)).Broad w f ↔ f.mass < w := .rfl
@[simp] theorem broad_slot {B : Box L} : (slot B).Broad w f ↔ f ≤ B.profile := .rfl

theorem Fits.valid (h : p.Fits w f) : p.Valid w := by
  cases p with
  | tape => exact f.mass_nonneg.trans h
  | slot => trivial

theorem Fits.mono (h : p.Fits w f) (hg : g ≤ f) : p.Fits w g := by
  cases p with
  | tape => exact (Profile.mass_le_mass hg).trans h
  | slot => exact hg.trans h

theorem Fits.up (h : p.Fits w f) (hw : w ≤ w') : p.Fits w' f := by
  cases p with
  | tape => exact le_trans h hw
  | slot => exact h

theorem Broad.fits (h : p.Broad w f) : p.Fits w f := by
  cases p with
  | tape => exact le_of_lt h
  | slot => exact h

theorem Broad.mono (h : p.Broad w f) (hg : g ≤ f) : p.Broad w g := by
  cases p with
  | tape => exact (Profile.mass_le_mass hg).trans_lt h
  | slot => exact hg.trans h

theorem Broad.up (h : p.Broad w f) (hw : w ≤ w') : p.Broad w' f := by
  cases p with
  | tape => exact lt_of_lt_of_le h hw
  | slot => exact h

theorem Thick.fits (h : p.Thick l w f) : p.Fits w f := h.broad.fits

theorem Thick.up (h : p.Thick l w f) (hw : w ≤ w') : p.Thick l w' f :=
  ⟨h.toFirm, h.broad.up hw, h.lsc⟩

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
