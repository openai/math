module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArchData
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Uniform
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Charge

/-!
# Changing color schedules

Tools for one last reading issue in *Arithmetic estimates* §13:
the number of windows P may be fixed in the ultrafilter but
not globally fixed. Presentation states are needed on registers with
dimension depending on P.

Used for this §13 hedge: selecting from the palette of constructions
for different frozen P's gives **actual** presentation classes for
the through-index prescription, with the same cloud invariants
as for the frozen count.

Also useful in §12 for window innovations with the same issue.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice TensorArrays Filter

namespace Palette

variable {ι J : Type} (F : Pod ι) (d : J → Bulk ι) (X : J → Frame ι)

abbrev Series (X : J → Frame ι) := ∀ j i, Tablet (X j i)

abbrev bulk (p : ι → J) : Bulk ι :=
  ⟨fun i => d (p i) i, fun i => (d (p i)).pos i⟩

abbrev frame (p : ι → J) : Frame ι :=
  .mk fun i => X (p i) i

abbrev At (p : ι → J) (a : Series X) : Prop :=
  TensorArrays.Tray F.C.mood (bulk d p) (frame X p) (fun i => a (p i) i)

structure Switch (p q : ι → J) : Prop where
  tray (a : Series X) : At F d X p a → At F d X q a
  volume [OperatorBounds] (a : Series X) (t : At F d X p a) :
    vol (t.lat F.C) = vol ((tray a t).lat F.C)
  calls [OperatorBounds] (a b : Series X) (t : At F d X p a) (s : At F d X p b) :
    call (t.lat F.C) (s.lat F.C) = call ((tray a t).lat F.C) ((tray b s).lat F.C)

structure Laws : Prop where
  change (p q : ι → J) : p =ᶠ[F.b.U] q → Switch F d X p q
  budget [Finite J] (p : ι → J) (a : Series X)
      (h : ∀ j, Funded F.C.mood (d j) (X j) (a j)) :
    Funded F.C.mood (bulk d p) (frame X p) (fun i => a (p i) i)

end Palette

def PaletteLaw : Prop :=
  ∀ {ι J : Type} (F : Pod ι) (d : J → Bulk ι) (X : J → Frame ι), Palette.Laws F d X

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
