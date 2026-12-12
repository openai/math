module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Innovation
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ArrayOperations

/-!
# Innovation, any presentation

*Arithmetic estimates* §12 L23489–96. Supplements `WindowInequalities`
(FourierGates.Iris) for the case of raw PP, including outside the
metric component. Same prior reuse (including PeriodRelations Window).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Window ShiftedLattice
open TensorArrays Matrix
open scoped Kronecker

namespace Reel

variable {ι : Type} (w : Board ι) (X : Frame ι)

abbrev Field := w.all.toFrame.prod X
abbrev Target := w.win.toFrame.prod X
abbrev turn : Mats (Field w X) (Field w X) :=
  fun i => dft (w.N i) ⊗ₖ 1

lemma turn_surj (i) : Surj (turn w X i) :=
  Surj.of_right (show turn w X i * ((dft (w.N i))ᴴ ⊗ₖ 1) = 1 by
    rw [turn, ← mul_kronecker_mul, dft_mul_conjTranspose, Matrix.one_mul, one_kronecker_one])

def ip (p : Fin w.P) (i) (x : Tablet (Field w X i)) : Tablet (Target w X i) :=
  ((x.push (turn w X i) (turn_surj w X i)).pull (blot p w.m X i)
    (blot_inj p _ _ _) InMat.top).push
    (read p w.m X i) (read_surj p _ _ _)

variable (F : Pod ι) (d : Bulk ι)

abbrev Start := Lat F.W d (Field w X)
abbrev Result := Lat F.W d (Target w X)

def apply (p : Fin w.P) (x : Start w X F d) : Result w X F d :=
  latRun p (x.push _ _ (turn_surj w X))

end Reel

/-- The innovation identity of actual repetitions, literal. -/
def LiteralRepeat : Prop :=
  ∀ {ι : Type} (w : Board ι) (X : Frame ι) (i) (p : Fin w.P) (d : Tablet (X i)),
    ∀ L, 1 ≤ L →
      Blend.Swap (Reel.ip w X p i (strip (fun _ => d))) (strip (fun _ => d)) .arch L

open Reel

/-- Volume telescope, calls and order at a common scale (in particular
the array dimension). -/
def RawWindows : Prop :=
  ∀ {ι : Type} [OperatorBounds] (w : Board ι) (X : Frame ι) (F : Pod ι) (d : Bulk ι),
    let I := Reel.apply w X F d
    (∀ x, ∑ p, vol (I p x) = vol x) ∧
    (∀ x y t, ∑ p, gap (shift (I p y) (-t)) (I p x) ≤ gap (shift y (-t)) x) ∧
    (∀ (a : ∀ i, w.all i → Tablet (X i))
       (ha : TensorArrays.Tray F.C.mood d (Field w X) (fun i => strip (a i))),
      Antitone (fun p => I p (TensorArrays.Tray.lat F.C ha)))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
