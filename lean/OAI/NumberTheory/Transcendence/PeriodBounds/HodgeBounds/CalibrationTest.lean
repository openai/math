module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SheetBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.JointTest
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Modes
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RectGate
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchBounds

/-!
# Calibration test

*Arithmetic estimates* H/K. After selecting a weight, band, packet etc., we
will arrive at the following test for a sequence of gates and
a target seed. On high-quality realizations:

* Profile: main and external readings do have the same height.
* Calibration: for any gate with prescribed matrix, moving the
  baseline by a small amount, the assembled vertex (product of
  these readings with the mode origin) is nearly fixed.

Here "nearly" and "small" are in macroscopic units. We test in
the metric (stronger than gap). The shift J in the external
reading and the main state is kept as a parameter throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open HodgeBounds OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation

namespace ThermalInput

abbrev singleMode (F : ThermalInput) (η : ℝ) (n : ℕ) : Safe F.C.mood :=
  (Reg.mkOf (fun i => Fin (Lift.tones F.k η n (F.B i)))).safe F.C.mood

/-- Register for the two sectors. -/
abbrev mode (F : ThermalInput) (η : ℝ) (n : ℕ) :=
  (Reg.const F.ι Bool).safe F.C.mood ◇ F.singleMode η n

end ThermalInput

namespace HodgeBounds

open Filter AnnularComparison Matrix
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws]
    {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {X Y : Type} [Alphabet X] [Alphabet Y]

abbrev RectangleSpace (F : ThermalInput) (η : ℝ) (X Y : Type) [Alphabet X] [Alphabet Y] (n : ℕ) :=
  Rect.ax (F.page n X) (F.page n Y) (F.mode η n)

/-- Gate family. -/
abbrev AverageRule (F : ThermalInput) (η : ℝ) (X Y : Type) [Alphabet X] [Alphabet Y] :=
  ∀ n i, GL (RectangleSpace F η X Y n i) ℂ

/-- One test. Main in AuxiliaryCompletion, external in Hall. -/
structure Still (ε δ : ℝ) {η : ℝ}
    (g : AverageRule F η X Y) {n : ℕ}
    (x : AuxiliaryCompletion F.C F.Bin (F.page n X))
    (y : Hall F.C (F.page n Y)) : Prop where
  profile : |dist x (AuxiliaryCompletion.o F.C F.Bin _) - dist (hallO F.C _) y| ≤ ε * uMac F.k n
  peak (u : RectangleSpace F η X Y n ⇝ RectangleSpace F η X Y n)
    (matchG : ∀ᶠ i in F.b.U, u.mat i = (g n i).val)
    (base : dist (hallO F.C _) (run u (hallO F.C _)) ≤ δ * uMac F.k n) :
    Rect.shift u x (AuxiliaryCompletion.put F.Bin y) (AuxiliaryCompletion.o F.C F.Bin _) ≤ ε * uMac F.k n

/-- Calibration along realizations. -/
def CalibrationTest (r : F.SynchronizedShift F.A) (ε δ : ℝ) {η : ℝ}
    (g : AverageRule F η X Y) (x : r.G X) (y : ∀ n, Hall F.C (F.page n Y)) : Prop :=
  ∀ᶠ c : r.Listener in r.season.L, Still ε δ g (c.act x).val (y c.n)

namespace WindingLayout

variable {V : Chapel} {I : Type} {i : I} {b : TestBlocks V} {a : Hour V I}
    (L : WindingLayout b a)

/-- External reading. -/
def outlay (F : ThermalInput) (T : Therm) (J : ℝ) (n : ℕ) :=
  F.stepRead n L.rack.partition J (J + T.width)

def LoopData.gong {L : WindingLayout b a} {t : Tent V} {e : ℕ+} (m : L.LoopData t e)
    (F : ThermalInput) (η : ℝ) (p : a.Choice i) (s : ℂ) (w : F.ι → ℂ) :
    AverageRule F η L.X L.Y :=
  fun n i => m.listen p s (w i) (pageLen F.B n) i (Lift.tones F.k η n (F.B i))

end WindingLayout
end HodgeBounds
end OAI.NumberTheory.Transcendence.PeriodBounds
