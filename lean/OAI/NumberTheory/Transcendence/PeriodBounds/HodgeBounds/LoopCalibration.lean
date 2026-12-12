module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CalibrationTest
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StageNodes

/-!
# Calibrating an LoopData

The main state uses a bank (motifs; see also Tail). We package
the chime test on all through-index phases tending to a
fixed sector. Keep magnitude threshold and accuracy separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Filter _root_.Topology MarkedSystems Puiseux

variable [Digit] {V : Chapel}

/-- Motifs; one band-state for each marking. -/
abbrev MarkingTests (V : Chapel) (A : Arena) :=
  ∀ (j : V.J) (K : Region), (V.f j).P.Y → A ((V.f j).I × Bool → Word K)

variable {I : Type} {a : Hour V I} {b : TestBlocks V} (L : WindingLayout b a) {i : I}

namespace WindingLayout

def blockTunes {A : Arena} (f : MarkingTests V A) (y : b.Y) : ∀ j, A (L.Tag j) :=
  fun j => f (b.key j) L.K (y j)

/-- The state before recentering. -/
def toast {A : Arena} (T : Therm) (f : MarkingTests V A) (p : a.Choice i) (s z : ℂ) (y : b.Y) : A L.X :=
  L.rack.showcase T (L.relabel p s z y) (L.blockTunes f y)

def performance {A : Arena} (G : Glow A) (T : Therm) (J : ℝ) (f : MarkingTests V A)
    (p : a.Choice i) (s z : ℂ) (y : b.Y) : G L.X :=
  debut G T J (L.toast T f p s z y)

lemma performance_eq {A : Arena} (G : Glow A) (T : Therm) (J : ℝ) (f : MarkingTests V A)
    (p : a.Choice i) (s z : ℂ) (y : b.Y) :
    L.performance G T J f p s z y =
    L.rack.perform G T J (L.relabel p s z y) (L.blockTunes f y) := rfl

variable {L} {t : Tent V}

/-- Actual calibration at a seat. -/
def LoopData.Resonance [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {e : ℕ+} (m : L.LoopData t e)
    (p : a.Choice i) (s z : ℂ) (T : Therm) (J : ℝ)
    (f : MarkingTests V F.A) (η ε δ : ℝ) : Prop :=
  ∀ y : b.Y, (∀ j, a.At p (b.key j) s (q z) (y j)) →
  ∀ w : F.ι → ℂ, Tendsto w F.b.U (𝓝 (q (z/e.val))) →
  ∀ r : F.SynchronizedShift F.A,
    CalibrationTest r ε δ (m.gong F η p s w)
      (L.performance r.G T J f p s z y)
      (L.outlay F T J)

open OAI.NumberTheory.Transcendence.Schanuel.Circuit in
lemma single_toast [Arena.Facts] {A : Arena} (T : Therm) (f : MarkingTests V A)
    (p : a.Choice i) (s z : ℂ) (j : V.J) (K : Region) (g : a.SectorChart j K.len)
    (y : (V.oneBlock j).Y) :
    (single j K g).toast T f p s z y =
      run (DigitWindows.ccontra (Word K) (g.code p s z (y ()))).symm (f j K (y ())) := by
  unfold toast ArithmeticLayout.showcase
  rw [ArithmeticLayout.solo_body]
  rfl

end WindingLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
