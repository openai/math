module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Block
public import OAI.NumberTheory.Transcendence.Curves.RCost.Supply

/-!
# Whole station frames

Statements connecting sheet charts to the geometry of markings. Works for
all frames of the normalization with a weight splitting. Includes the
identifications for using paper 1 §R at the physical endpoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix

/-- A growth exponent in terms just of the base. -/
def Base.exponent (B : Base) := 2 * B.line.d.natDegree + 2

section

variable {T F Sh : Type}
  [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype Sh] [DecidableEq Sh]
  {C : Core T F} {n : ℕ} [NeZero n] {A : Cover C.line}

/-- Archimedean sheet charts attached to a mark and a whole frame.
We index the frame and sheets by the same set, but `b` and `e` impose
independent orders. -/
structure Whole (m : Mark C n A) (b : A.Frame Sh) (e : Sh ≃ C.Sheet A)
    (X : Charts C n Sh) : Prop where
  valid : X.Valid
  tame : X.Tame C.exponent
  label (s) : X.label s = m.label (e s)
  move (p : Path C.anchor C.anchor) (s : Sh) :
    C.Along A p (e s) (e (X.move (.mk p) s))
  track {x} (p : Path C.anchor x) :
    ∃ e' : Sh ≃ C.Fiber A x,
      (∀ s, C.Along A p (e s) (e' s)) ∧
      ∀ s i, (X.chart (.mk p)).val s i = (e' s).val (b i)
  arch (r) :
    (m.D b r).map (PowerSeries.map (algebraMap ℚ ℂ)) = X.D r
  sheet (k) :
    intoJet k X.meter = RCost.sheetG b e k
  forward (k d i) :
    intoJet k (X.phys d i) = RCost.physical b e k
  back (k d i) :
    fromJet k (X.phys d i) * RCost.physical b e k = 1

namespace Whole

variable {m : Mark C n A} {b : A.Frame Sh} {e : Sh ≃ C.Sheet A} {X : Charts C n Sh}

lemma station (h : Whole m b e X) (q : ℕ) :
    (m.stat b q).change (algebraMap ℚ ℂ) = X.stat q := by
  rw [Mark.stat, C.station_change, funext h.arch]

end Whole
end

class WholeTheorem : Prop where
  charts
    {T F Sh : Type}
    [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    [Fintype Sh] [DecidableEq Sh]
    {C : Core T F} {n : ℕ} [NeZero n] {A : Cover C.line}
    (m : Mark C n A) (b : A.Frame Sh) (e : Sh ≃ C.Sheet A) :
    ∃ X, Whole m b e X

end OAI.NumberTheory.Transcendence.MumfordTate.L
