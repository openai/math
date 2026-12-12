module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Fibers
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.AdicTransport

/-!
# Arithmetic Betti coordinates of families

Pins an étale path representation at a given prime to a given geometric
family and Betti marking.

Uses/adapts this project throughout. In particular the Marking definition
adapts part of `Framed` from OAI.NumberTheory.Transcendence.IteratedPeriods.G.Proto, here using flatness just over paths.
-/

@[expose] public noncomputable section
open AlgebraicGeometry Matrix Module
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open MarkedSystems OAI.NumberTheory.Transcendence.IteratedPeriods

/-- Betti marking on the universal cover; flatness expressed on paths. -/
structure Marking (H : Hall) (n : Type) (X : Cell (SchFT H.A)) (i : ℤ) where
  b (s : H.Mark) : Basis n ℚ (X.HB (H.seat (H.loc s)) ℚ i)
  flat (a : C(I, H.Mark)) (j : n) :
    ∃ z, ∀ t, X.evB ℚ i ((H.seat.comp H.loc).comp a) t rfl z = b (a t) j

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} {X : Cell (SchFT H.A)} {i : ℤ}
    (m : Marking H n X i)

namespace Marking

/-- Rewrite a vector from one fiber to an identical fiber. -/
def remark {x y : H.Pt} (e : x = y)
    (v : X.HB (H.seat x) ℚ i) : X.HB (H.seat y) ℚ i :=
  e ▸ v

variable (p) in
/-- Betti basis viewed in the leg's rational étale fiber under comparison. -/
def et (s : H.Mark) (l : X.Leg (H.port (H.loc s))) (j : n) :
    l.cell.ET p i :=
  l.arrow.etLift p i (Cell.pt_idC (H.seat (H.loc s))) (m.b s j)

variable [DecidableEq n] [Fintype n]

/-- The matrices match, on Betti and arithmetic paths. -/
structure DefinesArithmeticTransport (R : ArithmeticSystem p H n) : Prop where
  ready : Etale.LisseCohomology X
  shift (s t : H.Mark) (e : H.loc s = H.loc t) (j : n) :
    remark e (m.b s j) = ∑ k, (R.shift s t e).val k j • m.b t k
  tr (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t))
      (l : X.Leg (H.port (H.loc s))) (l' : X.Leg (H.port (H.loc t))) (j : n) :
    (ready.transportTower p i l l' r).rat (m.et p s l j) =
      ∑ k, (R.tr s t r).val k j • m.et p t l' k

end Marking
end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
