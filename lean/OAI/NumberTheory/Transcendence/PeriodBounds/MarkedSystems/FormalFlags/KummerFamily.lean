module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels
public import OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer.Calibration

/-!
# CyclicCoordinates: Kummer family

Input to *Arithmetic estimates* 8.9. Cohomology for `OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer.Global.pair`.
We use the explicit coordinates from there as well as
`PeriodLemmas.Kummer`'s formulation. Axis order: loop/dlog then marking.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix GeometricFamilies Module Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer

structure KummerRealization {p : ℕ} [Fact p.Prime] {H : Hall}
    (y : H.Aˣ) (z : C(H.Mark, ℂ)) (M : Panel p H (Fin 2))
    (m : Marking H (Fin 2) (Global.pair y) 1)
    (d : Basis (Fin 2) H.A ((Global.pair y).HN 1)) : Prop where
  defines : m.DefinesPeriodFrame d M
  log (s : H.Mark) : Complex.exp (z s) = H.eval s y
  paths (s : H.Mark) (h : PeriodLemmas.Kummer.Log (H.seat (H.loc s)) y (z s)) (v) :
    ((m.b s).repr v 0 = PeriodLemmas.Kummer.face h v none) ∧
      ((m.b s).repr v 1 = PeriodLemmas.Kummer.face h v (some ()))
  period (s : H.Mark) : (M.P s).val = !![tatePeriod, 0; z s, 1]
  weight (s : H.Mark) (i v) :
    v ∈ (M.fiber s).W i ↔ (i < 2 → v 0 = 0) ∧ (i < 0 → v 1 = 0)
  hodge (s : H.Mark) (i v) :
    (M.P s).val *ᵥ v ∈ (M.fiber s).F i ↔ (1 < i → v 0 = 0) ∧ (0 < i → v 1 = 0)

class CyclicCoordinates : Prop where
  sounds (p : ℕ) [Fact p.Prime] (H : Hall) (y : H.Aˣ) (sep : IsUnit ((y:H.A) - 1)) :
    Source (Global.pair y) ∧
      ∃ z, ∃ (M : Panel p H (Fin 2)), ∃ m d, KummerRealization y z M m d

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
