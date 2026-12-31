module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Route
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorRaw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.SensorBasic

/-!
# Blade signal theorem

Detector API consumed once for each globally mixed observable (y+pad).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor _root_.MeasureTheory Filter

variable {R V : Type} [CommRing R] {A : Lab finiteKit}

def Port.tint (P : Port R) {A : Type} (y : A → R) (t : P.T.Tag) : A → P.K :=
  P.cast t ∘ y

def Port.flash (P : Port R) (A : Lab finiteKit) (y : A → R) (b : Blade) (t : ℝ) :
    Panel P.T A :=
  P.T.sensorOne A 0 (t • b.pulse) (P.tint y)

structure Shoot (O : Office R V) (A : Lab finiteKit) (y : A → R) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  house : ∀ x, O.house (y x) ≤ Real.exp L
  slot (j) : ∃ q, 2 ≤ q ∧ (O j).T.Slot q ((O j).tint y)

class DetectorAPI : Prop where
  blade {R V : Type} [CommRing R] {A : Lab finiteKit}
    {O : Office R V} (o : Optics O) {y} {L}
    (hy : Shoot O A y L) (b : Blade) :
    o.q.cap (fun j t => ((O j).flash A y b t).pt (O j).M) (b.fee L)

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
