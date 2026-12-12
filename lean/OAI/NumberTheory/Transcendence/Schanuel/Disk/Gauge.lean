module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation

/-!
# The holomorphic gauge inequality

Condition on a metric state space with doors and circle interpolation.
No metric compatibility hypotheses needed to formulate this.
-/

@[expose] public section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Circuit Presentation CAT
open scoped Matrix.Norms.L2Operator
open MeasureTheory Filter Topology Metric

variable {ι : Type} {w : ThermalScale ι}

/-- Gauge interpolation law: the usual distance mean inequality on loops
continues to hold after changing basis holomorphically at each raw coordinate
on one side. Instead of any limit-measure setup, allow any continuous majorant
of the boundary discrepancies. No need for any regularity of the run data
or even nonsingularity of matrices at other disk points. -/
class Gauge (X : ThermalReg w → Type*) [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)] : Prop where
  major {A : ThermalReg w} (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, ContinuousOn (f i) (closedBall 0 1) ∧
      AnalyticOnNhd ℂ (f i) (ball 0 1))
    (g : (ι → ℂ) → (A ⇝ A))
    (hg : ∀ z, z = 0 ∨ (∀ i, ‖z i‖ = 1) → ∀ᶠ i in w.U, (g z).mat i = f i (z i))
    (x y : C(Circle, X A)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z w.U (𝓝 p) →
      dist (run (g (fun i => (z i : ℂ))) (x p)) (y p) ≤ c p) :
    dist (run (g 0) (wCenter x)) (wCenter y) ≤ ∫ z, c z ∂circleMeasure

variable {X : ThermalReg w → Type*} [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]
variable {Y : ThermalReg w → Type*} [Wires Y] [∀ A, MetricSpace (Y A)] [∀ A, WSpace (Y A)]

theorem Gauge.of_map [Gauge Y] (e : ∀ A, X A → Y A)
    (hd : ∀ A, Isometry (e A))
    (hw : ∀ A, WMap (e A))
    (hr : ∀ A (g : A ⇝ A) (x : X A), e A (run g x) = run g (e A x)) : Gauge X where
  major {A} f hf g hg x y c h := by
    let v : C(Circle, Y A) := ⟨_, (hd A).continuous.comp x.continuous⟩
    let u : C(Circle, Y A) := ⟨_, (hd A).continuous.comp y.continuous⟩
    rw [← (hd A).dist_eq, hr, (hw A).map x v (fun _ => rfl), (hw A).map y u (fun _ => rfl)]
    refine Gauge.major f hf g hg v u c fun z p hp => ?_
    change dist (run _ (e A (x p))) (e A (y p)) ≤ _
    rw [← hr, (hd A).dist_eq]
    exact h z p hp

end OAI.NumberTheory.Transcendence.Schanuel.Disk
