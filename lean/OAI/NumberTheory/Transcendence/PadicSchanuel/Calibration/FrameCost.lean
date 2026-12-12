module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.PermutationRepresentations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.MarkedTransport
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.SimultaneousMarkings

/-!
# Cost bounds for marked transport

The cost interface supplies bounded local realizations of the finite
Fourier transport operators.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice TorusPaths Filter

section
variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

variable [Fact L.Prime]

def SimultaneousMarking.port (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
    (v : PermutationRepresentation s L r.shape) (w : WidthProfile)
    (c : ℕ → r.shape.Code) (e : PathStep (ThetaLimit n)) (arc : Bool)
    (S : Shot) (m b : ℕ) : Matrix.GeneralLinearGroup (v.productRack w m b) ℂ :=
  (l.mark m).port arc S r (c m) e (w.width m b) (v.act m b)

end

/--
Commands given by the arithmetic ports have low-cost Laurent recipes.

At `arc=false` (common case) we can submit the gates for either pricing test;
arc needs the arc test.
-/
def FrameCost : Prop :=
  ∀ [HasFullValueGroup] [StateSpace.Facts] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime], L ≠ p →
  ∀ {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
    {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}
    (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
    (v : PermutationRepresentation s L r.shape) (w : WidthProfile), w.ScaleBounded (P.job d) →
  ∀ (α : (P.job d).P) (c : ℕ → r.shape.Code)
    (e : PathStep (ThetaLimit n)) (arc test : Bool), arc ≤ test →
    (∀ᶠ m in D.U, Fueled r (c m) e arc (D.clock.k m) D.clock.a) →
    ∀ g : MetricComparison.PairedOperator s.f (v.productRack w),
      (∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
        evalGL b (g.arch i) =
          l.port r v w c e arc (l.screen.shot i b) (s.f.n i) b ∧
        g.loc i b =
          l.port r v w c e arc ((l.charge α).shot test i b) (s.f.n i) b) →
      ((l.charge α).scope test).ok g

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
