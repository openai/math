module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FieldTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CenterLimits


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates GateCosts SurfaceMetric LocalCusp SurfaceEnergy Filter
open scoped Alphabet Topology

/-- Uniform passage to the field limit (in the sense of moving points). -/
def Wash : Prop :=
  ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy]
    [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.Admit Bool] [F.MatchedTemperature]
    (l : Level) [Alphabet l.S] [Alphabet l.A] [Alphabet l.F] (n : ℕ)
    {R : LevelThreeModel} {r : Roof R.p} {b H J} {s : Start F l n r b H J}
    (d : Dock s), (∃ τ, inCore H τ) →
      ∀ {x : F.J → r.cap.X} {w}, Tendsto x F.u (𝓝 w) →
        F.Paint n (fun j => sail s (depth F j) (x j)) (d.field w)

/-- Fixed finite partition, data having Paint limits. -/
def CuspLimitTransfer : Prop :=
  ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy]
    {D : Type} {c : Circle → D}, Partition c →
    ∀ {A : Reel F.sea.Reg} {m : ℕ} {p : D → F.room A}
      {x : D → (∀ j, Dome F.C F.Bin ((A.obj m).obj j).val)},
      (∀ d, F.Paint m (x d) (p d)) →
      Simple (p ∘ c) ∧
      (∀ j, Simple (fun ζ => x (c ζ) j)) ∧
      ∀ {z : F.J → ℂ} {w}, (∀ j, z j ∈ Metric.ball 0 1) → w ∈ Metric.ball 0 1 →
        Tendsto z F.u (𝓝 w) →
        F.Paint m (fun j => ThetaGates.disk (fun ζ => x (c ζ) j) (z j)) (ThetaGates.disk (p ∘ c) w)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp
