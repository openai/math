module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlow
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Pricing
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FiniteMonodromy

/-!
# Heat on pad fields and removal of bands

For the note following *Arithmetic estimates* §E.9 and transfer step in §F.14.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open SurfaceMetric SurfaceEnergy SurfaceEnergy.Heat Filter

class HeatPricing : Prop where
  arena [Digit] (A : Arena) [A.Spry] {X : Type} [Alphabet X]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {g : ConformalMetric S} {k : Kind} {p : k.Plane → S}
      (hp : Fleet k p) (hg : Fits k p g) (ρ : deck p →* Equiv.Perm X) :
    Ready g (A.tariff X) (A.monodromy ρ)
  pad [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry] (t : Therm)
      {ι : Type} [Finite ι]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {g : ConformalMetric S} {k : Kind} {p : k.Plane → S}
      (hp : Fleet k p) (hg : Fits k p g)
      {ρ : deck p → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ) :
    Ready g (StateSpace.tariff A t ι) (StateSpace.monodromy A t ρ)
  frame [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry] (t : Therm)
      {ι : Type} [Fintype ι] [DecidableEq ι]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {g : ConformalMetric S} {k : Kind} {p : k.Plane → S}
      (hp : Fleet k p) (hg : Fits k p g)
      (M : Matrix ι ι ℝ) (hM : M.det ≠ 0)
      {ρ : deck p → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ)
      {σ : deck p →* (StateSpace A t ι ≃ᵢ StateSpace A t ι)}
      (hσ : ∀ γ x, (σ γ x).act M = (x.act M).act ((ρ γ).map Int.cast)) :
    Ready g (StateSpace.tariff A t ι) σ
  limits [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
      {ι : Type} [Finite ι]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {g : ConformalMetric S} {k : Kind} {p : k.Plane → S}
      (hp : Fleet k p) (hg : Fits k p g)
      {ρ : deck p → Matrix ι ι ℤ}
      {f : k.Plane → StateSpace A t ι} (hf : StateSpace.House g ρ f)
      {s : ℝ} (hs : 0 ≤ s) :
    (∀ b < StateSpace.price p (flow f s),
      ∀ᶠ n in atTop, b < A.price p (flow (fun x => (f x).rho n) s)) ∧
    (∀ b < d₂ g p (flow f s) f, ∀ᶠ n in atTop,
      b < d₂ g p (flow (fun x => (f x).rho n) s) (fun x => (f x).rho n))

end OAI.NumberTheory.Transcendence.PeriodBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena
open SurfaceMetric

variable [ArenaPricing] [Digit] {A : Arena}
variable {X : Type}
variable {T S : Type} [TopologicalSpace T] {p : T → S}
  {ρ : deck p →* Equiv.Perm X} {f : T → A X}

lemma Ticket.equivariant {P : Prop} (hf : A.Ticket P ρ f) :
    Equivariant (A.monodromy ρ) f := by
  intro γ x
  rw [hf.eqv, ArenaPricing.monodromy]

variable [TopologicalSpace S] [ChartedSpace ℂ S] {g : ConformalMetric S}

lemma House.admissible (hf : A.House g ρ f) : Admissible g (A.monodromy ρ) f :=
  ⟨hf.equivariant, hf.span⟩

lemma house_iff : A.House g ρ f ↔ Admissible g (A.monodromy ρ) f := by
  refine ⟨House.admissible, fun h => ⟨fun γ x => ?_, h.span⟩⟩
  rw [h.eqv γ, ArenaPricing.monodromy]

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena
