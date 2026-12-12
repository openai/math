module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.HeatFlow

/-!
# Using any primitive as in *Arithmetic estimates* §E.9

Costs on fields with integral monodromy (in some coordinates) for
*any* primitive with the properties from E.15: not tied to a particular
construction. Also covers use of the heat theory with that primitive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open SurfaceMetric SurfaceEnergy SurfaceEnergy.Heat OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

namespace StateSpace

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]
  {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}

/-- A valid and GL-invariant primitive satisfying cost convergence
for fields with integral monodromy on the surface in question. -/
structure DensityPrimitive (Ω : Expo p) (B : Form (StateSpace A t ι)) : Prop where
  valid : B.Valid
  symmetry [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) :
    B.MapsTo B (act g)
  tendsto {ρ : deck p → Matrix ι ι ℤ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) :
    Tendsto (fun n => A.total Ω (fun x => (f x).rho n)) atTop (𝓝 (Ω.J B f))

end StateSpace

class PrimitiveCosts : Prop where
  palm [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {t : Therm} {ι : Type} [Finite ι] {B : Form (StateSpace A t ι)}
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
      {p : T → S} (Ω : Expo p) (h : StateSpace.IsTariff B) :
    StateSpace.DensityPrimitive Ω B
  house_iff [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {t : Therm} {ι : Type} [Finite ι]
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S] [ChartedSpace ℂ S]
      {g : ConformalMetric S} {p : T → S}
      {ρ : deck p → Matrix ι ι ℤ} {f : T → StateSpace A t ι} (hρ : IsIntegralRep ρ) :
    StateSpace.House g ρ f ↔ Admissible g (StateSpace.monodromy A t ρ) f
  mono [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {t : Therm} {ι : Type} [Finite ι] {B : Form (StateSpace A t ι)}
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
      {p : T → S} {Ω : Expo p}
      (h : StateSpace.DensityPrimitive Ω B)
      {ρ : deck p → Matrix ι ι ℤ} {f : T → StateSpace A t ι} (hf : StateSpace.Hosts Ω ρ f) :
    Ω.J B f = StateSpace.total Ω f
  frame_maps [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι] {B : Form (StateSpace A t ι)}
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
      {p : T → S} {Ω : Expo p}
      (h : StateSpace.DensityPrimitive Ω B)
      (M : Matrix ι ι ℝ) (hM : M.det ≠ 0)
      {ρ : deck p → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ)
      {σ : deck p →* (StateSpace A t ι ≃ᵢ StateSpace A t ι)}
      (hσ : ∀ γ x, (σ γ x).act M = (x.act M).act ((ρ γ).map Int.cast))
      (γ : deck p) :
    WMap (σ γ) ∧ B.MapsTo B (σ γ)
  frame [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι] {B : Form (StateSpace A t ι)}
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
      {p : T → S} {Ω : Expo p}
      (h : StateSpace.DensityPrimitive Ω B)
      (M : Matrix ι ι ℝ) (hM : M.det ≠ 0)
      {ρ : deck p → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ)
      {σ : deck p →* (StateSpace A t ι ≃ᵢ StateSpace A t ι)}
      (hσ : ∀ γ x, (σ γ x).act M = (x.act M).act ((ρ γ).map Int.cast))
      {f : T → StateSpace A t ι} (hf : Equivariant σ f) (hs : ∃ d, Ω.Span d f) :
    Ω.J B f = StateSpace.total Ω f ∧
    Ω.J B f = StateSpace.total Ω (fun x => (f x).act M) ∧
    StateSpace.Hosts Ω ρ (fun x => (f x).act M)
  ready [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {t : Therm} {ι : Type} [Finite ι] {B : Form (StateSpace A t ι)}
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {g : ConformalMetric S} {k : Kind} {p : k.Plane → S}
      (hp : Fleet k p) (hg : Fits k p g)
      (h : ∀ hc : Coast g p, StateSpace.DensityPrimitive (.shore g hc) B)
      {ρ : deck p → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ) :
    Ready g B (StateSpace.monodromy A t ρ)
  ready_frame [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι] {B : Form (StateSpace A t ι)}
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {g : ConformalMetric S} {k : Kind} {p : k.Plane → S}
      (hp : Fleet k p) (hg : Fits k p g)
      (h : ∀ hc : Coast g p, StateSpace.DensityPrimitive (.shore g hc) B)
      (M : Matrix ι ι ℝ) (hM : M.det ≠ 0)
      {ρ : deck p → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ)
      {σ : deck p →* (StateSpace A t ι ≃ᵢ StateSpace A t ι)}
      (hσ : ∀ γ x, (σ γ x).act M = (x.act M).act ((ρ γ).map Int.cast)) :
    Ready g B σ

end OAI.NumberTheory.Transcendence.PeriodBounds
