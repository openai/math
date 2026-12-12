module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.HeatFlow

/-!
# *Arithmetic estimates* F.14: convergence in the ambient pad

Including fixed walk iterations as well as flows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy SurfaceEnergy.Heat Filter
open scoped Alphabet

namespace StateSpace

/-- Canonical restrictions. -/
abbrev viewbands [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]
    {X : Type} (f : X → StateSpace A t ι) (n : ℕ) :=
  fun x => (f x).rho n

structure BandConvergence [Digit] {A : Arena} {t : Therm}
    {ι : Type} [Finite ι]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (g : ConformalMetric S) {k : Kind} (p : k.Plane → S) (f : k.Plane → StateSpace A t ι) : Prop where
  initial_lip {K} (h : LipschitzWith K f) (n : ℕ) : LipschitzWith K (viewbands f n)
  initial : TendstoLocallyUniformly
    (fun n x => AmbientSpace.embed t (viewbands f n x)) (fun x => (f x).val) atTop
  walks {a : ℝ} (ha : 0 < a) (m : ℕ) : TendstoLocallyUniformly
    (fun n x => AmbientSpace.embed t (walk a m (viewbands f n) x))
    (fun x => (walk a m f x).val) atTop
  caps {s : ℝ} (hs : 0 ≤ s) (n x) :
    Arena.Caps t.l t.u (flow (viewbands f n) s x)
  uniform {s : ℝ} (hs : 0 ≤ s) :
    ∃ d : Depth S, ∀ n, d.Span g p (flow (viewbands f n) s)
  flows {s : ℝ} (hs : 0 ≤ s) : TendstoLocallyUniformly
    (fun n x => AmbientSpace.embed t (flow (viewbands f n) s x))
    (fun x => (flow f s x).val) atTop

end StateSpace

structure LimitCosts : Prop where
  convergence [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
      {ι : Type} [Finite ι]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {g : ConformalMetric S} {k : Kind} {p : k.Plane → S}
      (hp : Fleet k p) (hg : Fits k p g)
      {ρ : deck p → Matrix ι ι ℤ}
      {f : k.Plane → StateSpace A t ι} (hf : StateSpace.House g ρ f) :
    StateSpace.BandConvergence g p f

end OAI.NumberTheory.Transcendence.PeriodBounds
