module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ModeSection
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree

/-!
# Vanishing supplement

TR. Horizon of a packet. For *Arithmetic estimates* K.3 and *p-adic Schanuel* §9.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
open SurfaceMetric

/-- Vanishing (value zero **and holomorphic**) of the divided packet,
at infinity of the affine line. -/
def Vanishing : Prop :=
  ∀ {V J : Type} [Fintype V] [DecidableEq V] (a s : ℂ) (d : ℕ) (B : Matrix (V × Fin d) J ℂ)
      (i j),
    HolAt (fun u : OnePoint ℂ => u.elim 0 fun w =>
      let z := (w - a) / s
      (z^d)⁻¹ * (hor V d z * B) i j) .infty

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
