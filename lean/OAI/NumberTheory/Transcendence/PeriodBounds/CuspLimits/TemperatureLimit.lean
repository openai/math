/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CenterLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHoles

/-!
# Center and bottom temperature limit
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

open ThetaGates
open scoped Alphabet

universe u

namespace ThermalInput

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  {D : Type u} {c : Circle → D}

/-- Centers commute with bottom limit in room notation,
including reading specialization. Input is a fixed finite
partition in ThetaGates sense. -/
structure Basin (h : Partition c) : Prop where
  lim {A : F.sea.Reg}
    {x : D → (∀ j, Dome F.C F.Bin (A.obj j).val)}
    {p : D → F.sea.Lake A} (hp : ∀ d, F.sea.Lim (x d) (p d)) :
    F.sea.Lim (fun j => ThetaGates.center (fun ζ => x (c ζ) j)) (ThetaGates.center (fun ζ => p (c ζ)))
  paint {A : Reel F.sea.Reg} {m : ℕ}
    {x : D → (∀ j, Dome F.C F.Bin ((A.obj m).obj j).val)}
    {p : D → F.room A} (hp : ∀ d, F.Paint m (x d) (p d)) :
    F.Paint m (fun j => ThetaGates.center (fun ζ => x (c ζ) j)) (ThetaGates.center (fun ζ => p (c ζ)))
  read (n : ℕ) {X Y : Type} [Alphabet X] (f : D → X → Y) {l t : ℝ} (ht : l ≤ t) :
    F.Paint n
      (fun j => ThetaGates.center (fun ζ => F.meter n (f (c ζ)) (F.bottom j) l t))
      (F.R.embed (ThetaGates.center (fun ζ => F.A.shift (F.A.read (f (c ζ)) (t-l)) l)))

end ThermalInput

class TemperatureLimits : Prop where
  basin [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {D : Type u} {c : Circle → D} (h : Partition c) : F.Basin h
  simple {X : Type 1} [MetricSpace X]
    {D : Type u} {c : Circle → D} (h : Partition c) (b : D → X) :
    Simple (fun ζ => b (c ζ))

lemma ThetaGates.Voyage.partition {ι : Type} [Fintype ι]
    {τ β} {k R : ℝ} {x : ι → ℂ} (v : Voyage τ β k R x) :
    Partition v.knot :=
  ⟨v.knot_finite, fun d => (v.knot_meas (measurableSet_singleton d)).nullMeasurableSet⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
