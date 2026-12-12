module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.KnotRepair

/-!
# Vignettes in the quantum knot estimate
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL CAT Filter Topology
open scoped Alphabet unitInterval

open ThetaGates Repair Metric Set
open scoped UpperHalfPlane Matrix.Norms.Elementwise

local notation "𝔻" => ball (0:ℂ) 1

/-- Thermal details of drawing a loop. -/
class KnotDrawingEstimates : Prop where
  slide (l : Level) [InterpolationSystem] [Digit] (F : ThermalInput)
    [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] (n : ℕ) (D : ℝ)
    (j : l.F → Plane ℤ) :
    ∃ p, Valid l (l.slide j) p ∧ travel p (input l F n D) =
      loopKnot F n Bool D (fun f => red l.N (j f))
  draw (l : Level) [InterpolationSystem] [Digit] (F : ThermalInput)
    [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    {u : ℂ → l.Cloud} {a : Circle → l.Cloud} {s : Set l.Cloud}
    (h : DifferentiableOn ℂ u 𝔻) (t : Trace u a)
    (c : IsCompact s) (v : MapsTo u 𝔻 s) (b : range a ⊆ s) (g : ∀ y ∈ s, IsUnit y) :
    ∃ (p : ℂ → l.F → ComplexGL l.Wire) (q : Circle → l.F → ComplexGL l.Wire),
      (∀ z ∈ 𝔻, Valid l (u z) (p z)) ∧ (∀ z, Valid l (a z) (q z)) ∧
      Solves (fun z => travel (p z) (input l F n D)) (fun z => travel (q z) (input l F n D))
  zero (l : Level) [InterpolationSystem] [Digit] (F : ThermalInput)
    [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] (n : ℕ) (D : ℝ) :
    loopKnot F n Bool D (fun _ => red l.N 0) = input l F n D
  wide (l : Level) [InterpolationSystem] [Digit] (F : ThermalInput)
    [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (g : l.Cloud) (hg : IsUnit g) (r : ℝ) (hr : √(Real.log l.M) ≤ r)
    (tab : Tab g ((r * F.k)^2)) :
    Toll l F n D g (6*r)
  perturb (C : ℝ) (hC : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ᶠ k in atTop, holeRadius 2 k < C⁻¹ →
    ∀ (l : Level) [InterpolationSystem] [Digit] (F : ThermalInput)
      [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] (n : ℕ) (D : ℝ),
      0 ≤ D → F.k = k →
    ∀ {τ : ℍ} {β : Plane ℝ} {w : l.Half} (t : l.Fringe τ β w C),
      Toll l F n D (fun _ => l.warm τ β w) B ∧
      ∀ δ : l.F → ℂ, (∀ f, ‖δ f‖ ≤ holeRadius 2 k) →
        let d := fun f (_ : Bool) => t.sq (δ f)
        let m := fun f => ctrl (fun p => t.m p (δ f))
        let r := fun f => ctrl (fun p => l.relative τ β w p (δ f))
        l.Test d k C ∧ Toll l F n D (l.test d) B ∧ Toll l F n D m B ∧
        r = l.test d * m ∧ Toll l F n D r B

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
