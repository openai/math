module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.PolarizedVariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition

/-!
# Field estimates for grids (§G.9)

We collect just the part of the grid hypotheses used by the result
as `LineBudget`. Either pointwise or asymptotic hypotheses can be used:
there's a parameter `T : Filter α` (e.g. `⊤` for pointwise, or the
ultrafilter; low cost and the little-oh conclusion always use the ultrafilter).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel MovingFlags LimitStates CAT
open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped Topology UpperHalfPlane

variable [Digit] {α : Type} {B : Batch α} {t : Therm}

/-- Input bounds from the grid. -/
structure LineBudget (P : PairGauge) (K : LogScale B.U) (N : ℕ)
    (W : Square B t) (T : Filter α) : Prop where
  height : ∀ᶠ k in T, 1 ≤ K.height k
  node (i) : Grid.In N i → ∀ᶠ k in T, (W.raw i k).Maxwell
  rate (i j) : Grid.In N i → Grid.In N j →
    ∃ c, ∀ᶠ k in T,
      OrbitBound (pair (W.raw i k) (W.raw j k)) (Real.exp (c * K.height k))
  low (i j) : Grid.Diag N i j → P.LowCost K (W.raw i) (W.raw j)

/-- Nodes to use for pure weight `w`. -/
def line (W : Square B t) (k : α) (w : ℤ) (i : ℤ) : ComplexState (B.arena k) t Unit :=
  W.raw (i,w-i) k

/-- Uniform estimates at `k` on the family of all applicable variations. -/
def FieldBudget (N : ℕ) (W : Square B t) (d : ℕ) (k : α) (lip energy : ℝ) : Prop :=
  ∀ (n : Type) [DecidableEq n] [Fintype n], Fintype.card n ≤ d →
    ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S] (p : ℍ → S) (g : ConformalMetric S),
      Fleet .hyp p → Fits .hyp p g →
    ∀ (ρ : deck p → Matrix n n ℤ) (Q : Pairing n) (F : ℂ → Filtration n),
      PeriodFamily ρ Q F →
    ∀ w, (∀ (z : ℍ) i, Occurs (F z) i → Grid.In N (i,w-i)) →
      let y := field Q (line W k w) F
      Bill g ρ y lip energy ∧
        ∀ (z : ℍ) q A, IteratedPeriods.PolarizedFlagFrame Q (F z) q A →
          y z = (StateSpace.cfamily (line W k w ∘ q)).wire A

/-- *Arithmetic estimates* Theorem G.12: estimates on `field` from the grid. -/
def FieldEstimate : Prop :=
  ∀ [Digit] {α : Type} {B : Batch α} [∀ i, (B.arena i).FlagInterpolation] [∀ i, (B.arena i).Fold]
    [∀ i, (B.arena i).Spry] {t : Therm} {P : PairGauge}, Matches P →
    ∀ {K : LogScale B.U} {N : ℕ} {W : Square B t} {T : Filter α},
      LineBudget P K N W T → ∀ d,
        ∃ (C : ℝ) (e : α → ℝ), 0 < C ∧
          Tendsto (fun k => e k / (Real.log (K.height k) / K.height k)) B.U (𝓝 0) ∧
            ∀ᶠ k in T, FieldBudget N W d k (Real.exp (C * K.height k)) (e k)

/-- Specialization of hypotheses from a grid. -/
def GridInputs : Prop :=
  ∀ [Digit] [Arena.Facts] {α : Type} {B : Batch α}
    {t : Therm} {P : PairGauge} {K : LogScale B.U} {N : ℕ} {W : Square B t} {speed},
    Grid.Core P K N speed W →
      LineBudget P K N W B.U ∧
      (∀ {b}, Grid.All K N speed b W → (∀ k, 1 ≤ K.height k) → LineBudget P K N W ⊤)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
