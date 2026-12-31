module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read.Orbit

/-!
# Boundary laws on states at infinity

Further statements on the archimedean model:
P2 localu Prop. state-r and Cor. tie. See also `Read.typical`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open MeasureTheory.Langlands

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable [AtInfinity D]
open Real (exp)
variable (F : RealField D G) (c : ℝ → G)

/-- The kernel in Eq12 (only for t ≠ 0). -/
def rawK (t : ℝ) (l : kerTime D) (x y : G) :=
  F.tap x y (addr (-t) l) * max 1 (exp t)

/-- Density at t = 0, possibly ∞ (not claiming an atom). -/
def tie (l : kerTime D) (x y : G) : ℝ≥0∞ :=
  ((ENNReal.ofReal (F.cost x y l))^F.n)⁻¹

def weighted (t : ℝ) (l : kerTime D) (x y : G) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-t/2) * hat F c t l x y)

/-- Kernel properties, before averaging. -/
structure RawResult : Prop where
  density (s r τ : ℝ) (ne : s - r - τ ≠ 0) (l : kerTime D) (x y : G) :
    F.density (exp s) (exp r) x y (addr τ l) =
      min (exp s) (exp τ * exp r) * rawK F (s-r-τ) l x y
  positive {t : ℝ} : t ≠ 0 → ∀ l x y, 0 < rawK F t l x y
  continuousOn : ContinuousOn
    (fun p : ℝ × kerTime D × G × G => rawK F p.1 p.2.1 p.2.2.1 p.2.2.2) {p | p.1 ≠ 0}
  gauge (t l a x y) : rawK F t l (a*x) (a*y) = rawK F t l x y
  reverse (t l x y) : rawK F t l x y = rawK F (-t) l⁻¹ y x
  far (ε : ℝ) (hε : 0 < ε) : ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → ∀ l x y, |rawK F t l x y - 1| < ε
  near (l x y) : Tendsto (fun t => ENNReal.ofReal (rawK F t l x y)) (𝓝[≠] 0) (𝓝 (tie F l x y))
  phase {t : ℝ} (ne : t ≠ 0) (l x y) : hat F c t l x y = rawK F t l (c t * x) y

variable [IsTopologicalGroup G] [CompactSpace G]
variable [MeasurableSpace G] [BorelSpace G]

/-- Ball mass is uniformly little-o(rⁿ). Also the Hausdorff measure
claim stated directly using countable covers and diameter bounds,
so as not to need a bundled metric quotient (we use representatives). -/
structure Thin : Prop where
  little (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Icc 0 δ, ∀ x,
    haarProb G {y | F.cost x y 1 ≤ r} ≤ ENNReal.ofReal ε * (ENNReal.ofReal r)^F.n
  hausdorff (A : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (S : ℕ → Set G) (r : ℕ → ℝ),
    (⋃ i, S i) = univ → (∀ i, r i ∈ Icc 0 δ) →
    (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, F.cost x y 1 ≤ r i) →
    ENNReal.ofReal A ≤ ∑' i, (ENNReal.ofReal (r i))^F.n

/-- Norms on every row and column. -/
def Both (f : G → G → ℝ≥0∞) (a : ℝ≥0∞) : Prop :=
  (∀ x, ∫⁻ y, f x y ∂haarProb G = a) ∧
  (∀ y, ∫⁻ x, f x y ∂haarProb G = a)

/-- Boundary result to go with `HatResult`. -/
structure Boundary : Prop extends RawResult F c, Thin F where
  means {t : ℝ} (ne : t ≠ 0) (l) : Both (fun x y => ENNReal.ofReal (rawK F t l x y)) 1
  antitone (l x y) : AntitoneOn (fun t => weighted F c t l x y) (Ioi 0)
  limit_pos (l x y) : Tendsto (fun t => weighted F c t l x y) (𝓝[>] 0) (𝓝 (tie F l x y))
  total (l) : Both (tie F l) 1
  /-- The difference here is absolute by monotonicity. -/
  error {t : ℝ} (ht : 0 < t) (l) :
    Both (fun x y => tie F l x y - weighted F c t l x y) (1 - ENNReal.ofReal (exp (-t/2)))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read
