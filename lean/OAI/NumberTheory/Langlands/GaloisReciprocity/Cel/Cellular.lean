module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Tiles
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeCost
public import OAI.NumberTheory.Langlands.URep.Class.Invariants

/-!
# Target: explicit formula in cell modes (P8 §§24–25)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate

variable {L : Lab}


/-- Poles named by their principal parts (zero coefficient for regular points). -/
def Continues (d : ℝ) (S : Set Nat.Primes) (b : Quarters → ℂ)
    (M : Measure ℝ) : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ s : ℂ, 1 < s.re → HasSum
      (fun q : Quarters => if q.1 ∈ S then (0 : ℂ) else
        -(d : ℂ) * Real.log (q.1.val : ℝ) * b q * (q.1.val : ℂ) ^ (-(q.2.val : ℂ) * s))
      (F s)) ∧
    ∀ s : ℂ, 0 < s.re → ∃ H : ℂ → ℂ, AnalyticAt ℂ H s ∧
      let c : ℝ := if s.re = 1/2 then d * M.real {s.im} / (2 * π) else 0
      F =ᶠ[𝓝[≠] s] (fun z => c / (z-s) + H z) ∧ (c = 0 → F s = H s)

/-- The spectral measure controls the fixed short cost. -/
def cost (M : Mode L → Measure ℝ) (i : Mode L) : ℝ :=
  shortCost pulseStar (M i)

/-- The renormalized short cost in Γ modes. -/
def delta (M : Mode L → Measure ℝ) (X : UDual L.H) : ℝ :=
  if X = 1 then 0 else cost M (.ofDual X) - costStar

structure TensorEstimates (M : Mode L → Measure ℝ) : Prop where
  star : shortCoeff (M .scalar) 1 pulseStar = costStar
  nonneg X : 0 ≤ delta M X
  triangle {X Y T : UDual L.H} (h : 0 < (X.val * Y.val).mult T) :
    |√(delta M X) - √(delta M Y)| ≤ √(delta M T) ∧
    √(delta M T) ≤ √(delta M X) + √(delta M Y)
  real_factor {X Y T : UDual L.H} (h : X.val * Y.val = T.val)
      (hr : ∀ g, (Y.char g).im = 0) :
    |delta M T - delta M Y| ≤ delta M X
  cost_tensor {X Y T : UDual L.H}
      (hx : X ≠ 1) (hy : Y ≠ 1) (ht : T ≠ 1)
      (h : X.val * Y.val = T.val) :
    cost M (.ofDual T) ≤
    2 * (cost M (.ofDual X) + cost M (.ofDual Y)) - 3 * costStar

structure Release (E : (TimeGroup L.G → ℝ) → ℝ≥0∞)
    (S : Set Nat.Primes) (Λ : Quarters → Measure (L.G × L.G))
    (M : Mode L → Measure ℝ) (R : Mode L → ℝ → ℝ) : Prop where
  pair (i : Mode L) : IsSpectralPair S i.offset (fun q => i.coeff (Λ q)) (M i) (R i)
  residual i : ∃ b, HasBetaVariation S b (R i)
  strip i : ∃ r : ℂ → ℂ,
    AnalyticOnNhd ℂ r {s | |s.im| < 1 / 2} ∧ ∀ t : ℝ, r t = R i t
  bounds i t :
    let B := costBound * (cost M i + omissionWeight S + Real.log (2 + |t|))
    |R i t| ≤ B ∧ (M i) (Icc (t - 1) (t + 1)) ≤ ENNReal.ofReal B
  cost_finite i : Integrable (shortPower pulseStar) (M i)
  reflect (i j : Mode L) (h : j.unit = star i.unit) :
    (M i).map (fun t => -t) = M j
  energy (F) (h : IsSignal F) (hl : Reads L.label F) (hf : 0 ≤ F) :
    E F = charge (cmass M) (tiles (tint F))
  product {Y Z : Tiles L} : TileSet Y → TileSet Z →
    charge (cmass M) (tileMul Y Z) ≤ charge (cmass M) Y * charge (cmass M) Z
  idem {Y : Tiles L} : TileSet Y → tileMul Y Y = Y →
    (∃ i t, t ∈ (M i).support ∧ Y (i, t) ≠ 0) →
    1 ≤ charge (cmass M) Y
  mass (X : UDual L.H) (h : X ≠ 1) (t : ℝ) (ht : t ∈ (M (.wave X h)).support) :
    2 * π ≤ L.r * X.dim * (M (.wave X h)).real {t}
  center (X : UDual L.H) (h : X ≠ 1) (hx : HasRealType X)
      (ht : 0 ∈ (M (.wave X h)).support) :
    4 * π ≤ L.r * X.dim * (M (.wave X h)).real {0}
  tensor : TensorEstimates M
  poles (X : UDual L.H) (h : X ≠ 1) :
    Continues (L.r * X.dim) S (fun q => (Mode.wave X h).coeff (Λ q)) (M (.wave X h))

universe u

/-- Cell explicit formula from the mixed inequality. -/
def Cellular : Prop :=
  ∀ (L : Lab.{u}) (E : (TimeGroup L.G → ℝ) → ℝ≥0∞) S Λ,
    IsEnergy E → Mixed L.label E S Λ → S.Finite →
    ∃ M R, Release E S Λ M R

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
