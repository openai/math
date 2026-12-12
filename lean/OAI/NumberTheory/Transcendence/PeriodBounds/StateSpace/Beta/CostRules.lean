module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FiniteMonodromy

/-!
# Fee and cost rules

*Arithmetic estimates* §§D.1, D.5–6.

* `ScalePricing`, `PairPricing`: on a closed surface, hole and J identities
  under similarity and tensor (in the pure setting).
* `SurfaceCostRules`: split, grading. Same setting. Here `A.Spry` supplies
  purity on supported wires.
* `CircuitInequalities`, `Expo.DilationPricing`:
  split, grading and dilation with finite monodromy in primitive convention,
  including cusp allowance (cf. §E.9).

For an upstairs computation (costs via a fixed common finite cover),
`d` can be set to its degree. Set it to 1 for an ordinary cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped OAI.NumberTheory.Transcendence.Schanuel ENNReal

/-! ## Rules on closed surfaces -/

namespace Invoice

variable
  {X : Type*} [MetricSpace X] [WSpace X] [Space X]
  {Y : Type*} [MetricSpace Y] [WSpace Y] [Space Y]
  {Z : Type*} [MetricSpace Z] [WSpace Z] [Space Z]

variable (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Scaling. -/
structure Scale (d : ℕ) (i : X → Y) (r : ℝ) : Prop where
  hole {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P) (f : ι → X) :
    fee P (i ∘ f) / d = r ^ 2 * (fee P f / d)
  field {f : S → X} (hf : Hold f) :
    Hold (i ∘ f) ∧ cost (i ∘ f) / d = ENNReal.ofReal (r ^ 2) * (cost f / d)

/-- Tensor. -/
structure Pair (d : ℕ) (i : X → Y → Z) : Prop where
  hole {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P) (f : ι → X) (g : ι → Y) :
    fee P (fun j => i (f j) (g j)) / d = fee P f / d + fee P g / d
  field {f : S → X} {g : S → Y} (hf : Hold f) (hg : Hold g) :
    Hold (fun j => i (f j) (g j)) ∧
    cost (fun j => i (f j) (g j)) / d = cost f / d + cost g / d

/-- Does not increase costs. -/
structure Drop (d : ℕ) (i : X → Y) : Prop where
  hole {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P) (f : ι → X) :
    fee P (i ∘ f) / d ≤ fee P f / d
  field {f : S → X} (hf : Hold f) :
    Hold (i ∘ f) ∧ cost (i ∘ f) / d ≤ cost f / d

/-- Pair does not increase costs (summed on outputs). -/
structure Split (d : ℕ) (i : X → Y) (k : X → Z) : Prop where
  hole {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P) (f : ι → X) :
    fee P (i ∘ f) / d + fee P (k ∘ f) / d ≤ fee P f / d
  field {f : S → X} (hf : Hold f) :
    Hold (i ∘ f) ∧ Hold (k ∘ f) ∧
    cost (i ∘ f) / d + cost (k ∘ f) / d ≤ cost f / d

end Invoice

class ScalePricing.{u, v} : Prop where
  scale {X : Type u} {Y : Type v}
      [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      (i : X → Y) (hi : WMap i) {r : ℝ} (hr : 0 < r)
      (hd : ∀ x y, dist (i x) (i y) = r * dist x y)
      (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (d : ℕ) :
    Invoice.Scale S d i r

class PairPricing.{u, v, w} : Prop where
  pair {X : Type u} {Y : Type v} {Z : Type w}
      [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
      [WSpace Z] [Space Z] [DiskSpace Z] [PureSpace Z]
      (i : X → Y → Z) (hi : WMap₂ i)
      (hd : ∀ a b x y, dist (i a x) (i b y) ^ 2 = dist a b ^ 2 + dist x y ^ 2)
      (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (d : ℕ) :
    Invoice.Pair S d i

namespace Arena
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

structure Tray [Digit] (A : Arena)
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] (d : ℕ) : Prop where
  split (Q K : Type) [Alphabet Q] [Alphabet K] :
    Invoice.Drop S d (splitState : A (Q × K) → _) ∧
    Invoice.Split S d (splitQ : A (Q × K) → _) splitK
  grade {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      (e : X ≃ Q × K) :
    Invoice.Drop S d (fun x : A X => gradeQ e x ⊠ gradeK e x) ∧
    Invoice.Split S d (gradeQ e : A X → _) (gradeK e)

end Arena

class SurfaceCostRules : Prop where
  tray [Digit] (A : Arena) [A.Spry]
      (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (d : ℕ) :
    A.Tray S d

/-! ## Rules for monodromy and cusps -/

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

class CircuitInequalities : Prop where
  menu [Digit] (A : Arena) [A.Spry]
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} (Ω : Expo p) :
    A.Menu Ω
  packed [Digit] (A : Arena) [A.Spry]
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} (Ω : Expo p)
      {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      (e : X ≃ Q × K) {ρ} {f : T → A X} (hf : Ω.Tame ρ f)
      {τ} (hg : Ω.Tame τ (fun x => (Arena.gradeQ e (f x)) ⊠ (Arena.gradeK e (f x)))) :
    Ω.cash (fun x => (Arena.gradeQ e (f x)) ⊠ (Arena.gradeK e (f x))) ≤ Ω.cash f

class Expo.DilationPricing : Prop where
  cash_scale
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} (Ω : Expo p)
      {X Y : Type 1}
      [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      (i : X → Y) (hi : WMap i) {r : ℝ} (hr : 0 < r)
      (hd : ∀ x y, dist (i x) (i y) = r * dist x y)
      {ρ τ} {f : T → X} (hf : Ω.Tame ρ f) (hg : Ω.Tame τ (i ∘ f)) :
    Ω.cash (i ∘ f) = r ^ 2 * Ω.cash f

end OAI.NumberTheory.Transcendence.PeriodBounds
