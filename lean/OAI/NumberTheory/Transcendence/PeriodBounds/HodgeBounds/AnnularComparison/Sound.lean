module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Probe
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rings
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Step

/-!
# Annular comparisons for clients

*Arithmetic estimates* H8. Here the client-facing API for just experiment-distance
comparisons. In `PairedAnnuli.Echo`, `d θ` actual experiment
distances with gate taken at a phase sequence `θ` on the inner circle
of the **cover**, and `t` ideal tangent distance. Unnormalized (cloud units).
Works with no phase continuity assumption:

* Quantitative transfer of any upper bound holding through the cloud
  off phase sets of small measure (`echo.good`).
* Specialize when `d θ` depends continuously on the phase limit.
  Upper bound for t via RMS, conditioned phase on inner circle
  (or via `twirl`, with comparison to Places uniform in the cover degree).

All quantitative statements in terms of a single cloud-scale
growth estimate; see `Polished` and `loss`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Real Filter MeasureTheory Equiv Matrix
open OAI.Analysis.Harmonic (circleMeasure)
open scoped ENNReal OAI.Analysis.Harmonic Alphabet

namespace PairedAnnuli

structure Echo (b : PairedAnnuli) (F : ThermalInput) (d : (F.ι → Circle) → ℝ)
    (t r A : ℝ) : Prop where
  bound (θ) : d θ ≤ r
  /-- Good/bad sets. `s i` the bad phase set through the cloud. -/
  good {S₀ : ℝ} (hl : exp (-S₀) < b.c) (hs : S₀ ≤ b.S)
    (s : F.ι → Set Circle) {δ D R : ℝ}
    (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (small : ∀ᶠ i in F.b.U, (OAI.Analysis.Harmonic.circleMeasure (s i)).toReal ≤ δ)
    (hd : ∀ θ, (∀ᶠ i in F.b.U, θ i ∉ s i) → d θ ≤ D)
    (hr : ∀ θ, d θ ≤ R) :
    t ≤ D + √(factor b.c b.c' S₀ * δ) * R + b.loss A
  /-- RMS bound. May use `inside` or `twirl`. -/
  rms {d₀ : Circle → ℝ} (hc : Continuous d₀)
    (hd : ∀ θ, d θ = d₀ (limUnder F.b.U θ))
    {ν : Measure Circle} [IsProbabilityMeasure ν] (hn : b.SameBase ν) :
    t ≤ √(∫ z, d₀ z ^ 2 ∂ν) + b.loss A

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [OperatorBounds]

open Rect

/-- `r` for single external. -/
def rad (b : PairedAnnuli) {ι : Type} {C : PriceSystem ι} {E : Safe C.mood} (A : ℝ) (x : Hall C E) : ℝ :=
  2 * b.allowance A + 2 * dist (hallO C E) x

/-- `r` for rectangle. -/
def radRect (b : PairedAnnuli) {ι : Type} {C : PriceSystem ι} {E : Safe C.mood}
    (A : ℝ) (x xh xj : Hall C E) : ℝ :=
  let o := hallO C E
  b.rad A x + dist o xh + dist o xj

end PairedAnnuli

class Soundings : Prop extends OperatorBounds, ExitTheory where
  oneExt [Digit] {Y L H : Type} [Alphabet Y] [Alphabet L] [Alphabet H]
    {F : ThermalInput} (hl : FlagTests.FlagTemplateLaws F.C)
    (e : Y ≃ L × H)
    {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    {b : PairedAnnuli} {n : ℕ} {M S : Safe F.C.mood}
    {u : ∀ i, ℂ → GL (Rect.ax M (F.page n Y) S i) ℂ}
    {p : ∀ i, Perm (Rect.ax M (F.page n Y) S i)}
    {A : ℝ} (P : b.Polished F (Rect.ax M (F.page n Y) S) u A)
    (hc : Accurate F (Rect.ax M (F.page n Y) S) (fun i => (u i b.root).val) p)
    (hd : b.Deck F M (F.page n Y) S u 1) :
    let x := F.stepRead n e v w
    let o := hallO F.C M
    let s := hallO F.C S
    b.Echo F (fun θ => Rect.shift (P.phase θ) o x s)
      (Rect.tanShift p o x s) (b.rad A x) A
  rectangle [Digit] {Y L H : Type} [Alphabet Y] [Alphabet L] [Alphabet H]
    {F : ThermalInput} (hl : FlagTests.FlagTemplateLaws F.C)
    (e : Y ≃ L × H)
    {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    {a j : ℝ} (ha : 0 ≤ a) (hj : 0 ≤ j)
    {b : PairedAnnuli} {n : ℕ} {M S : Safe F.C.mood}
    {u : ∀ i, ℂ → GL (Rect.ax M (F.page n Y) S i) ℂ}
    {p : ∀ i, Perm (Rect.ax M (F.page n Y) S i)}
    {A : ℝ} (P : b.Polished F (Rect.ax M (F.page n Y) S) u A)
    (hc : Accurate F (Rect.ax M (F.page n Y) S) (fun i => (u i b.root).val) p)
    {g : ∀ i, Perm (M i)}
    (hd : b.Deck F M (F.page n Y) S u g) :
    let x := F.stepRead n e v w
    let xh := F.stepRead n e (a * v) (a * w)
    let xj := F.stepRead n e (j * v) (j * w)
    let o := hallO F.C M
    let s := hallO F.C S
    b.Echo F (fun θ => Rect.distance (P.phase θ) g o x xh xj s)
      (Rect.tanDistance p g o x xh xj s) (b.radRect A x xh xj) A

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
