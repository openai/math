module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ModeSection

/-!
# Short-patch estimates for raw Cauchy gates

*Arithmetic estimates* H.4/K.3. TR.

Center the coordinate at the **second** endpoint q; thus the first (p)
is at `-δ`. The coordinate can already incorporate scaling.
A common disk sees a frame f with right inverse g. Work in operator norm
(in particular giving all bounds for unit inputs).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open Filter
open Real (exp)
open scoped Matrix.Norms.L2Operator

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

structure Patch (L a H : ℝ) (δ : ℂ) (f : ℂ → Matrix U V ℂ)
    (g : ℂ → Matrix V U ℂ) : Prop where
  pos : 0 < L
  lo : L⁻¹ ≤ a
  hi : a ≤ L
  short : ‖δ‖ ≤ a/4
  disk : ∀ z, ‖z‖ ≤ a →
    (AnalyticAt ℂ f z ∧ ‖f z‖ ≤ H) ∧
    (AnalyticAt ℂ g z ∧ ‖g z‖ ≤ H) ∧
    f z * g z = 1

namespace Patch

def patchBound (L H : ℝ) (d : ℕ) : ℝ :=
  (H + 1)^2 * exp ((11 + 2*L) * d)

variable (δ : ℂ) (f : ℂ → Matrix U V ℂ) (g : ℂ → Matrix V U ℂ) (d m : ℕ)

def band (z : ℂ) := dye d (expansion (fun w => g (w - δ))) (δ + z)

def phi (z : ℂ) := f z * band δ g d z

def shortfall (z : ℂ) := hor U m z * peel m (phi δ f g d) - phi δ f g d z

structure Readout (L a H : ℝ) (δ : ℂ) (f : ℂ → Matrix U V ℂ)
    (g : ℂ → Matrix V U ℂ) (d m : ℕ) : Prop where
  band_eq : ∀ z, band δ g d z = hor V d (δ + z) *
    peel d (fun w => g (w - δ) * hor U d w)
  start : peel d (fun w => phi δ f g d (w - δ)) = 1
  gate_eq : peel d (fun w => hor U m (w - δ) * peel m (phi δ f g d)) =
    gate d m δ (expansion (fun w => g (w - δ))) (expansion f)
  error : peel d (fun w => shortfall δ f g d m (w - δ)) =
    gate d m δ (expansion (fun w => g (w - δ))) (expansion f) - 1
  growth : ∀ z, ‖z‖ ≤ a →
    ‖band δ g d z‖ ≤ patchBound L H d ∧
    AnalyticAt ℂ (phi δ f g d) z ∧ ‖phi δ f g d z‖ ≤ patchBound L H d
  tail : ∀ z, ‖z‖ ≤ a / 2 →
    AnalyticAt ℂ (shortfall δ f g d m) z ∧
    ‖shortfall δ f g d m z‖ ≤ 2 * patchBound L H d / 2^m

end Patch

/-- Short-patch accuracy, with supporting estimates for normalized
and unnormalized applications. -/
structure Short : Prop where
  accuracy : ∀ L c : ℝ, ∀ᶠ c₁ : ℕ in atTop,
    ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
      {a H : ℝ} {δ : ℂ} {f : ℂ → Matrix U V ℂ} {g : ℂ → Matrix V U ℂ},
      Patch L a H δ f g → ∀ d : ℕ,
        ‖gate d (c₁*d) δ (expansion (fun w => g (w - δ))) (expansion f) - 1‖ ≤
          2 * (H + 1)^2 * exp (-c * d)
  readout : ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {L a H : ℝ} {δ : ℂ} {f : ℂ → Matrix U V ℂ} {g : ℂ → Matrix V U ℂ},
    Patch L a H δ f g → ∀ d m, Patch.Readout L a H δ f g d m
  extract : ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]
    {L a B : ℝ} {δ : ℂ} {f : ℂ → Matrix U V ℂ},
    0 < L → L⁻¹ ≤ a → ‖δ‖ ≤ a/4 →
    0 < B → (∀ z, ‖z‖ ≤ a/2 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ B) →
    ∀ d : ℕ, ‖peel d (fun w => f (w - δ))‖ ≤ B * exp (d * (1 + (L + 4)))

/-- Basic corroboration for packet readings. -/
structure PacketReading : Prop where
  multiply : ∀ {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {f : ℂ → Matrix U V ℂ} {g : ℂ → Matrix V W ℂ} {x : ℂ},
    AnalyticAt ℂ f x → AnalyticAt ℂ g x → AnalyticAt ℂ (fun z => f z * g z) x
  evaluation : ∀ {U : Type} [Fintype U] [DecidableEq U] (d) (x), AnalyticAt ℂ (hor U d) x
  columns : ∀ {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {f : ℂ → Matrix U V ℂ}, AnalyticAt ℂ f 0 → ∀ d (A : Matrix V W ℂ),
    peel d (fun z => f z * A) = peel d f * A

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
