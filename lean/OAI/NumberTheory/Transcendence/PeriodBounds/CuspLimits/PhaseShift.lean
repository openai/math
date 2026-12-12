/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.HigherShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SiteGates

/-!
# Shift with varying phase parameters
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison
namespace Iris
open GateCosts
open scoped Alphabet

abbrev Frame (F : ThermalInput) (n : ℕ) := F.J × Spot F n

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  {n : ℕ} {X Q : Type} [Alphabet X]
  [Fintype X]
  [Fintype Q] [DecidableEq Q] [Nonempty Q] [F.Admit Q]

abbrev gate (z : Frame F n → X → ℂ) (w : Frame F n → Q → ℂ) :=
  fun j : F.J => mail (verse (localize (fun s => z (j,s))) (fun s => w (j,s)))

abbrev color (z : Frame F n → X → ℂ) (w : Frame F n → Q → ℂ)
    (u : ℝ) (x : F.room (F.old X)) :=
  (optic F X Q n).fee (x ⊠ frost F Q u) (gate z w)

structure Lens (z : Frame F n → X → ℂ) (w : Frame F n → Q → ℂ) (c d : ℝ) :
    Prop where
  ceiling : GateCosts.Ceiling (gate z w) n (2*(c*d))
  usable : (optic F X Q n).Usable (gate z w)
  lower (u x) (h : LowerHere x u) :
    color z w u x ≤ 8*c*d
  move (x) (u : ℝ) (s : ℝ≥0) {p : Slide F n X} {l r} (h : Shot p l r)
    {Y : Type} {f : X → Y} (hf : Records p f) (hz : ∀ t, Refines f (z t)) :
    color z w (u+s) (r.flow s x) ≤ color z w u x
  shift (a : F.A X) (l : ℝ) (h : Lower l a) (s : ℝ≥0)
    {Y : Type} {f : X → Y} (hz : ∀ t, Refines f (z t)) :
    color z w (l+s) (F.R.embed ((F.A.readRay f).flow s a)) ≤ 8*c*d ∧
    color z w (l+s) (F.R.embed a) ≤ 8*c*d + 2*s*√(shannon f)

end Iris

open Iris GateCosts
open scoped Alphabet

def Lenses : Prop :=
  ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
   (n : ℕ) (X Q : Type) [Alphabet X] [Fintype X]
   [Fintype Q] [DecidableEq Q] [Nonempty Q] [F.Admit Q]
   (z : Frame F n → X → ℂ) (w : Frame F n → Q → ℂ) (c d : ℝ),
   0 ≤ c → 0 ≤ d → (∀ t x, ‖z t x‖ ≤ c) →
   (∀ t q, ‖w t q‖ ≤ d) → (∀ t, EvenList (w t)) → Lens z w c d

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
