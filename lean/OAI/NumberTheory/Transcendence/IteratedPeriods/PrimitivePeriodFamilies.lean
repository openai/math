module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LocalPeriodPresentation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticDisk
public import OAI.NumberTheory.Transcendence.IteratedPeriods.SystemRecipe
import OAI.NumberTheory.Transcendence.IteratedPeriods.PresentationContinuity

/-!
# Primitive families of period systems

A cohomology recipe gives the primitive families whose comparison matrices
satisfy the differential equation on analytic disks and whose conjugates
are described by the recipe.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups

variable {K : IntermediateField ℚ ℂ} {A : Type} [CommRing A] [Algebra K A]
    {T : Type} [TopologicalSpace T] {n : Type} [DecidableEq n] [Fintype n]

structure IsPrimitivePeriodFamily (R : SystemRecipe) (x : T → A →ₐ[K] ℂ) (X : T → RSys ⊤ HT n) : Prop where
  cont : Continuous (fun t => (X t).P.val)
  torus (a) : Continuous (fun t => ((X t).T a).val)
  fits : ∃ ω, IsHorizontalOnDisks x (fun t => (X t).P.val) ω
  conjugate (t u) (σ : GalC) (K' : IntermediateField ℚ ℂ) :
    Fixes σ qbar → (∀ a, σ (x t a) = x u a) → qbar ≤ K' → (∀ a, x t a ∈ K') →
    R.conjugate σ K' (X t) (X u)

def primitivePeriodFamilies (R : SystemRecipe) : PrimitivePeriodFamilies K :=
  ⟨IsPrimitivePeriodFamily R⟩

variable {R : SystemRecipe} {x : T → AffineComplexPoint K A} {X : T → RSys ⊤ HT n}

lemma LocalPeriodPresentation.continuous_entries (w : LocalPeriodPresentation (primitivePeriodFamilies R) x X)
    (hx : ∀ a, Continuous (fun t => x t a)) :
    Continuous (fun t => (X t).P.val) ∧ ∀ a, Continuous (fun t => ((X t).T a).val) := by
  obtain ⟨hp, ht⟩ := w.continuous_gl (fun h => ⟨IsPrimitivePeriodFamily.cont h, IsPrimitivePeriodFamily.torus h⟩) hx
  exact ⟨Units.continuous_val.comp hp, fun a => Units.continuous_val.comp (ht a)⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
