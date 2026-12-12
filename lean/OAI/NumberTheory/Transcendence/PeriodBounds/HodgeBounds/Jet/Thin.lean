module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Step
public import OAI.NumberTheory.Transcendence.Shared.TaylorShift
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The common thin-image lemma

Limits the rank cost of a Taylor increment for a normalized Cauchy
step. Vary the geometry on any analytic arc (includes varying phases
along lines); one image space works across all these directions. *Arithmetic estimates*
K.3.3. Covers even the extension by normalized formula through
collisions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems
open scoped _root_.Topology Matrix.Norms.L2Operator

def Thin : Prop :=
  ∀ {A G : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    [Group G] [Fintype G]
    (C : PuncturedLineData A) (F : Torsor C.B G) (fr : Kit C F),
  ∃ L : ℕ, ∀ (b : A →+* qbar), Ready C F fr b true →
  ∀ (σ : qbar →+* ℂ) {U : Type} [Fintype U] [DecidableEq U]
    (ρ : G →* Equiv.Perm U) (d m t : ℕ) (p₀ q₀ : F →+* ℂ),
  ∃ W : Submodule ℂ (U × Fin d → ℂ),
    Module.finrank ℂ W ≤ L * (1 + t) * Fintype.card U ∧
    ∀ p q : ℂ → F →+* ℂ,
      (∀ u, AnalyticAt ℂ (fun z => p z u) 0) →
      (∀ u, AnalyticAt ℂ (fun z => q z u) 0) →
      p 0 = p₀ → q 0 = q₀ →
      (∀ᶠ z in 𝓝 0, LinesUp C F b true σ (p z) ∧
        (∀ a, p z (origin C F a) = q z (origin C F a))) →
      let T := fun z => step C F fr σ ρ (p z) (q z) true d m
      AnalyticAt ℂ T 0 ∧
      (∀ i ∈ Set.Icc 1 t, ∀ v, (tcoeff T 0 i).mulVec v ∈ W) ∧
      ∀ z : ℂ, (∑ i ∈ Finset.Icc 1 t, z^i • tcoeff T 0 i).rank ≤
        L * (1 + t) * Fintype.card U

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
