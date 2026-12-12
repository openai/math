module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Cohomology
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Variation input for the Noether–Lefschetz distance theorem

We state exactly the period conditions needed of our approximation center.
* We do **not** require maximal rank on rational subspaces; semistability
  suffices.
* For quartics, transversality for arbitrary k-tuples need only hold at the
  center (we can argue it persists nearby by a compactness argument).
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface

open Function Module

namespace Deg

variable (n : Deg)

abbrev V := Fin n.b → ℝ
abbrev Target := Fin n.p → ℂ

def regularSlope (L : n.V →L[ℝ] n.Target) : Prop :=
  ∀ W : Submodule ℚ (Fin n.b → ℚ),
    2 * n.p * finrank ℚ W ≤ n.b * finrank ℝ
      (Submodule.span ℝ ((fun x ↦ L (fun i ↦ (x i : ℚ))) '' (W : Set (Fin n.b → ℚ))))

/-- First-order behavior of period equations near s₀. -/
structure LGood (s₀ : n.Space) (L : n.Space → n.V →L[ℝ] n.Target) : Prop where
  c1 : ContDiffAt ℝ 1 L s₀
  one : ∃ x : n.V, x ≠ 0 ∧ L s₀ x = 0 ∧
    Surjective (fun v ↦ fderiv ℝ L s₀ v x)
  quartic (hd : n.d = 4) (k : ℕ) (x : Fin k → n.V)
      (hi : LinearIndependent ℝ x) (hk : ∀ i, L s₀ (x i) = 0) :
    Surjective (fun v i ↦ fderiv ℝ L s₀ v (x i))
  period (i j) : L s₀ (Pi.single i 1) j ∈ KZ.periodField
  slope : n.regularSlope (L s₀)

/-- Parameterize the hyperplane class and intersection form on second
cohomology. We ask for a variation theorem with respect to such data: this
avoids the imports needed to state it with concrete choices. -/
structure Inter where
  h : ∀ s : n.Space, H2 (n.X s)
  B : ∀ s : n.Space, H2 (n.X s) →ₗ[ℝ] H2 (n.X s) →ₗ[ℝ] ℝ
  extendsPP : ∃ h₀ ∈ lattice n.PP, ∀ s, n.Good s → h s = n.ambient s h₀
  h_lattice : ∀ s, n.Good s → h s ∈ lattice (n.X s)
  h_hdg : ∀ s, n.Good s → h s ∈ hdg (n.X s)

  square : ∀ s, n.Good s → B s (h s) (h s) = n.d
  nonzero : ∀ s, n.Good s → cup2 (n.X s) (h s) (h s) ≠ 0
  by_cup : ∀ s, n.Good s → ∀ x y,
    cup2 (n.X s) x y = (B s x y / n.d) • cup2 (n.X s) (h s) (h s)

namespace Inter
variable {n} (P : n.Inter)

/-- An isomorphism of surface lattices preserving the marked data.
One can construct these by parallel transport, but we do not require this. -/
structure Move (s t : n.Space) where
  e : H2 (n.X s) ≃ₗ[ℝ] H2 (n.X t)
  integral (x) : e x ∈ lattice (n.X t) ↔ x ∈ lattice (n.X s)
  map_h : e (P.h s) = P.h t
  pairing (x y) : P.B t (e x) (e y) = P.B s x y

/-- For any integral primitive coordinates at the center, one can write
period equations satisfying all the requirements of `LGood`. -/
def Center (s : n.Space) : Prop :=
  ∀ (f : n.V →ₗ[ℝ] H2 (n.X s)),
    Injective f →
    LinearMap.range f = LinearMap.ker (P.B s (P.h s)) →
    (∀ i, f (Pi.single i 1) ∈ lattice (n.X s)) →
    ∃ L, n.LGood s L ∧
      ∀ᶠ t in 𝓝 s, n.Good t ∧
        ∃ T : P.Move s t, ∀ x, T.e (f x) ∈ hdg (n.X t) ↔ L t x = 0

end Inter
end Deg

/-- Assembly node, variation input. -/
def Variation : Prop :=
  ∀ (n : Deg) (P : n.Inter),
    (∀ s, n.Good s →
      finrank ℝ (H2 (n.X s)) = n.b + 1 ∧
      finrank ℂ (_ ⧸ filOne (n.X s)) = n.p) ∧
    (∀ s, n.Good s → ∀ t, n.Good t → Nonempty (P.Move s t)) ∧
    ∃ S, n.IsHilbert S ∧ ∀ s ∈ S, n.Good s ∧ P.Center s

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface
