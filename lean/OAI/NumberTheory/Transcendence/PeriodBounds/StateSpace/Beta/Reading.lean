module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Pricing

/-!
# Reading energy estimates

*Arithmetic estimates* §E.9. The grading assertion is in integral coordinates preserving
a block flag (the kernel). Here we make explicit the resulting inequality:

* start in arbitrary coordinates;
* have a frame making monodromy integral and preserving the
  indicated flag (quotient/kernel coordinates);
* read the grading there or after **another** flag-preserving coordinate
  change even if the latter does not preserve integrality.

Also record the energy bound, and the arithmetic for successive splittings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

open MeasureTheory MetricMesh

namespace Expo

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}

/-- Dirichlet energy (real; intended on finite-energy fields). -/
def dir (Ω : Expo p) {X : Type*} [MetricSpace X] (f : T → X) : ℝ :=
  rec (motive := fun _ => ℝ)
    (fun _ _ => (paste (dirichlet 1) p f).real Set.univ)
    (fun _ _ _ _ g _ ℓ _ _ _ _ => ∑' i, energy (g i) (f ∘ ℓ i) patch)
    Ω

/-- A tree of cost readings. -/
inductive Tally : ℝ → List ℝ → Prop
| leaf (x : ℝ) : Tally x [x]
| le {x y u} (h : y ≤ x) (t : Tally y u) : Tally x u
| split {x y z u v} (h : y + z ≤ x) (t : Tally y u) (s : Tally z v) : Tally x (u ++ v)

end Expo

class EnergyReading : Prop where
  bound {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
      (Ω : Expo p)
      {X : Type 1} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      {ρ : deck p →* (X ≃ᵢ X)} {B : Form X}
      (hB : B.Valid) (hm : ∀ γ, B.MapsTo B (ρ γ))
      {f} (hf : Equivariant ρ f) (hs : ∃ d, Ω.Span d f) :
    Ω.J B f ∈ Set.Icc 0 (2 * Ω.dir f)
  tally {x u} (t : Expo.Tally x u) : u.sum ≤ x
  graded [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
      (Ω : Expo p) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {f : T → StateSpace A t (ι ⊕ κ)} (hs : ∃ d, Ω.Span d f)
      (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hM : M.det ≠ 0)
      {ρ : deck p → Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hρ : IsIntegralRep ρ)
      (hf : ∀ γ : deck p, ∀ x,
        (f (γ.val x)).act M = ((f x).act M).act ((ρ γ).map Int.cast))
      (he : ∀ γ, (ρ γ).toBlocks₁₂ = 0)
      (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) (h : Matrix κ κ ℝ) (hh : h.det ≠ 0)
      (b : Matrix κ ι ℝ) :
    let v x := ((f x).act M).act (Matrix.fromBlocks g 0 b h)
    StateSpace.total Ω (fun x => (v x).gradeQ) + StateSpace.total Ω (fun x => (v x).gradeK) ≤
      StateSpace.total Ω f

end OAI.NumberTheory.Transcendence.PeriodBounds
