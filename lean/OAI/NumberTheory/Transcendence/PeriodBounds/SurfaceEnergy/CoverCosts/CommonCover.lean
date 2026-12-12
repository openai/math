module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ChartLifts
public import Mathlib.GroupTheory.Index

/-!
# Choosing a common finite cover where mesh fields flatten out

Infrastructure for transferring closed-surface results from ordinary
maps to finite monodromy. Here just the geometry; cost version
separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh Set
open scoped NNReal

section
variable {ι U S : Type} [TopologicalSpace U] {q : U → S}

/-- Certificate for a common trivialization.
`r` goes from the topological regular cover `U` onto the finite
cover `T`. Here just record enough data to descend all fields whose
monodromy is trivial on `N` to ordinary maps on one common surface;
and to relate those maps face by face to their original descriptions.
In particular we don't require charts on the base or regular cover. -/
structure Tall (M : Mesh ι) (g : Cloth ι) (ℓ : ι → ℂ → U) (N : Subgroup (deck q))
    (d : ℕ) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] (r : U → T)
    (M' : Mesh (ι × Fin d)) (t : ι × Fin d → ℂ → T) : Prop where
  pos : 0 < d
  onto : Function.Surjective r
  fiber : ∀ x y, r x = r y → ∃ γ ∈ N, γ.val x = y
  sign : M'.neg = M.neg ∘ Prod.fst
  realizes : M'.Realizes (g ∘ Prod.fst) t
  plot : ∀ a : ι × Fin d, ∃ γ : deck q, EqOn (r ∘ γ.val ∘ ℓ a.1) (t a) patch

end

class Turret : Prop where
  choose
      {S : Type} [TopologicalSpace S] [T2Space S]
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S}
      {U : Type} [TopologicalSpace U] {q : U → S} {ℓ : ι → ℂ → U}
      (hp : M.Presents p) (hc : M.Closed) (hg : Cloth.Smooth g)
      (hq : Reg q) (hl : Lifts p q ℓ)
      (N : Subgroup (deck q)) [N.FiniteIndex] :
    ∃ (d : ℕ) (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T)
      (_ : IsSurface T) (_ : CompactSpace T)
      (r : U → T) (M' : Mesh (ι × Fin d)) (t : ι × Fin d → ℂ → T),
        Tall M g ℓ N d r M' t

namespace Tall

variable {ι U S : Type} [TopologicalSpace U] {q : U → S}
  {M : Mesh ι} {g : Cloth ι} {ℓ : ι → ℂ → U} {N : Subgroup (deck q)}
  {d : ℕ} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {r : U → T}
  {M' : Mesh (ι × Fin d)} {t : ι × Fin d → ℂ → T}
  (h : Tall M g ℓ N d r M' t)
  {X : Type*} [MetricSpace X] {ρ : deck q →* (X ≃ᵢ X)} {f : U → X} {F : T → X}

include h

theorem descend (hn : N ≤ ρ.ker) (hf : Equivariant ρ f) :
    ∃ F : T → X, ∀ x, F (r x) = f x := by
  obtain ⟨s, hs⟩ := h.onto.hasRightInverse
  refine ⟨f ∘ s, fun x => ?_⟩
  obtain ⟨γ, hγ, hy⟩ := h.fiber x (s (r x)) (hs _).symm
  rw [Function.comp_apply, ← hy, hf, show ρ γ = 1 from hn hγ]
  rfl

theorem branch (hf : Equivariant ρ f) (hF : ∀ x, F (r x) = f x) (a : ι × Fin d) :
    ∃ γ : deck q, EqOn (F ∘ t a) (ρ γ ∘ (f ∘ ℓ a.1)) patch := by
  obtain ⟨γ, hγ⟩ := h.plot a
  exact ⟨γ, fun z hz => (congrArg F (hγ hz)).symm.trans ((hF _).trans (hf γ _))⟩

/-- Same constant upstairs. -/
theorem lip {L : ℝ≥0} (hf : Equivariant ρ f) (hF : ∀ x, F (r x) = f x)
    (hl : FaceLip L (fun i => f ∘ ℓ i)) :
    FaceLip L (fun a => F ∘ t a) := by
  intro a z hz w hw
  obtain ⟨γ, hγ⟩ := h.branch hf hF a
  dsimp only
  rw [hγ hz, hγ hw]
  exact ((ρ γ).isometry.edist_eq _ _).trans_le (hl a.1 hz hw)

end Tall

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
