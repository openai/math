module
public import OAI.Yamabe.TorusCap.SpectrumFiniteProjections

namespace OAI

/-!
# Spectral decomposition from finite blocks

We avoid packet constructions, e.g. picking a half-lattice for Hartley
pairs: instead we have multipliers realizing arbitrary spectral projections
on blocks, and singleton projections already suffice to prove global density
of the eigenvectors' span.
-/

namespace Yamabe.TorusCap.Spectrum
public noncomputable section

open scoped RealInnerProductSpace

variable {ι E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `E`: trace space; `b`: mode block evaluation; `A`: block family of
a possibly unbounded operator; `pi`: spectral projections by multiplier. -/
structure Decomposition (b : ι → E →L[ℝ] V) (A : ι → V →L[ℝ] V) where
  ext : ∀ {x y}, (∀ k, b k x = b k y) → x = y
  symm : ∀ k, (A k).IsSymmetric
  pi : Set ℝ → E →L[ℝ] E
  block : ∀ s k x, b k (pi s x) = spectralProjection (A k) s (b k x)
  inner : ∀ s x y, ⟪pi s x, y⟫ = ⟪x, pi s y⟫

namespace Decomposition

variable {b : ι → E →L[ℝ] V} {A : ι → V →L[ℝ] V}
variable (d : Decomposition b A)

lemma idemp (s) (x) : d.pi s (d.pi s x) = d.pi s x :=
  d.ext fun k => by rw [d.block, d.block, spectralProjection_self]

lemma eigen {x : E} {μ : ℝ}
    (hx : ∀ k, A k (b k x) = μ • b k x) (s : Set ℝ) [Decidable (μ ∈ s)] :
    d.pi s x = if μ ∈ s then x else 0 := by
  refine d.ext fun k => ?_
  rw [d.block, spectralProjection_eigen (d.symm k) (hx k)]
  split
  · rfl
  · rw [map_zero]

lemma singleton (μ : ℝ) (x : E) (k : ι) :
    A k (b k (d.pi {μ} x)) = μ • b k (d.pi {μ} x) := by
  rw [d.block, apply_spectralProjection_singleton (d.symm k)]

include d in
lemma eq_zero (x : E) (h : ∀ v : E, ∀ μ : ℝ,
    (∀ k, A k (b k v) = μ • b k v) → ⟪v, x⟫ = 0) : x = 0 := by
  have hp μ : d.pi {μ} x = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← d.inner, d.idemp]
    exact h _ μ (d.singleton _ _)
  refine d.ext fun k => ?_
  rw [map_zero]
  have hall (y : V) : ⟪y, b k x⟫ = 0 := by
    refine eigen_induction (d.symm k) y ?_ ?_
    · intro v μ hv
      rw [← spectralProjection_yes (d.symm k) hv (Set.mem_singleton μ), inner_spectralProjection,
        ← d.block, hp, map_zero, inner_zero_right]
    · intro v w hv hw; rw [inner_add_left, hv, hw, add_zero]
  exact inner_self_eq_zero.mp (hall _)

variable [CompleteSpace E]

include d in
lemma closed_of_eigen (K : Submodule ℝ E) (hK : IsClosed (K : Set E))
    (h : ∀ v : E, ∀ μ : ℝ, (∀ k, A k (b k v) = μ • b k v) → v ∈ K)
    (x : E) : x ∈ K := by
  have : CompleteSpace K := hK.completeSpace_coe
  have htop : K = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro z hz
    exact d.eq_zero z (fun v μ hv => hz v (h v μ hv))
  rw [htop]
  exact Submodule.mem_top

include d in
lemma clm_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : E →L[ℝ] F)
    (h : ∀ v : E, ∀ μ : ℝ, (∀ k, A k (b k v) = μ • b k v) → f v = g v) :
    f = g := by
  refine ContinuousLinearMap.ext fun x => sub_eq_zero.mp ?_
  exact d.closed_of_eigen (f - g).ker (f - g).isClosed_ker
    (fun v μ hv => sub_eq_zero.mpr (h v μ hv)) x

end Decomposition

variable [CompleteSpace E]

lemma span_proj (s : Set E) (P : E →L[ℝ] E)
    (hinner : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫)
    (hmem : ∀ x ∈ s, P x = x)
    (hrange : ∀ x, P x ∈ (Submodule.span ℝ s).topologicalClosure) :
    (Submodule.span ℝ s).topologicalClosure.starProjection = P := by
  have hK : (Submodule.span ℝ s).topologicalClosure ≤ (P - 1).ker :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (fun x hx => sub_eq_zero.mpr (hmem x hx))) (P - 1).isClosed_ker
  refine ContinuousLinearMap.ext fun x =>
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hrange x) ?_
  intro y hy
  have : P y = y := sub_eq_zero.mp (hK hy)
  rw [inner_sub_left, hinner, this, sub_self]

lemma Decomposition.intrinsic {b : ι → E →L[ℝ] V} {A : ι → V →L[ℝ] V} (d : Decomposition b A)
    (s : Set ℝ) :
    (Submodule.span ℝ {x : E | ∃ μ ∈ s,
      ∀ k, A k (b k x) = μ • b k x}).topologicalClosure.starProjection = d.pi s := by
  classical
  let K := (Submodule.span ℝ {x : E | ∃ μ ∈ s,
    ∀ k, A k (b k x) = μ • b k x}).topologicalClosure
  apply span_proj _ _ (d.inner s)
  · rintro x ⟨μ, hμ, h⟩
    rw [d.eigen h s, ite_eq_left hμ]
  · suffices ∀ x, x ∈ K.comap (d.pi s).toLinearMap from this
    apply d.closed_of_eigen _ ((Submodule.isClosed_topologicalClosure _).preimage
      (d.pi s).continuous)
    intro x μ hx
    change d.pi s x ∈ K
    rw [d.eigen hx]
    split
    · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨μ, ‹_›, hx⟩)
    · exact K.zero_mem

end
end Yamabe.TorusCap.Spectrum

end OAI
