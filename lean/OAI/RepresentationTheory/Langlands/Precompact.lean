module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.NumberTheory.Langlands.PeterWeyl

/-!
# Unitary representations with precompact orbits

Pass to the closure of the action to reuse compact group theory.
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "U" => E ≃ₗᵢ[ℂ] E

private def pair (u : U) : (E → E) × (E → E) := (u, u.symm)

local instance : TopologicalSpace (U) := .induced pair inferInstance

private theorem eval_lim {ι : Type*} {l : Filter ι} {u : ι → U} {f : E → E}
    (h : ∀ x, Tendsto (fun i => u i x) l (𝓝 (f x))) {v : ι → E} {x}
    (hv : Tendsto v l (𝓝 x)) : Tendsto (fun i => u i (v i)) l (𝓝 (f x)) := by
  apply (h x).congr_dist
  simpa using (tendsto_const_nhds (x := x)).dist hv

private theorem pair_closed : IsClosedEmbedding (pair (E := E)) where
  eq_induced := rfl
  injective _ _ h := LinearIsometryEquiv.ext (congrFun (congrArg Prod.fst h))
  isClosed_range := by
    rw [isClosed_iff_frequently]
    rintro ⟨f,g⟩ h
    let l : Filter (U) := comap pair (𝓝 (f,g))
    have : l.NeBot := comap_neBot_iff_frequently.mpr h
    have hp : Tendsto pair l (𝓝 (f,g)) := tendsto_comap
    rw [nhds_prod_eq] at hp
    have hf (x) : Tendsto (fun u : U => u x) l (𝓝 (f x)) := by
      have hh := tendsto_pi_nhds.mp hp.fst
      exact hh x
    have hg (x) : Tendsto (fun u : U => u.symm x) l (𝓝 (g x)) := by
      have hh := tendsto_pi_nhds.mp hp.snd
      exact hh x
    exact ⟨{
      toFun := f
      map_add' x y := tendsto_nhds_unique (hf (x+y)) (by simpa using (hf x).add (hf y))
      map_smul' c x := tendsto_nhds_unique (hf (c • x)) (by simpa using (hf x).const_smul c)
      invFun := g
      left_inv x := tendsto_nhds_unique (eval_lim hg (hf x)) (by simp)
      right_inv x := tendsto_nhds_unique (eval_lim hf (hg x)) (by simp)
      norm_map' x := tendsto_nhds_unique (hf x).norm (by simp) }, rfl⟩

private theorem tendsto_unitary {ι : Type*} {l : Filter ι} {f : ι → U} {u : U} :
    Tendsto f l (𝓝 u) ↔
      (∀ x, Tendsto (fun i => f i x) l (𝓝 (u x))) ∧
      ∀ x, Tendsto (fun i => (f i).symm x) l (𝓝 (u.symm x)) := by
  rw [pair_closed.tendsto_nhds_iff, nhds_prod_eq, tendsto_prod_iff', tendsto_pi_nhds, tendsto_pi_nhds]
  rfl

local instance : IsTopologicalGroup (U) where
  continuous_mul := continuous_iff_continuousAt.mpr fun p =>
    have h₁ := tendsto_unitary.mp (continuous_fst.tendsto p)
    have h₂ := tendsto_unitary.mp (continuous_snd.tendsto p)
    tendsto_unitary.mpr ⟨fun x => eval_lim h₁.1 (h₂.1 x), fun x => eval_lim h₂.2 (h₁.2 x)⟩
  continuous_inv := pair_closed.continuous_iff.mpr (continuous_swap.comp pair_closed.continuous)

local instance : T2Space (U) := pair_closed.t2Space

public theorem dense_finite_of_precompact {G : Type*} [Group G] [CompleteSpace E]
    (ρ : G →* U) (h : ∀ x, IsCompact (closure (range (fun g => ρ g x)))) :
    Dense {x | FiniteDimensional ℂ (Submodule.span ℂ (range (fun g => ρ g x)))} := by
  let S := ρ.range.topologicalClosure
  have : CompactSpace S := by
    change CompactSpace (S : Set (U))
    rw [← isCompact_iff_compactSpace]
    have hk := isCompact_univ_pi h
    apply (pair_closed.isCompact_preimage (hk.prod hk)).closure_of_subset
    rintro _ ⟨g, rfl⟩
    exact ⟨fun x _ => subset_closure ⟨g, rfl⟩,
      fun x _ => subset_closure ⟨g⁻¹, by dsimp only; rw [map_inv]; rfl⟩⟩
  have hc (x) : Continuous (fun s : S => S.subtype s x) :=
    continuous_iff_continuousAt.mpr fun s =>
      (tendsto_unitary.mp (continuous_subtype_val.tendsto s)).1 x
  refine (dense_finite_orbit _ hc).mono ?_
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  refine Submodule.finiteDimensional_of_le (S₂ :=
    Submodule.span ℂ (range (fun s => S.subtype s x))) (Submodule.span_mono ?_)
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨ρ g, ρ.range.le_topologicalClosure ⟨g,rfl⟩⟩, rfl⟩

end OAI.RepresentationTheory.Langlands
