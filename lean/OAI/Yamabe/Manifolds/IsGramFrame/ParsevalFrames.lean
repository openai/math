module

public import OAI.Yamabe.Manifolds.Bundle.BundleMetric
public import OAI.Yamabe.Manifolds.Gram.Trace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-!
# Local Parseval frames; orthonormal bases
-/

public section

open Filter Topology Set
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle.SmoothFiberMetricWithin

variable {X V : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : VectorBundle X V} {g : X → Gram V} {n : ℕ∞} {s : Set X} {x : X}

/-- Extend a Parseval frame at a point to a local Parseval frame. -/
theorem extend_frame (hg : P.SmoothFiberMetricWithin n g s x)
    {ι : Type*} [Fintype ι] {b : ι → V} (hb : IsGramFrame (g x) b) :
    ∃ e : X → ι → V, e x = b ∧ (∀ i, P.SmoothSectionWithin n (fun y => e y i) s x) ∧
      ∀ᶠ y in 𝓝[insert x s] x, IsGramFrame (g y) (e y) := by
  let h₀ := (P.gram.frame x x).symm (g x)
  let h := fun y => P.gram.frame x y h₀
  have he : h x = g x := (P.gram.frame x x).apply_symm_apply _
  have hi (y) : IsGramIso h₀ (h y) (P.frame x y) := by
    simpa only [h, ContinuousLinearEquiv.symm_apply_apply] using P.isGramIso_frame x y (h y)
  have hh (y) : IsGram (h y) := (hi y).isGram_iff.mp hg.isGram_frame
  have hv : P.SmoothFiberMetricWithin n h s x := ⟨smoothSectionWithin_frame_apply smoothWithin_const, .of_forall hh⟩
  have hi₀ := hi x
  rw [he] at hi₀
  let b₀ := fun i => (P.frame x x).toContinuousLinearMap.inverse (b i)
  refine ⟨fun y i => (h y).transport (g y) (P.frame x y (b₀ i)), ?_, ?_, ?_⟩
  · funext i
    dsimp only
    rw [he, hg.isGram.transport_self]
    exact hi₀.self_apply_inverse _
  · exact fun _ => (hv.transport hg).clm_apply (smoothSectionWithin_frame_apply smoothWithin_const)
  · filter_upwards [hg.2] with y hy
    exact ((hb.map hi₀.inverse).map (hi y)).map ((hh y).transport hy)

theorem exists_local_frame (hg : P.SmoothFiberMetricWithin n g s x) :
    ∃ e : X → Fin (Module.finrank ℝ V) → V,
      (∀ i, P.SmoothSectionWithin n (fun y => e y i) s x) ∧
      ∀ᶠ y in 𝓝[insert x s] x, IsGramFrame (g y) (e y) := by
  obtain ⟨b, hb⟩ := hg.isGram.exists_frame
  obtain ⟨e, -, he⟩ := hg.extend_frame hb
  exact ⟨e, he⟩

end Yamabe.Manifolds.Bundle.SmoothFiberMetricWithin

namespace Yamabe.Manifolds.IsGramFrame

open Module

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] {g : Gram V} {b : ι → V}
  (hb : IsGramFrame g b)

include hb

theorem span_eq_top : Submodule.span ℝ (range b) = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [← hb.sum_repr x]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

variable (hn : finrank ℝ V = Fintype.card ι)

/-- A Parseval frame of the right size gives a basis. -/
noncomputable def basis : Basis ι ℝ V :=
  basisOfTopLeSpanOfCardEqFinrank b hb.span_eq_top.ge hn.symm

@[simp] theorem coe_basis : (hb.basis hn : ι → V) = b :=
  coe_basisOfTopLeSpanOfCardEqFinrank ..

theorem coord_basis (i : ι) (x : V) :
    (hb.basis hn).coord i x = g (b i) x := by
  classical
  conv_lhs => rw [← hb.sum_repr x]
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, show (hb.basis hn).coord i (b i) = 1 from by
      simpa using (hb.basis hn).repr_self_apply i i, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, show (hb.basis hn).coord i (b j) = 0 from by
      simpa [hj] using (hb.basis hn).repr_self_apply j i, smul_zero]
  · simp

include hn

theorem pair_basis [DecidableEq ι] (i j : ι) :
    g (b i) (b j) = if i = j then 1 else 0 := by
  rw [← hb.coord_basis hn]
  simpa [eq_comm] using (hb.basis hn).repr_self_apply j i

theorem diagonal_basis (i : ι) : g (b i) (b i) = 1 := by
  classical
  rw [hb.pair_basis hn, ite_eq_left rfl]

end Yamabe.Manifolds.IsGramFrame

end

end OAI
