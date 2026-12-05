module

public import OAI.Yamabe.Manifolds.Space.Smoothness
import OAI.Yamabe.Manifolds.Parametric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace OAI

/-!
# Smoothness to a normed space, in terms of Parametric

A few characterization lemmas that may be used for low-level work with
the parametric component of `Space`. In particular,

* `smoothAt_param_iff`: smoothness of a map on `Param P × E` to a normed `F`
  is exactly continuous-in-parameter spatial smoothness (`Parametric`).
* `smoothWithin_right_iff`: smoothness of a map on `X × E` to `F` in terms of
  local representatives on `band X × (ambient X × E)`.

This file is low level; it doesn't depend on `Space.Basic`.
-/

open Set Filter
open scoped Topology

public section
namespace Yamabe.Manifolds
open Space

variable {X P E F : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ∞}

theorem fits_into_norm_iff {f : X → F} {s : Set X} {x : X} (hx : x ∈ s) :
    Fits n f s x ↔
      ∀ k : ℕ, ↑k ≤ n →
        ∃ g : parameters X → ambient X → F, Parametric k g (parameter x) (embedding x x) ∧
          ∀ᶠ y in 𝓝[s] x, g (parameter y) (embedding x y) = f y := by
  refine ⟨fun hf => hf.chart, fun h => ⟨?_, ?_, h⟩⟩
  · obtain ⟨g, hg, he⟩ := h 0 (by simp)
    have hc : ContinuousAt (fun y => g (parameter y) (embedding x y)) x := by
      apply hg.continuousAt.comp (f := fun y => (parameter y, embedding x y))
      exact continuous_parameter.continuousAt.prodMk (continuousAt_embedding x)
    exact hc.continuousWithinAt.congr_of_eventuallyEq
      (he.mono fun _ he => he.symm) (he.self_of_nhdsWithin hx).symm
  · exact ⟨fun _ => parameter (0:F),
      Eventually.of_forall fun _ => continuousAt_const, Eventually.of_forall fun _ => rfl⟩

theorem smoothWithin_into_norm_iff {f : X → F} {s : Set X} {x : X} :
    SmoothWithin n f s x ↔
      ∀ᶠ y in 𝓝[insert x s] x, ∀ k : ℕ, ↑k ≤ n →
        ∃ g : parameters X → ambient X → F, Parametric k g (parameter y) (embedding y y) ∧
          ∀ᶠ z in 𝓝[insert x s] y, g (parameter z) (embedding y z) = f z := by
  refine ⟨fun h => ?_, fun h => ⟨?_⟩⟩
  · filter_upwards [eventually_mem_nhdsWithin, h.test] with y hy
    exact (fits_into_norm_iff hy).mp
  · filter_upwards [eventually_mem_nhdsWithin, h] with y hy
    exact (fits_into_norm_iff hy).mpr

theorem fits_right_iff {f : X × E → F} {s : Set (X × E)} {x : X × E} (hx : x ∈ s) :
    Fits n f s x ↔
      ∀ k : ℕ, ↑k ≤ n →
        ∃ g : parameters X → ambient X × E → F, Parametric k g (parameter x.1) (embedding x.1 x.1, x.2) ∧
          ∀ᶠ y in 𝓝[s] x, g (parameter y.1) (embedding x.1 y.1, y.2) = f y := by
  rw [fits_into_norm_iff hx]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  constructor
  · rintro ⟨g, hg, he⟩
    change Parametric k (P := parameters X × E) g (parameter x.1, 0) _ at hg
    exact ⟨_, hg.reparam (φ := fun p => (p, 0)) (Eventually.of_forall fun _ =>
      continuousAt_id.prodMk continuousAt_const), he⟩
  · rintro ⟨g, hg, he⟩
    exact ⟨_, hg.reparam (φ := fun p : parameters X × E => p.1) (q := (parameter x.1, 0))
      (Eventually.of_forall fun _ => continuousAt_fst), he⟩

theorem smoothWithin_right_iff {f : X × E → F} {s : Set (X × E)} {x : X × E} :
    SmoothWithin n f s x ↔
      ∀ᶠ y in 𝓝[insert x s] x, ∀ k : ℕ, ↑k ≤ n →
        ∃ g : parameters X → ambient X × E → F, Parametric k g (parameter y.1) (embedding y.1 y.1, y.2) ∧
          ∀ᶠ z in 𝓝[insert x s] y, g (parameter z.1) (embedding y.1 z.1, z.2) = f z := by
  refine ⟨fun h => ?_, fun h => ⟨?_⟩⟩
  · filter_upwards [eventually_mem_nhdsWithin, h.test] with y hy
    exact (fits_right_iff hy).mp
  · filter_upwards [eventually_mem_nhdsWithin, h] with y hy
    exact (fits_right_iff hy).mpr

section
variable {f : Param P × E → F} {s : Set (Param P × E)} {x : Param P × E}

theorem fits_param_iff (hx : x ∈ s) :
    Fits n f s x ↔
      ∀ k : ℕ, ↑k ≤ n →
        ∃ g : Param P → E → F, Parametric k g x.1 x.2 ∧
          ∀ᶠ y in 𝓝[s] x, g y.1 y.2 = f y := by
  rw [fits_right_iff hx]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  constructor
  · rintro ⟨g, hg, he⟩
    have harg : Parametric k (fun _ z => (embedding x.1 x.1, z)) x.1 x.2 := Parametric.const.prodMk Parametric.id
    change Parametric k (P := Param P) g x.1 _ at hg
    exact ⟨_, hg.comp (f := fun _ z => (embedding x.1 x.1, z)) harg, he⟩
  · rintro ⟨g, hg, he⟩
    have harg : Parametric k (fun _ z => z.2) x.1 (embedding x.1 x.1, x.2) :=
      Parametric.of_contDiff contDiff_snd
    have := hg.comp (f := fun _ z => (z : ambient (Param P) × E).2)
      (x := (embedding x.1 x.1, x.2)) harg
    exact ⟨_, this, he⟩

theorem smoothWithin_param_iff :
    SmoothWithin n f s x ↔
      ∀ᶠ y in 𝓝[insert x s] x, ∀ k : ℕ, ↑k ≤ n →
        ∃ g : Param P → E → F, Parametric k g y.1 y.2 ∧
          ∀ᶠ z in 𝓝[insert x s] y, g z.1 z.2 = f z := by
  refine ⟨fun h => ?_, fun h => ⟨?_⟩⟩
  · filter_upwards [eventually_mem_nhdsWithin, h.test] with y hy
    exact (fits_param_iff hy).mp
  · filter_upwards [eventually_mem_nhdsWithin, h] with y hy
    exact (fits_param_iff hy).mpr

theorem smoothAt_param_iff :
    SmoothAt n f x ↔ Parametric n (fun q y => f (q, y)) x.1 x.2 := by
  rw [SmoothAt, smoothWithin_param_iff, insert_eq_of_mem (mem_univ _)]
  simp_rw [nhdsWithin_univ]
  constructor
  · intro h
    refine Parametric.of_eventually_nat ?_
    filter_upwards [h] with z hz k hk
    obtain ⟨g, hg, he⟩ := hz k hk
    exact hg.congr he
  · intro h
    filter_upwards [h.eventually] with z hz k hk
    exact ⟨_, hz.mono hk, Eventually.of_forall fun _ => rfl⟩

end

end Yamabe.Manifolds

end

end OAI
