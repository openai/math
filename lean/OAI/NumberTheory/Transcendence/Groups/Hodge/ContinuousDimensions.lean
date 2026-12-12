module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Separation.Lemmas

/-!
# Dimensions of continuously varying Hodge regions

The trace of each torus operator ranges over a countable set on a
continuous family. On a preconnected parameter space the trace is
constant, so the dimensions of the Hodge regions are constant.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Module

variable {n : Type} [DecidableEq n] [Fintype n]

variable {T : HT → GL n ℂ}

private lemma trace_hodgeProjector (h : Exhausts T) (s : Set (ℤ × ℤ)) :
    (hodgeProjector T s).trace = finrank ℂ (hodgeRegion T s) := by
  rw [← trace_toLin'_eq]
  exact LinearMap.IsProj.trace ⟨h.project_mem s, fun _ hx => hodgeProjector_of_mem hx⟩

private lemma finrank_hodgeRegion_eq_trace (h : Exhausts T) (s : Set (ℤ × ℤ)) :
    (finrank ℂ (hodgeRegion T s) : ℂ) =
      (exists_region_functional s).choose (fun t => (T t).val.trace) := by
  rw [← trace_hodgeProjector h]
  simp only [Matrix.trace, diag_apply, hodgeProjector, of_apply, ← map_sum]
  congr 1
  ext
  rw [Finset.sum_apply]

private lemma trace_eq_sum_hodgeSupport (h : Exhausts T) (t) :
    (T t).val.trace = ∑ i ∈ hodgeSupport T, hodgeChar i t * finrank ℂ (hodgeRegion T {i}) := by
  have e : (T t).val = ∑ i ∈ hodgeSupport T, hodgeChar i t • hodgeProjector T {i} := by
    refine ext_of_mulVec_single fun j => ?_
    conv_lhs => rw [← h.sum_projector (Pi.single j 1)]
    rw [mulVec_sum, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv := h.project_mem {i} (Pi.single j 1)
    rw [hodgeRegion_singleton] at hv
    rw [mem_hodgeSpace.mp hv, smul_mulVec]
  rw [e]
  simp_rw [trace_sum, trace_smul, trace_hodgeProjector h, smul_eq_mul]

variable {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]

lemma finrank_hodgeRegion_eq_of_continuous {U : S → HT → GL n ℂ}
    (h : ∀ s, Exhausts (U s))
    (hc : ∀ a, Continuous (fun s => (U s a).val))
    (x y : S) (r : Set (ℤ × ℤ)) :
    finrank ℂ (hodgeRegion (U x) r) = finrank ℂ (hodgeRegion (U y) r) := by
  apply Nat.cast_injective (R := ℂ)
  rw [finrank_hodgeRegion_eq_trace (h x), finrank_hodgeRegion_eq_trace (h y)]
  refine congrArg _ (funext fun a => ?_)
  have hr := isPreconnected_range (hc a).matrix_trace
  suffices c : (Set.range fun s => (U s a).val.trace).Countable by
    exact c.isTotallyDisconnected _ (Set.Subset.refl _) hr ⟨x,rfl⟩ ⟨y,rfl⟩
  let enum (pair : Σ d : Finset (ℤ × ℤ), (d → ℕ)) :=
    ∑ i ∈ pair.1.attach, hodgeChar i a * pair.2 i
  refine (Set.countable_range enum).mono ?_
  rintro _ ⟨s,rfl⟩
  dsimp only
  rw [trace_eq_sum_hodgeSupport (h s), ← Finset.sum_attach]
  exact ⟨⟨hodgeSupport (U s),fun i => finrank ℂ (hodgeRegion (U s) {i.val})⟩, rfl⟩


variable {K : IntermediateField ℚ ℂ} {X : S → RSys K HT n}
  (h : ∀ s, (X s).IsMHS id)
  (hc : ∀ a, Continuous (fun s => ((X s).T a).val))
  (x y : S)
include h hc

lemma finrank_F_eq_of_continuous (p : ℤ) :
    finrank ℂ ((X x).F id p) = finrank ℂ ((X y).F id p) :=
  finrank_hodgeRegion_eq_of_continuous (U := fun s => (X s).T)
    (fun s => (h s).exhausts) hc x y {i | p ≤ i.1}

lemma finrank_W_eq_of_continuous (w : ℤ) :
    finrank ℂ ((X x).W id w) = finrank ℂ ((X y).W id w) :=
  finrank_hodgeRegion_eq_of_continuous (U := fun s => (X s).T)
    (fun s => (h s).exhausts) hc x y {i | i.1 + i.2 ≤ w}

lemma finrank_inf_F_W_eq_of_continuous (p w : ℤ) :
    finrank ℂ ↥((X x).F id p ⊓ (X x).W id w) =
      finrank ℂ ↥((X y).F id p ⊓ (X y).W id w) := by
  have e := finrank_hodgeRegion_eq_of_continuous (U := fun s => (X s).T)
    (fun s => (h s).exhausts) hc x y ({i | p ≤ i.1} ∩ {i | i.1 + i.2 ≤ w})
  rw [hodgeRegion_inter, hodgeRegion_inter] at e
  exact e

end OAI.NumberTheory.Transcendence.Groups
