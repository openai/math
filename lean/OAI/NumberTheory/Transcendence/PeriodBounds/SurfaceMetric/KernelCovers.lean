module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckModels
public import Mathlib.GroupTheory.Index

/-!
# Compactification and kernel covers — assembly spec

`Hoist`:

* Regular covers (or more generally covers with countable fibers) can be
  made holomorphic. Universal cover.
* `Cap` (compactification by finitely many punctures) goes up finite-sheeted covers.
  Prolongation of proper holomorphic maps to any given compactifications, with
  preimage of the interior precisely the interior.
* Finite-sheeted intermediate covers of a regular cover — `Roof` — for any
  finite-index normal subgroup; factorization, capped deck action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Set

class Hoist : Prop where
  surface_cover
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {E : Type} [TopologicalSpace E] {p : E → S} :
    IsCoveringMap p → (∀ x, (p ⁻¹' {x}).Countable) →
    ∃ _ : ChartedSpace ℂ E, IsSurface E ∧ Hol p
  surface_cover_reg
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {E : Type} [TopologicalSpace E] {p : E → S} :
    Reg p → ∃ _ : ChartedSpace ℂ E, IsSurface E ∧ Hol p
  universal (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [ConnectedSpace S] :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : ChartedSpace ℂ U) (p : U → S),
      IsSurface U ∧ SimplyConnectedSpace U ∧ Reg p ∧ Hol p
  cap_dense
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      (c : Cap S) : DenseRange c.ι
  cap_conn
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [ConnectedSpace S] (c : Cap S) : ConnectedSpace c.X
  cap_id
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [CompactSpace S] : Nonempty (Cap S)
  cap_cover
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} :
    Hol p → IsCoveringMap p → (∀ x, (p ⁻¹' {x}).Finite) →
    Nonempty (Cap S) → Nonempty (Cap T)
  prolong
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {b : T → S} :
    Hol b → IsProperMap b → ∀ (a : Cap T) (c : Cap S), ∃! z, Prolong a c b z
  prolong_finite
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {b : T → S} {a : Cap T} {c : Cap S} {z : a.X → c.X} :
    FiniteHol b → Prolong a c b z → FiniteHol z
  prolong_degree
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [ConnectedSpace S] {b : T → S} {a : Cap T} {c : Cap S} {z : a.X → c.X} :
    FiniteHol b → Prolong a c b z → fiberDegree z = fiberDegree b
  kernel_roof
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : U → S} :
    Reg p → Hol p → Nonempty (Cap S) →
    ∀ (N : Subgroup (deck p)), N.Normal → N.FiniteIndex → ∃ r : Roof p, r.ψ.ker = N
  small_roof
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : U → S} :
    Reg p → Hol p → Nonempty (Cap S) →
    ∀ (N : Subgroup (deck p)), N.FiniteIndex → ∃ r : Roof p, r.ψ.ker ≤ N
  q_iff
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : U → S} :
    Reg p → ∀ (r : Roof p) x y, r.q x = r.q y ↔ ∃ γ ∈ r.ψ.ker, γ.val x = y
  factor
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : U → S} :
    Reg p → ∀ (r s : Roof p), r.ψ.ker ≤ s.ψ.ker →
    ∃ f : r.T → s.T, FiniteHol f ∧ Reg f ∧ (∀ x, f (r.q x) = s.q x) ∧
      (∀ y, s.b (f y) = r.b y)
  bar
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : U → S} (r : Roof p) :
    ∃ α : deck r.b →* (r.cap.X ≃ₜ r.cap.X), (∀ γ, Hol (α γ)) ∧
      (∀ γ y, α γ (r.cap.ι y) = r.cap.ι (γ.val y))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
