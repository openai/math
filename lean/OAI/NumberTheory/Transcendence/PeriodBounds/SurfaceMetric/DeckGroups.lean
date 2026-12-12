module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.GroupTheory.Index

/-!
# More on surfaces and deck groups

Instance: the model planes are simply connected. Also the trivial cap.

`Boarding`: additional assembly interface, including deck groups of
branched covers, and regular covers in a purely topological setting
(not necessarily surfaces).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Set Filter

instance (k : Kind) : SimplyConnectedSpace k.Plane := by
  cases k
  · exact inferInstanceAs (SimplyConnectedSpace ℂ)
  · exact inferInstanceAs (SimplyConnectedSpace UpperHalfPlane)

@[expose] def Cap.refl (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [CompactSpace S] : Cap S where
  X := S
  ι := id
  hol := contMDiff_id
  embed := .id
  finite := by simp

class Boarding : Prop where
  slc (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] :
    StronglyLocallyContractibleSpace S
  universal (S : Type) [TopologicalSpace S] [StronglyLocallyContractibleSpace S]
      [ConnectedSpace S] :
    ∃ (U : Type) (_ : TopologicalSpace U) (p : U → S), SimplyConnectedSpace U ∧ Reg p
  pi {U S : Type} [TopologicalSpace U] [TopologicalSpace S] [SimplyConnectedSpace U]
      {p : U → S} (hp : Reg p) (u : U) :
    ∃ e : FundamentalGroup S (p u) ≃* (deck p)ᵐᵒᵖ,
      ∀ γ, (e γ).unop.val u = (hp.cover.monodromy γ ⟨u, rfl⟩).val
  small {U S : Type} [TopologicalSpace U] [TopologicalSpace S] [T2Space S]
      {p : U → S} (hp : Reg p) (N : Subgroup (deck p)) [N.FiniteIndex] :
    ∃ (T : Type) (_ : TopologicalSpace T) (b : T → S) (q : U → T) (d : ℕ),
      T2Space T ∧ Reg b ∧ Reg q ∧ 0 < d ∧ (∀ x, (b ⁻¹' {x}).ncard = d) ∧
      (∀ x, b (q x) = p x) ∧ (∀ x y, q x = q y → ∃ γ ∈ N, γ.val x = y)
  deck_hol
      {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : T → S} :
    FiniteHol p → ∀ γ : deck p, Hol γ.val
  deck_finite
      {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : T → S} :
    FiniteHol p → Finite (deck p)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
