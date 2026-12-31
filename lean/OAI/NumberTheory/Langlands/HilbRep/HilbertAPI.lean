module

public import OAI.NumberTheory.Langlands.Profile.Mean
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Bessel and its saturation: API

* `HilbRep.Bessel`: bound in terms of real finite orthonormal families.
* `HilbRep.HasWaves`: saturation test-sequences on a list, as used in
  fc:ht:saturation (Paper 2).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HilbRep

open Filter
open scoped Topology

attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (V : HilbRep (TimeGroup G))

/-- Real Hilbert–Schmidt bound. -/
def Bessel (p : Profile G) (cost : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι], ∀ ⦃e : ι → V⦄, Orthonormal ℝ e →
    ∑ i, ‖p.mean V (e i)‖ ^ 2 ≤ 4 * cost

/-- Wave tests approximating every group element on the indicated list,
priced at 1/4 the **real** dimension. -/
def HasWaves (Reg : Profile G → Prop) (cost : Profile G → ℝ)
    {ι : Type} [Fintype ι] (e : ι → V) : Prop :=
  ∀ z, ∃ p : ℕ → Profile G, (∀ n, Reg (p n)) ∧
    Tendsto (fun n => cost (p n)) atTop (𝓝 ((Fintype.card ι : ℝ) / 4)) ∧
    ∀ i, Tendsto (fun n => (p n).mean V (e i)) atTop (𝓝 (V.ρ z (e i)))

/-- The union of lists satisfying `HasWaves` spans a dense real subspace.
Using an annihilator-style definition to avoid universe issues. -/
def DenseWaves (Reg : Profile G → Prop) (cost : Profile G → ℝ) : Prop :=
  ∀ S : Submodule ℝ V, IsClosed (S : Set V) →
    (∀ ⦃ι : Type⦄ [Fintype ι] ⦃e : ι → V⦄, Orthonormal ℝ e →
      V.HasWaves Reg cost e → ∀ i, e i ∈ S) → S = ⊤

end OAI.NumberTheory.Langlands.HilbRep
