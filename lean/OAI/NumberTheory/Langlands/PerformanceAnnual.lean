module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seasons
public import OAI.NumberTheory.Langlands.ActionA.Internal

/-! # Annual action -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands
open Filter
open scoped Ac
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

/-- Equal-length actors are isomorphic subject to any finite list
of naturality constraints; packaged as an eventual statement.
No completeness of the filter. -/
def ActionA.Vibrates {C : Ac.{0}} (t : ActionA C N) :=
  ∀ a b, len N a = len N b →
    ∃ (J : Type) (l : Filter J), l.NeBot ∧
      ∃ u : J → ∀ x, IsoA (t x a) (t x b),
        ∀ {x y} (f : Mor x y), ∀ᶠ j in l,
          t.map f (aid a) ≫ₐ (u j y).hom =
          (u j x).hom ≫ₐ t.map f (aid b)

namespace LatticeModifications

variable {I : Type}

/-- A sequence of actions scaling at standard rate. -/
structure Annual (H : I → Heart) (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] where
  t (i) : ActionA (H i).C N
  scales (i a) : ((t i).right a).Scales (len N a)

namespace Annual

variable {H : I → Heart} (w : Annual H N)

structure Sound : Prop where
  coherent (i) : (w.t i).Coherent
  realizable (i) : (w.t i).IsRealizable
  vibrates (i) : (w.t i).Vibrates

variable (U : UFrame I)

abbrev seasons : Seasons U H N where
  t := w.t
  scales := w.scales
  rate _ := len N
  weight := len N
  tendsto _ := tendsto_const_nhds

abbrev stage [Serre.Available.{0}] := (w.seasons U).stage

end Annual
end LatticeModifications
end OAI.NumberTheory.Langlands
