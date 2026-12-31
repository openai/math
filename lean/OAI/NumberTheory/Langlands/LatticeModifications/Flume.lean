module

public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.ECy
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Global families of Chow data

For assemblies spanning multiple ground fields. The intended use is
to supply this family once and for all together with APIs holding for
it. The scoped instances project out data; don't mix with competing
(local or global) choices. Use these for **global** dictionaries,
not for per-field arguments with free Chow data.

The instances need positive characteristic (e.g. via
`[CharP k p] [Fact p.Prime]`) and algebraic closedness.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space

namespace Flume

class Wet (k : Type) [Field k] : Prop where
  closed : IsAlgClosed k
  prime : Fact (ringChar k).Prime

class Pool (k : Type) [Field k] where
  [chow : ChowBM k]
  [biv : Biv (Space k)]
  [orient : Orientation k]
  [chart : ChartChow k]
  [good : Good (pt k)]

end Flume


class Flume where
  pool (k : Type) [Field k] [Flume.Wet k] : Flume.Pool k

namespace Flume

attribute [instance_reducible] Flume.pool Pool.chow Pool.biv Pool.orient Pool.chart
attribute [scoped instance] Flume.pool Pool.chow Pool.biv Pool.orient Pool.chart Pool.good

scoped instance (k : Type) [Field k] [IsAlgClosed k] {p : ℕ}
    [CharP k p] [Fact p.Prime] : Wet k where
  closed := inferInstance
  prime := by rw [ringChar.eq k p]; infer_instance



/-- Standard choice packaging for global API closures. -/
theorem assemble
    (P : ∀ (k : Type) [Field k] [Wet k], Pool k → Prop)
    (h : ∀ k [Field k] [Wet k], ∃ p, P k p) :
    ∃ _ : Flume, ∀ k [Field k] [Wet k], P k (Flume.pool k) :=
  ⟨⟨fun k => (h k).choose⟩, fun k _ _ => (h k).choose_spec⟩

end Flume
end OAI.NumberTheory.Langlands.LatticeModifications
