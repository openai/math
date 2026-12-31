module

public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.Param.SpDefs
public import OAI.NumberTheory.Langlands.BZ.Blocks

/-!
# A dictionary for finite-place comparison (Paper 6)

Conclusion of the finite detection argument. Given some local matches between
generic representations and geometric parameters (in the application, restrictions
of global matches), a dictionary is an assignment of geometric labels to supercuspidal
representations describing all those matches.

Here `W` can be the extended local Weil group; the dictionary therefore need not yet
take values in parameters on the genuine local Weil group. As in the manuscript we
bound rank by `N` everywhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {W : Type} [Group W] [TopologicalSpace W]

local notation "Par" => Param (W × SU2)

/-- A (possibly rank-bounded) dictionary of supercuspidal labels describing the matches. -/
structure Dictionary (N : ℕ∞) (R : Irr K → Par → Prop) (M : UPCusp K → Param W) : Prop where
  simple (σ : UPCusp K) : σ.rank ≤ N → (M σ).Simple
  unitary (σ : UPCusp K) : σ.rank ≤ N → (M σ).Unitary
  dim (σ : UPCusp K) : σ.rank ≤ N → (M σ).dim = σ.rank
  inj {σ τ : UPCusp K} : σ.rank ≤ N → τ.rank ≤ N → M σ = M τ → σ = τ
  single {σ : UPCusp K} {X} : R σ.toIrr X → X = (M σ).sp 0
  tempered {x X} : R x X → x.Tempered
  eval {x X} : R x X → X = (x.blocks.map fun s ↦ (M s.base).sp s.ht).sum
  detect {x y X} : R x X → R y X → x = y

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
