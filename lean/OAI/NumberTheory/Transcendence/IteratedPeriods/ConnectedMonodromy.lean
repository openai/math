module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.SmoothLoci
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticCover
public import OAI.NumberTheory.Transcendence.Groups.Group.Defs

import OAI.NumberTheory.Transcendence.Groups.Group.Basic

/-!
# Connected monodromy of a comparison matrix

Analytic continuation on smooth opens of the algebraic locus defines loop
matrices. The algebraic monodromy group is the identity component of the
Zariski closure of the subgroup they generate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix Set AlgebraicLocus OAI.Analysis

variable {ι : Type}
variable [Fintype ι] {n : Type} [Fintype n] [DecidableEq n]
  (P : CF) (x : ι → ℂ) (comparison : (ι → ℂ) → Matrix n n ℂ)

/-- Loop matrices from analytic covers over smooth opens of the locus. -/
def monodromyMatrices : Set (GL n ℂ) :=
  {g | ∃ U, ∃ hu : SmoothOpen P x U, ∃ M : AnalyticCover (⟨x, hu.mem⟩ : U) comparison,
    g ∈ Set.range M.loopMatrix}

/-- Connected algebraic monodromy, as subgroup over ℂ. -/
def connectedMonodromy : Subgroup (GL n ℂ) :=
  zIdentityComponent (zSubgroupClosure (monodromyMatrices P x comparison))

/-- For every smooth open there are markings; and all markings compute
the same monodromy. -/
def HasMonodromyContinuation : Prop :=
  ∀ U, ∀ hu : SmoothOpen P x U,
    Nonempty (AnalyticCover (⟨x, hu.mem⟩ : U) comparison) ∧
    ∀ M : AnalyticCover (⟨x, hu.mem⟩ : U) comparison,
      (∃ ρ : FundamentalGroup U (⟨x, hu.mem⟩ : U) →* GL n ℂ, ⇑ρ = M.loopMatrix) ∧
      monodromyMatrices P x comparison = Set.range M.loopMatrix

/-- Unconditional well-posedness. -/
class MonodromyContinuation : Prop where
  exists_smoothOpen (P : CF) {ι : Type} [Fintype ι] (x : ι → ℂ) :
    ∃ U, SmoothOpen P x U
  hasAnalyticParametrizations {P : CF} {ι : Type} [Fintype ι] {x : ι → ℂ} {U : Set (ι → ℂ)} :
    SmoothOpen P x U → HasAnalyticParametrizations ((↑) : U → (ι → ℂ))
  hasMonodromyContinuation (P : CF) [IsAlgClosed P] (C : Chart) [DecidableEq C.R] :
    C.Horizontal → ∀ x ∈ C.dom, HasMonodromyContinuation P x C.comparison

theorem connectedMonodromy_zClosed : ZClosed (connectedMonodromy P x comparison : Set (GL n ℂ)) :=
  (zClosed_zSubgroupClosure _).zIdentityComponent

theorem connectedMonodromy_zConnected : ZConnected (connectedMonodromy P x comparison : Set (GL n ℂ)) :=
  zConnected_zIdentityComponent _


end OAI.NumberTheory.Transcendence.IteratedPeriods
