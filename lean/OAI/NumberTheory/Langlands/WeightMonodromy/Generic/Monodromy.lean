module

public import OAI.NumberTheory.Langlands.LAG.Group
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Seen

/-!
# Components of monodromy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open LAG

/-- Irreducible component (for an affine algebraic group, these are
also the connected components). -/
def Component (k : Type) [Field k] {G : Type} [Coord k G] (S : Set G) : Prop :=
  Maximal (ZIrred k) S

/-- Regular functions allowing coefficients extended to K. -/
def regularSpace (k K G : Type) [Field k] [Field K] [Algebra k K] [Coord k G] :
    Submodule K (G → K) :=
  Submodule.span K { f | ∃ g : G → k, Regular k g ∧ (algebraMap k K) ∘ g = f }

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {p : ℕ} [Fact p.Prime]
variable (X : FRep (QpBar p) (AbsGal F))

/-- The algebraic monodromy group. -/
abbrev monodromy : Subgroup (Module.End (QpBar p) X)ˣ :=
  zClosureGroup (QpBar p) (MonoidHom.toHomUnits X.ρ).range

/-- Action restricted to monodromy. -/
def mon : AbsGal F →* monodromy X :=
  zClosureRestrict (QpBar p) _

/-- Places for a component: some arithmetic Frobenius lift lands in it. -/
def visits (S : Set (monodromy X)) : Set (FinPlace F) :=
  {v | ∃ g, Lift v g ∧ mon X g ∈ S}

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
