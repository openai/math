module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
public import OAI.NumberTheory.Transcendence.Arith.CFT.Field
public import OAI.NumberTheory.Transcendence.Arith.Adele.Norm

/-!
# Auxiliary assembly nodes
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

/-- Upper bound on norm index, via estimates of L-series among other things. -/
def UpperNorm : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L], IsOpen ((Idele.normMap (algebraMap K L)).range : Set (Idele K)) →
      (Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range).index ≤ Module.finrank K L

/-- The norm-subgroup case of existence for cyclic extensions. -/
def WeakExistence : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (χ : GalChar K) (ψ : Hecke K),
    (Idele.normMap (algebraMap K χ.H)).range ≤ ψ.ker → ∃ χ' : GalChar K, Match χ' ψ

end OAI.NumberTheory.Transcendence.Arith.CFT
