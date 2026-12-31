module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import OAI.NumberTheory.Langlands.ZHatBasic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

import OAI.NumberTheory.Langlands.ResidueGal
import OAI.NumberTheory.Langlands.FiniteFrob

/-!
# Degree homomorphism

An element of the absolute Galois group of a nonarchimedean local
field has *degree* the profinite integer giving the action on residue
fields as a power of (arithmetic) Frobenius. Inertia is its kernel.

This file keeps public imports small. `DegreeSurjective` proves
characterization and surjectivity and chooses Frobenius lifts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace AbsGal

private abbrev degEquiv :=
  ZHat.frobEquiv (resField K) (resField (AlgClosure K))

/-- Degree map (arithmetic Frobenius positive). -/
public def degree : AbsGal K →ₜ* Multiplicative ZHat :=
  ContinuousMonoidHom.comp (degEquiv K).symm (residueGal K (AlgClosure K))

@[expose] public section

/-- The inertia subgroup. -/
def inertia : Subgroup (AbsGal K) := (degree K).ker

instance : (inertia K).Normal := MonoidHom.normal_ker _

lemma inertia_isClosed : IsClosed (inertia K : Set (AbsGal K)) :=
  letI : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)
  isClosed_eq (degree K).continuous continuous_const

instance : CompactSpace (inertia K) :=
  isCompact_iff_compactSpace.mp (inertia_isClosed K).isCompact

lemma mem_inertia (σ : AbsGal K) : σ ∈ inertia K ↔ degree K σ = 1 := Iff.rfl

end
end AbsGal

/-- The maximal unramified extension. -/
@[expose] public def maxUnram : IntermediateField K (AlgClosure K) :=
  IntermediateField.fixedField (AbsGal.inertia K)

end OAI.NumberTheory.Langlands
